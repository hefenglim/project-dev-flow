"""regress.py 的測試：python -m unittest test_regress（和 regress.py 放同一個資料夾；約 1 分鐘）。

EstimateTest、ScheduleTest、AdviseTest、BaselineTest 直接呼叫函式；RunTest 在暫存資料夾放一份假的專案，另起子行程跑。
測試名稱的 V-n 對應 test-time-prediction-spec.md 附錄 A 的驗收表：用別的語言重做時，照那張表寫同樣的測試。
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from datetime import datetime, timedelta
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import regress as r                                                     # noqa: E402


def item(name, parallel='yes', smoke=False, timeout=60, **more):
    """more：sec=、sec_draft=、covers=、files=…"""
    return {'name': name, 'run': ['{python}', f'test_{name}.py'], 'files': [f'test_{name}.py'], 'covers': [],
            'smoke': smoke, 'parallel': parallel, 'timeout': timeout, 'note': '假的測項', **more}


def timing(name, sec, result='pass', scope='full', base=None, workers=2, run=None, **more):
    return {'id': name, 'start': '2026-01-05T10:00:00+08:00', 'sec': sec, 'result': result, 'workers': workers,
            'commit': 'abc', 'scope': scope, 'base': base, 'run': run, **more}


class EstimateTest(unittest.TestCase):
    def est(self, items, rows, scope='full', **kw):
        return r.estimates(items, rows, scope, **kw)

    def test_V1_median_of_the_last_five_green_runs(self):
        rows = [timing('a', s) for s in (99, 10, 12, 11, 30, 11)] + [timing('a', 2, 'fail')]
        self.assertEqual(self.est([item('a')], rows)[:2], ({'a': 11}, {'a': '本機'}))

    def test_V2_slower_at_once_faster_slowly(self):
        for secs, want in (((10, 10, 10, 10, 20), 20), ((20, 10, 10, 10, 10), 10), ((20, 20, 20, 20, 10), 20)):
            with self.subTest(secs=secs):
                self.assertEqual(self.est([item('a')], [timing('a', s) for s in secs])[0], {'a': want})

    def test_V3_same_scope_first(self):
        rows = [timing('a', 4)] * 5 + [timing('a', 2, scope='items')] * 5
        self.assertEqual(self.est([item('a')], rows, 'full')[0], {'a': 4})
        self.assertEqual(self.est([item('a')], rows, 'items')[0], {'a': 2})

    def test_V4_baseline_when_there_are_no_records(self):
        plan = [item('a', sec=100), item('b', sec_draft=7)]
        self.assertEqual(self.est(plan, []), ({'a': 100, 'b': 7}, {'a': '基準', 'b': '暫定'}, None))

    def test_V5_no_basis_leans_to_the_slow_side(self):
        plan = [item(n, sec=s) for n, s in zip('abcde', (2, 4, 6, 8, 50))] + [item('new')]
        self.assertEqual(self.est(plan[-1:], [], 'items', plan=plan)[:2], ({'new': 29}, {'new': '無紀錄'}))
        self.assertEqual(self.est([item('d')], [])[:2], ({'d': r.DEFAULT_SEC}, {'d': '無紀錄'}))

    def test_V6_scaled_by_the_speed_of_this_computer(self):
        plan = [item(n, sec=10) for n in 'abcde'] + [item('far', sec=100)]
        full = [timing(n, 15, base=10) for n in 'abcde']
        est, source, speed = self.est(plan, full)
        self.assertEqual((est['far'], source['far'], speed), (150, '基準', 1.5))
        smoke = [timing(n, 13.5, scope='smoke', base=10) for n in 'abcde']
        self.assertAlmostEqual(self.est(plan, smoke)[0]['far'], 150)
        est, _, speed = self.est(plan, full[:4])
        self.assertEqual((est['far'], speed), (100, None))

    def test_V7_selected_items_can_only_slow_the_estimate_down(self):
        plan = [item(n, sec=10) for n in 'abcde'] + [item('far', sec=100)]
        rows = lambda sec, scope: [timing(n, sec, scope=scope, base=10) for n in 'abcde']
        self.assertEqual(self.est(plan, rows(6, 'items'))[2], 1)
        self.assertEqual(self.est(plan, rows(20, 'items'))[2], 2)
        self.assertAlmostEqual(self.est(plan, rows(6, 'items') + rows(13.5, 'smoke'))[2], 1.5)

    def test_V7_one_odd_or_tiny_item_does_not_decide_the_speed(self):
        plan = [item(n, sec=10) for n in 'abcde'] + [item(n, sec=0.2) for n in 'xyz']
        rows = [timing(n, s, base=10) for n, s in zip('abcde', (10, 10, 10, 10, 90))] + [timing(n, 2, base=0.2) for n in 'xyz']
        self.assertEqual(self.est(plan, rows)[2], 1)

    def test_V8_records_from_before_the_baseline_changed_are_ignored(self):
        old = [timing('a', 10, base=10)] * 5
        self.assertEqual(self.est([item('a', sec=30)], old)[:2], ({'a': 30}, {'a': '基準'}))
        self.assertEqual(self.est([item('a', sec=30)], old + [timing('a', 33, base=30)])[:2], ({'a': 33}, {'a': '本機'}))

    def test_V9_few_records_never_go_below_the_baseline(self):
        for n, want in ((1, 10), (2, 10), (3, 6)):
            with self.subTest(n=n):
                self.assertEqual(self.est([item('a', sec=10)], [timing('a', 6, scope='items', base=10)] * n, 'items')[0], {'a': want})
        self.assertEqual(self.est([item('a', sec=10)], [timing('a', 8, scope='smoke', base=10)])[0], {'a': 10})
        self.assertEqual(self.est([item('a', sec=10)], [timing('a', 14, scope='smoke', base=10)])[0], {'a': 14})

    def test_V10_serial_records_are_kept_apart(self):
        rows = [timing('a', 10), timing('a', 4, workers=1)]
        self.assertEqual(self.est([item('a')], rows)[0], {'a': 10})
        self.assertEqual(self.est([item('a')], rows, serial=True)[0], {'a': 4})

    def test_V27_V28_more_workers_make_every_item_slower(self):
        """紀錄是同時跑得比較少時留下的：先放大，改了同時跑幾個之後的第一次才不會遲到。跑得比較少時不縮短。
        核心數的一半以內慢得少（平方根），超過就照比例。"""
        self.enterContext(mock.patch.object(r.os, 'cpu_count', return_value=12))
        for then, now, want in ((6, 8, 16), (6, 12, 24), (6, 6, 12), (6, 4, 12), (4, 6, 14.7), (2, 6, 20.8), (3, 12, 33.9)):
            with self.subTest(then=then, now=now):
                self.assertAlmostEqual(self.est([item('a')], [timing('a', 12, workers=then)], workers=now)[0]['a'], want, 1)
        rows = [timing('a', 12, workers=6), timing('a', 15, workers=8)]          # 新設定跑過之後，兩種紀錄一起看
        self.assertEqual(self.est([item('a')], rows, workers=8)[0], {'a': 15.5})
        self.assertEqual(self.est([item('a')], [timing('a', 12, scope='items', workers=6)], workers=8)[0], {'a': 16})
        plan = [item(n, sec=10) for n in 'abcdefg'] + [item('new')]               # 只有基準的、沒有紀錄的也一起放大
        rows = [timing(n, 10, base=10, workers=6) for n in 'abcde']
        self.assertEqual(self.est(plan, rows, workers=12)[0], {**dict.fromkeys('abcdefg', 20), 'new': 20})

    def test_V11_margin(self):
        self.assertAlmostEqual(r.cautious(100), 118)

    def test_V20_time_limit_follows_a_slow_computer(self):
        for workers, speed, want in ((6, None, 180), (1, None, 60), (6, 2, 360), (1, 2, 120), (6, 0.5, 180)):
            with self.subTest(workers=workers, speed=speed):
                self.assertEqual(r.time_limit(item('a', timeout=60), workers, speed), want)


class ScheduleTest(unittest.TestCase):
    def test_V12_total_is_simulated_not_summed(self):
        self.assertEqual(r.simulate([item(n) for n in 'abcd'], dict(zip('abcd', (10, 6, 5, 4))), 2), 14)

    def test_V13_busy_resource_does_not_block_others(self):
        items = [item('p', 'shared:db'), item('q', 'shared:db'), item('r')]
        self.assertEqual(r.simulate(items, {'p': 10, 'q': 8, 'r': 3}, 2), 18)

    def test_V14_longest_chain_starts_first(self):
        items = [item('a'), item('b'), *(item(n, 'shared:db') for n in 'xyz')]
        self.assertEqual(r.simulate(items, {'a': 8, 'b': 4, 'x': 4, 'y': 4, 'z': 4}, 2), 12)

    def test_V15_several_resources_and_exclusive(self):
        items = [item('p', 'shared:db,edge'), item('q', 'shared:db'), item('r', 'shared:edge')]
        self.assertEqual(r.simulate(items, {'p': 4, 'q': 3, 'r': 3}, 3), 7)
        items = [item('a'), item('b'), item('x', 'exclusive')]
        self.assertEqual(r.simulate(items, {'a': 5, 'b': 3, 'x': 2}, 4), 7)

    def test_V16_resource_with_room_for_two(self):
        items = [item(n, 'shared:db') for n in 'abcd']
        est = dict.fromkeys('abcd', 5)
        self.assertEqual(r.simulate(items, est, 4), 20)
        self.assertEqual(r.simulate(items, est, 4, caps={'db': 2}), 10)
        self.assertEqual(r.simulate(items, est, 1, caps={'db': 2}), 20)

    def test_V17_what_is_left(self):
        a, b, c = item('a', 'shared:db'), item('b', 'shared:db'), item('c')
        est = {'a': 10, 'b': 20, 'c': 8, 'x': 9}
        self.assertEqual(r.time_left([b, c], [(a, 4)], est, 2), 26)              # a 還要 6 秒，b 等它放開
        self.assertEqual(r.time_left([], [(b, 100)], est, 2), 50)                # 超過預估：當作還要已經跑的一半
        self.assertEqual(r.time_left([], [(c, 9)], est, 2), 5)
        self.assertEqual(r.time_left([], [(item('x', 'exclusive'), 1)], est, 2), 8)


class AdviseTest(unittest.TestCase):
    def test_V18_bottleneck(self):
        neck = lambda items, est, w, caps=None: max((b := r.bounds(items, est, w, caps)), key=b.get)
        many = [item(n) for n in 'abcdefgh']
        self.assertEqual(neck(many, dict.fromkeys('abcdefgh', 5), 2), 'worker 不夠')
        self.assertEqual(neck(many, {**dict.fromkeys('abcdefgh', 5), 'a': 60}, 4), '最長的一項 a')
        chain = [item(n, 'shared:db') for n in 'abcd'] + [item('z')]
        est = dict.fromkeys('abcdz', 5)
        self.assertEqual((neck(chain, est, 4), r.bounds(chain, est, 4)['資源 db']), ('資源 db', 20))
        self.assertEqual(r.bounds(chain, est, 4, {'db': 2})['資源 db'], 10)
        alone = [item('a'), item('b'), item('x', 'exclusive')]
        self.assertEqual(r.bounds(alone, {'a': 6, 'b': 4, 'x': 10}, 2), {'worker 不夠': 15, '最長的一項 a': 16})

    def advise(self, items, rows=(), workers=4, caps=None, asked=(), cores=8):
        plan = mock.Mock(items=items, caps=caps or {})
        with mock.patch.object(r.os, 'cpu_count', return_value=cores):
            return r.advise(plan, list(rows), workers, asked)

    def test_V19_advice_puts_the_biggest_saving_first(self):
        items = [item(n, 'shared:db', sec=30) for n in 'abcd'] + [item('x', 'exclusive', sec=10)] + [item(f'n{i}', sec=2) for i in range(5)]
        out = self.advise(items)
        self.assertIn('下限 00:02:10：資源 db', out)
        one = out[out.index('只改一項'):out.index('照順序')].splitlines()
        self.assertEqual([x for x in one if x[:1].isdigit()], [
            '1. 資源 db（4 項、合計 00:02:00）改成同時可以 2 個 → 00:01:10（省 00:01:00）；完全不必排隊 → 44.0 秒',
            '2. 1 個 exclusive 的測項改成可以並行 → 00:02:00（省 10.0 秒）'])
        self.assertNotIn('同時跑改成', '\n'.join(one))                            # 多開沒有用，就不要建議

    def test_V19_step_by_step(self):
        """改掉一個瓶頸之後，下一個瓶頸才會出現：一路模擬下去。"""
        items = [item(n, 'shared:db', sec=10) for n in 'abcdef'] + [item(f'n{i}', sec=5) for i in range(4)]
        steps = [x for x in self.advise(items).split('照順序')[1].splitlines() if x[:1].isdigit()]
        self.assertEqual(steps[:2], ['1. 資源 db（6 項、合計 00:01:00）改成同時可以 2 個 → 30.0 秒',
                                     '2. 資源 db（6 項、合計 00:01:00）改成同時可以 3 個 → 20.0 秒'])

    def test_V19_small_projects_get_advice_too(self):
        """全套只有幾秒的專案，省不到 1 秒也是一成多：照樣列出來，時間顯示到小數一位。"""
        out = self.advise([item(n, 'shared:port', sec=1.2) for n in 'abc'] + [item('d', sec=1)])
        self.assertRegex(out, r'1\. 資源 port（3 項、合計 3\.6 秒）改成同時可以 2 個 → 2\.4 秒（省 1\.2 秒）')
        self.assertRegex(self.advise([item(n, 'shared:port', sec=0.4) for n in 'ab']), r'1\. .*→ 0\.4 秒（省 0\.4 秒）')

    def test_V29_more_workers_only_when_they_help(self):
        """開得越多每個越慢，要算進去：8 核從 2 個開到 4 個有用，再多開只是搶核心，不會更快。"""
        items = [item(f'n{i}', sec=10) for i in range(16)]
        out = self.advise(items, workers=2)
        self.assertIn('1. 同時跑改成 4 個 → 56.6 秒（省 23.4 秒）', out)
        self.assertIn('| 2（目前） | 00:01:20 | worker 不夠 | 100% |', out)
        self.assertIn('| 8 | 56.6 秒 | worker 不夠 | 100% |', out)
        self.assertNotIn('同時跑改成', self.advise(items, workers=4))
        rows = [timing(f'n{i}', 10, base=10, workers=4) for i in range(8)]       # 紀錄是 4 個時的、現在 8 個：目前那一列也要放大
        self.assertIn('| 8（目前） | 20.0 秒 |', self.advise(items[:8], rows, workers=8))

    def test_V19_exclusive_items_can_be_the_bottleneck(self):
        out = self.advise([item('a', sec=5), item('b', sec=5), item('x', 'exclusive', sec=300), item('y', 'exclusive', sec=200)], workers=2)
        self.assertIn('：exclusive 的測項\n', out)
        self.assertNotIn('| worker 不夠 |', out)

    def test_V19_cost_of_a_new_item(self):
        items = [item(n, 'shared:db', sec=30) for n in 'ab'] + [item('free', sec_draft=20), item('queue', 'shared:db', sec_draft=20)]
        out = self.advise(items)
        self.assertRegex(out, r'free（.*）：全套多 0.0 秒')                     # 塞在別人旁邊跑：不增加
        self.assertRegex(out, r'queue（.*）：全套多 20.0 秒')                    # 排在瓶頸那一串後面：全部加上去
        self.assertNotIn('- a（', out)
        self.assertRegex(self.advise(items, asked=['a']), r'- a（.*）：全套多 30.0 秒')

    def test_cpu_use_of_the_last_full_run(self):
        rows = [timing('a', 10, run='r1', cpu=40, cores=8), timing('b', 10, run='r1', cpu=8, cores=8),
                timing('a', 10, run='r0', cpu=80, cores=8), timing('a', 10, scope='items', run='r2', cpu=0, cores=8)]
        self.assertIn('CPU 平均用了 60%', r.cpu_note(rows, 'worker 不夠', 2))
        self.assertIn('可以多開', r.cpu_note(rows, 'worker 不夠', 2))
        self.assertIn('多開沒有用', r.cpu_note(rows, '資源 db', 2))
        self.assertEqual(r.cpu_note([timing('a', 10)], 'worker 不夠', 1), '')
        running = timing('a', 10, run='r3', cpu=1, cores=8)                       # 還在跑、或中途關掉的那一輪不算
        self.assertIn('CPU 平均用了 60%', r.cpu_note([*rows, running], 'worker 不夠', 2))


class BaselineTest(unittest.TestCase):
    def test_V21_first_values(self):
        plan = [item('full'), item('part'), item('none'), item('red')]
        rows = [timing('full', s) for s in (99, 10, 12, 11, 30, 11)]
        rows += [timing('part', s, scope='items') for s in (9, 3, 5, 4)]          # 還沒有全套：最近 3 次最久的
        rows += [timing('red', 8, 'fail'), timing('none', 5, workers=1)]          # 紅的、--serial 的不算
        self.assertEqual(r.new_baselines(plan, rows), {'full': ('sec', 11), 'part': ('sec_draft', 5.0)})

    def test_V22_draft_becomes_official_after_one_full_run(self):
        self.assertEqual(r.new_baselines([item('a', sec_draft=5)], [timing('a', 6, base=5)]), {'a': ('sec', 6.0)})
        self.assertEqual(r.new_baselines([item('a', sec_draft=5)], [timing('a', 6, scope='items', base=5)]), {})

    def rounds(self, base, secs, others=()):
        """一輪一輪的全套：secs 是 a 每一輪的秒數；另外有 5 項基準 100 的，others 是它們每一輪的秒數（預設 100）。"""
        others = others or (100,) * len(secs)
        plan = [item('a', sec=base)] + [item(k, sec=100) for k in 'vwxyz']
        rows = [timing(k, s, base=b, run=f'r{i}') for i, sec in enumerate(secs)
                for k, s, b in [('a', sec, base), *((o, others[i], 100) for o in 'vwxyz')]]
        return r.new_baselines(plan, rows)

    def test_V23_official_values_change_only_when_it_matters(self):
        for base, secs, want in ((20, (25, 25, 25), None),                        # 差 25%
                                 (4, (5.6, 5.6, 5.6), None),                      # 差 40%，但不到 2 秒
                                 (20, (28, 28), None),                            # 只有 2 次
                                 (20, (28, 28, 28), 28),
                                 (20, (20, 20, 20, 12, 12, 12), 12),
                                 (20, (20, 28, 28, 28, 28), 28),                  # 晚一點才更新也改得到
                                 (60, (60,) * 3 + (20,) * 7, 20)):
            with self.subTest(base=base, secs=secs):
                self.assertEqual(self.rounds(base, secs), {'a': ('sec', want)} if want else {})

    def test_V24_computers_with_different_strengths_do_not_fight(self):
        self.assertEqual(self.rounds(100, (50,) * 6), {})                         # 這台跑它特別快：不調低
        self.assertEqual(self.rounds(100, (50, 50, 50, 75, 75, 75)), {'a': ('sec', 150)})
        self.assertEqual(self.rounds(100, (50, 50, 50, 25, 25, 25)), {'a': ('sec', 50)})
        self.assertEqual(self.rounds(100, (200,) * 4), {'a': ('sec', 200)})       # 特別慢：往上調，寧可偏長

    def test_V25_a_slow_day_does_not_change_the_baselines(self):
        slow = (100, 100, 100, 150, 150, 150)
        self.assertEqual(self.rounds(40, (40, 40, 40, 60, 60, 60), slow), {})
        self.assertEqual(self.rounds(40, (40, 40, 40, 120, 120, 120), slow), {'a': ('sec', 80)})

    PLAN = ('# 說明 sec = 9\r\n[settings]\r\nran = "x"\r\n\r\n[[item]]\r\nname = "a"\r\nrun = ["x", "sec = 1"]\r\n\r\n'
            '# ── 下一段 ──\r\n[[item]]\r\nname = "b"\r\nrun = [\r\n  "y",\r\n]\r\nsec_draft = 3.5')

    def test_V26_only_the_two_keys_are_touched(self):
        got = r.edit_plan(self.PLAN, {'a': ('sec', 12), 'b': ('sec', 4.5)})
        self.assertEqual(got, self.PLAN.replace('name = "a"\r\n', 'name = "a"\r\nsec = 12\r\n')
                         .replace('sec_draft = 3.5', 'sec = 4.5\r\n'))
        with self.assertRaises(ValueError):                                       # 認不出這一行：不能假裝改好了
            r.edit_plan(self.PLAN.replace('name = "a"', "name = 'a'"), {'a': ('sec', 12)})


class JudgeTest(unittest.TestCase):
    def test_green_needs_tests_that_really_ran(self):
        self.assertEqual(r.judge(0, 'Ran 3 tests in 1s', r'^Ran (\d+) test'), ('pass', ''))
        self.assertEqual(r.judge(0, 'Ran 0 tests in 1s', r'^Ran (\d+) test')[0], 'fail')
        self.assertEqual(r.judge(0, 'nothing', r'^Ran (\d+) test')[0], 'fail')
        self.assertEqual(r.judge(0, 'nothing', None)[0], 'pass')
        self.assertEqual(r.judge(1, '', None), ('fail', '結束碼 1'))

    def test_first_error_of_common_frameworks(self):
        for text, want in (
                ('.F\nFAIL: test_x (t.T.test_x)\n---\nTraceback:\n  File "t.py"\nAssertionError: 4 != 0\n', 'AssertionError: 4 != 0'),
                ('____ test_x ____\n    def test_x():\n>       assert 4 == 0\nE       AssertionError: boom\nt.py:3: AssertionError\n'
                 'FAILED t.py::test_x\n', 'E       AssertionError: boom'),
                ('ok 1 - fine\nnot ok 2 - adds\n  ---\n  error: |-\n    Expected values to be strictly equal\n  ...\n', 'not ok 2 - adds'),
                ('✖ adds (1ms)\n  AssertionError [ERR_ASSERTION]: 4 !== 0\n', 'AssertionError [ERR_ASSERTION]: 4 !== 0'),
                ('--- FAIL: TestAdd (0.00s)\n    add_test.go:9: got 4\n', '--- FAIL: TestAdd (0.00s)'),
                ('all fine', '')):
            with self.subTest(want=want):
                self.assertEqual(r.first_error(text), want)

    def test_where_it_is_stuck(self):
        root = Path('C:/r') if os.name == 'nt' else Path('/r')
        f = lambda p: str(root / p)
        text = (f'..Timeout (0:01:00)!\nThread 0x01 (most recent call first):\n  File "{f("app/server.py")}", line 9 in run\n\n'
                f'Thread 0x02 (most recent call first):\n  File "/lib/subprocess.py", line 1601 in _wait\n'
                f'  File "{f("tests/test_x.py")}", line 42 in helper\n  File "{f("tests/test_x.py")}", line 88 in test_b\n')
        self.assertEqual(r.stuck_at(text, root), 'tests/test_x.py:42（test_b）')
        self.assertEqual(r.stuck_at('ok 1\n\nrunning sync\n', root), '最後一行輸出「running sync」之後')
        self.assertEqual(r.stuck_at('', root), '')


# ---------------------------------------------------------------- 端到端

PASS = 'def test_ok(self): pass'
RAN = r'^Ran (\d+) test'


def sleeper(ms):
    return f'def test_sleep(self):\n        import time; time.sleep({ms} / 1000)'


def module(body):
    return (f'import faulthandler, os, sys, unittest\nfaulthandler.dump_traceback_later(float(os.environ["REGRESS_STACK"]), '
            f'file=sys.__stderr__)\n\nclass T(unittest.TestCase):\n    {body}\n\nunittest.main()\n')


class RunTest(unittest.TestCase):
    def setUp(self):
        self.root = Path(tempfile.mkdtemp(prefix='regress-test-'))
        self.addCleanup(shutil.rmtree, self.root, True)
        self.repo, self.data, self.logs = self.root / 'repo', self.root / 'data', self.root / 'logs'
        self.repo.mkdir()

    def tree(self, items, bodies=None, settings=None, extra=None):
        lines = ['[settings]', *(f'{k} = {json.dumps(v)}' for k, v in {'ran': RAN, 'test_files': ['test_*.py'], **(settings or {})}.items())]
        for it in items:
            lines += ['', '[[item]]', *(f'{k} = {json.dumps(v, ensure_ascii=False)}' for k, v in it.items())]
        (self.repo / r.PLAN_NAME).write_text('\n'.join(lines) + '\n', encoding='utf-8')
        files = {f'test_{it["name"]}.py': module((bodies or {}).get(it['name'], PASS)) for it in items}
        for name, text in {**files, **(extra or {})}.items():
            path = self.repo / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding='utf-8')

    def run_it(self, *args, **env):
        env = {**os.environ, 'REGRESS_DATA': str(self.data), 'REGRESS_LOGS': str(self.logs), **env}
        p = subprocess.run([sys.executable, str(HERE / 'regress.py'), *args], cwd=self.repo, env=env,
                           stdin=subprocess.DEVNULL, capture_output=True, timeout=90)
        return p.returncode, p.stdout.decode('utf-8', 'replace') + p.stderr.decode('utf-8', 'replace')

    def write_rows(self, rows):
        self.data.mkdir(exist_ok=True)
        (self.data / 'timings.jsonl').write_text(''.join(json.dumps(x) + '\n' for x in rows), encoding='utf-8')

    def rows(self, name):
        return [x for x in r.read_timings(self.data / 'timings.jsonl') if x['id'] == name]

    def apart(self, a, b):
        def span(name):
            x = self.rows(name)[-1]
            start = datetime.fromisoformat(x['start'])
            return start, start + timedelta(seconds=x['sec'])
        (a0, a1), (b0, b1) = span(a), span(b)
        return a1 <= b0 or b1 <= a0

    def git(self, *args):
        return subprocess.run(['git', '-c', 'user.name=t', '-c', 'user.email=t@example.com', '-c', 'core.autocrlf=false', *args],
                              cwd=self.repo, check=True, stdin=subprocess.DEVNULL, capture_output=True, timeout=60).stdout.decode()

    def commit_all(self):
        self.git('init', '-q', '-b', 'main')
        self.git('add', '-A')
        self.git('commit', '-qm', 'x')

    def test_estimate_only_prints_one_line(self):
        self.tree([item(n) for n in 'abc'])
        code, out = self.run_it('--estimate', '--workers', '3')
        self.assertEqual(code, 0, out)
        self.assertRegex(out.strip(), r'^全套：3 個測項（並行 3、共用 0、獨佔 0；無紀錄 3）｜預估 00:00:14｜'
                                      r'開始 \d{4}-\d\d-\d\d \d\d:\d\d:\d\d → 預計 \d{4}-\d\d-\d\d \d\d:\d\d:\d\d 完成$')
        self.assertFalse(self.data.exists() or self.logs.exists())

    def test_estimate_line_says_what_it_is_based_on(self):
        self.tree([item('a', sec=100), item('b', sec_draft=20), item('c', sec=5), item('d')])
        self.write_rows([timing('c', 6, base=5)])
        _, out = self.run_it('--estimate', '--workers', '4')
        self.assertIn('；依據：本機 1、基準 1、暫定 1、無紀錄 1，還沒校正這台的快慢）｜預估 00:01:58｜', out)
        self.write_rows([timing('a', 100, base=100, workers=100)])
        self.assertIn('｜預估 00:03:53｜', self.run_it('--estimate', '--workers', '200')[1])    # 多開一倍，用時當作兩倍

    def test_run_records_and_reports(self):
        self.tree([item('good'), item('bad'), item('empty')], {'bad': 'def test_bad(self):\n        self.assertEqual(4, 0)', 'empty': 'x = 1'})
        code, out = self.run_it()
        self.assertEqual(code, 1, out)
        self.assertIn('❌ 失敗 2／3', out)
        self.assertRegex(out, r'\| bad \| 紅 \|.*AssertionError: 4 != 0')
        self.assertRegex(out, r'\| empty \| 紅 \|')
        self.assertEqual(set(self.rows('good')[0]), {'id', 'start', 'sec', 'result', 'workers', 'commit', 'scope', 'base', 'run',
                                                     'quiet', 'cpu', 'cores'})
        self.assertEqual([self.rows(n)[0]['result'] for n in ('good', 'bad')], ['pass', 'fail'])

    def test_shared_and_exclusive_are_never_together(self):
        self.tree([item('p', 'shared:port'), item('q', 'shared:port'), item('n'), item('x', 'exclusive')], dict.fromkeys('pqnx', sleeper(400)))
        code, out = self.run_it('--workers', '4')
        self.assertEqual(code, 0, out)
        self.assertTrue(self.apart('p', 'q') and all(self.apart('x', k) for k in 'pqn'))
        self.assertFalse(self.apart('n', 'p') and self.apart('n', 'q'), '可並行的沒有同時跑')

    def test_late_run_says_when_it_will_finish(self):
        self.tree([item('slow', sec=0.5), item('quick', sec=0.5)], {'slow': sleeper(7500)})
        code, out = self.run_it('--workers', '2')
        self.assertEqual(code, 0, out)
        self.assertRegex(out, r'(?m)^⏰ 比預計的久：還有 [12] 項沒跑完（正在跑：.*slow）｜新的預計 \d{4}-\d\d-\d\d \d\d:\d\d:\d\d 完成')
        self.assertIn('⏰', next(self.logs.iterdir()).joinpath('progress.txt').read_text(encoding='utf-8'))

    @unittest.skipUnless(os.name == 'nt', '量不到整棵行程樹的 CPU 時不判定卡死，只靠時限')
    def test_closed_output_does_not_stop_the_tests(self):
        """接收輸出的程式先關掉（例：接 | head）：超時那一行印不出去，也要把測試跑完、記下用時。"""
        self.tree([item('a', sec=0.1), item('b', 'shared:db', sec=0.1), item('c', 'shared:db', sec=0.1)],
                  {'a': sleeper(5000), 'b': sleeper(3000), 'c': sleeper(3000)})
        env = {**os.environ, 'REGRESS_DATA': str(self.data), 'REGRESS_LOGS': str(self.logs)}
        with subprocess.Popen([sys.executable, str(HERE / 'regress.py'), '--workers', '2'], cwd=self.repo, env=env,
                              stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL) as p:
            p.stdout.readline()
            p.stdout.close()
            self.assertEqual(p.wait(60), 0)
        self.assertEqual([len(self.rows(n)) for n in 'abc'], [1, 1, 1])
        self.assertTrue(list(self.logs.glob('*/DONE')))

    def test_stuck_item_is_ended_and_the_rest_goes_on(self):
        self.tree([item('stuck', 'shared:db', sec=0.5), item('after', 'shared:db', sec=0.4)], {'stuck': sleeper(50000)})
        start = time.monotonic()
        code, out = self.run_it('--workers', '2', REGRESS_QUIET='3')
        self.assertEqual(code, 1, out)
        self.assertLess(time.monotonic() - start, 40)
        self.assertRegex(out, r'(?m)^⛔ 判定卡死：stuck 已經 \d+ 秒沒有進度.*停在 test_stuck\.py:\d+（test_sleep）')
        self.assertRegex(out, r'\| stuck \| 卡死 \|')
        self.assertEqual((self.rows('stuck')[0]['result'], self.rows('after')[0]['result']), ('hang', 'pass'))

    def test_quiet_or_idle_alone_is_not_stuck(self):
        burn = 'import time; t = time.time() + 10\nwhile time.time() < t: pass'
        self.tree([item('silent', sec=0.5), item('waits', sec=0.5)], {
            'silent': f'def test_child_is_busy(self):\n        import subprocess, sys\n        '
                      f'subprocess.run([sys.executable, "-c", {burn!r}], check=True)',
            'waits': 'def _s(self): import time; time.sleep(1)\n    ' + '\n    '.join(f'test_{i:02d} = _s' for i in range(10))})
        code, out = self.run_it('--workers', '2', REGRESS_QUIET='4')
        self.assertEqual(code, 0, out)
        self.assertNotIn('⛔', out)

    def test_timeout_ends_the_whole_tree(self):
        flag = self.root / 'child-still-alive.txt'
        child = f'import time; time.sleep(9); open({str(flag)!r}, "w").close()'
        self.tree([item('slow', timeout=1), item('ok')], {
            'slow': f'def test_slow(self):\n        import subprocess, sys\n        subprocess.run([sys.executable, "-c", {child!r}])'})
        start = time.monotonic()
        code, out = self.run_it()
        self.assertEqual(code, 1, out)
        self.assertRegex(out, r'\| slow \| 逾時 \|.*超過 3 秒')
        time.sleep(max(0, 11.5 - (time.monotonic() - start)))
        self.assertFalse(flag.exists(), '子行程沒有被結束')

    def test_baseline_goes_into_the_plan(self):
        self.tree([item('a'), item('b')])
        self.commit_all()
        code, out = self.run_it('--check')
        self.assertEqual((code, '沒有基準用時：a' in out), (1, True), out)
        code, out = self.run_it('a,b')
        self.assertRegex(out, r'還沒有基準用時：a、b.*--save-baseline')
        self.assertEqual(self.git('status', '--short'), '')                       # 跑測試不會改到 repo
        code, out = self.run_it('--save-baseline')
        self.assertRegex(out, r'暫定 2（a .*、b ')
        self.assertEqual(self.git('status', '--short').split(), ['M', r.PLAN_NAME])
        self.assertEqual(self.run_it('--check')[0], 0)
        code, out = self.run_it('--save-baseline')
        self.assertEqual((code, '不用改' in out), (0, True), out)
        code, out = self.run_it()                                                 # 全套全綠：暫定的可以轉正了
        self.assertRegex(out, r'基準用時可以更新 2 項')

    def test_save_baseline_fails_when_something_has_no_records(self):
        self.tree([item('a', sec=1), item('new')])
        code, out = self.run_it('--save-baseline')
        self.assertEqual(code, 1, out)
        self.assertRegex(out, r'還沒有紀錄：new.*regress\.py new')

    def test_check_finds_unregistered_files(self):
        self.tree([item('a', sec=1)], extra={'test_other.py': module(PASS)})
        code, out = self.run_it('--check')
        self.assertEqual(code, 1, out)
        self.assertIn('磁碟上有、計畫沒登記：test_other.py', out)
        code, out = self.run_it()
        self.assertEqual(code, 1, out)
        self.assertIn('另有 1 支檔對不上', out)

    def test_affected(self):
        self.tree([item('x', covers=['src/x.py']), item('y', covers=['src/sub/']), item('z', covers=['src/z.py']), item('s', smoke=True)],
                  settings={'sources': ['src/'], 'everything': ['lock.txt']}, extra={'src/x.py': '', 'src/z.py': '', 'lock.txt': ''})
        self.commit_all()
        (self.repo / 'src/x.py').write_text('1')
        (self.repo / 'src/sub').mkdir()
        (self.repo / 'src/sub/new.py').write_text('1')
        (self.repo / 'src/lost.py').write_text('1')
        code, out = self.run_it('--affected', 'main', '--estimate')
        self.assertIn('指定：3 個測項', out)
        self.assertRegex(out, r'沒有測項涵蓋的程式檔.*src/lost\.py')
        (self.repo / 'lock.txt').write_text('1')
        self.assertIn('4 個測項', self.run_it('--affected', 'main', '--estimate')[1])

    def test_bad_plan_and_unknown_item(self):
        self.tree([item('a', 'shared:db', note=''), item('a')])
        code, out = self.run_it()
        self.assertEqual(code, 2, out)
        self.assertTrue('重複：a' in out and 'note' in out, out)
        self.tree([item('a')])
        code, out = self.run_it('a,nope')
        self.assertEqual((code, 'nope' in out), (2, True))
        self.assertFalse(self.logs.exists())

    def test_records_survive_a_broken_line_and_are_trimmed_per_scope(self):
        self.tree([item('a')])
        self.write_rows([timing('a', 1)] * 5 + [timing('a', 2, scope='smoke')] * 25)
        with open(self.data / 'timings.jsonl', 'a', encoding='utf-8') as f:
            f.write('{broken\n')
        code, out = self.run_it('a')
        self.assertEqual(code, 0, out)
        kept = [x['scope'] for x in self.rows('a')]
        self.assertEqual([kept.count(s) for s in ('full', 'smoke', 'items')], [5, 20, 1])
        self.assertIn('{broken', (self.data / 'timings.jsonl').read_text(encoding='utf-8'))

    def test_missing_program_is_red_and_does_not_stop_the_rest(self):
        self.tree([item('ok'), item('gone', run=['no-such-program-xyz'])])
        code, out = self.run_it()
        self.assertEqual(code, 1, out)
        self.assertRegex(out, r'\| gone \| 紅 \|')
        self.assertIn('❌ 失敗 1／2', out)

    def test_advise_runs_nothing(self):
        self.tree([item(n, 'shared:db', sec=20) for n in 'abc'] + [item('d', sec=5)])
        code, out = self.run_it('--advise')
        self.assertEqual(code, 0, out)
        self.assertRegex(out, r'1\. 資源 db.*→ .*省')
        self.assertFalse(self.data.exists() or self.logs.exists())


if __name__ == '__main__':
    unittest.main()
