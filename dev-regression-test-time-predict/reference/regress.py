"""回歸執行器（通用版）：開跑前報「幾點幾分跑完」，並行排程、超時重新預估、卡死保護、排程分析。

    python regress.py [smoke | 測項,… | --affected <基準>] [--estimate] [--serial] [--workers n] [--all] [--progress]
    python regress.py --advise [測項,…]     不跑測試：分析瓶頸、同時跑幾個最好、新測項讓全套多幾秒
    python regress.py --save-baseline       不跑測試：用這台的紀錄更新計畫裡的基準用時
    python regress.py --check               不跑測試：有沒有測試檔沒登記、測項沒有基準用時

只用 Python 3.11+ 標準庫；測項可以是任何指令，不限 Python。讀 regress-plan.toml（從目前的資料夾往上找，或 --plan）。
做法、規格與導入步驟：test-time-prediction-spec.md。結束碼：0 全綠；1 有紅、逾時、卡死或對不上；2 計畫或參數錯誤。
環境變數：REGRESS_DATA（用時紀錄的資料夾）、REGRESS_LOGS（log 根資料夾）、REGRESS_QUIET（判定卡死的秒數），測試用。
"""
import argparse
import ctypes
import heapq
import json
import os
import re
import shutil
import signal
import statistics
import subprocess
import sys
import tempfile
import threading
import time
import tomllib
from collections import Counter
from datetime import datetime, timedelta
from pathlib import Path

PLAN_NAME = 'regress-plan.toml'
SCOPES = {'full': '全套', 'smoke': '冒煙', 'items': '指定'}
SHARED, EXCLUSIVE = 'shared:', 'exclusive'

# 預估（規格 §4）
MARGIN, MARGIN_SEC = 1.15, 3          # 印出來的預估留的餘裕：目標是比實際多估 10–20%
DEFAULT_SEC = 10                      # 紀錄與基準都沒有時，一個測項當作幾秒
MIN_SAME = 3                          # 同範圍的紀錄滿幾次，才可以估得比基準短
MIN_SPEED_ITEMS = 5                   # 至少幾個測項才算得出這台的快慢
SMOKE_LIGHT = 0.9                     # 冒煙時電腦比較閒，用時約是全套時的這個倍數
# 基準用時（規格 §7）
TOLERANCE, TOLERANCE_SEC = 0.3, 2     # 基準和實測差超過這兩個才改，免得平常的波動每次都改到
MIN_FULL = 3                          # 改既有的基準至少要幾次全套
# 時限與卡死（規格 §6）
DEFAULT_TIMEOUT = 300                 # 計畫沒寫 timeout 時的時限（單獨跑的上限，秒）
BUSY_FACTOR = 3                       # 並行時整台電腦忙，時限給幾倍（只用來抓一直不結束的）
QUIET_SEC = 120                       # 超過自己的預估之後，連續幾秒沒有進度就判定卡死
BUSY_CPU = 1                          # 又用了幾秒 CPU 才算有進度：閒著等的行程偶爾也會動一下
# 排程分析（規格 §8）
WORTH, WORTH_SEC = 0.02, 0.2          # 省不到這兩個的改法不列
# 保留
KEEP_ROWS = 20                        # 每個測項、每種範圍留幾筆用時
KEEP_LOGS = 5                         # 留幾次的 log（另外留最近一次有紅的全套）


# ---------------------------------------------------------------- 計畫

class Plan:
    def __init__(self, path):
        self.path = Path(path).resolve()
        with open(self.path, 'rb') as f:
            data = tomllib.load(f)
        self.settings, self.caps = data.get('settings', {}), data.get('resources', {})
        self.items = [{'smoke': False, 'covers': [], 'files': [], 'parallel': 'yes', 'timeout': DEFAULT_TIMEOUT, **it}
                      for it in data.get('item', [])]
        self.root = (self.path.parent / self.settings.get('root', '.')).resolve()
        self.check()

    def check(self):
        bad, names = [], set()
        for i, it in enumerate(self.items):
            name = it.get('name')
            if not name or not isinstance(it.get('run'), list) or not it['run']:
                bad.append(f'第 {i + 1} 個測項（{name or "沒有名稱"}）要有 name，和清單形式的 run')
                continue
            if name in names:
                bad.append(f'測項名稱重複：{name}')
            names.add(name)
            p = it['parallel']
            if p not in ('yes', EXCLUSIVE) and not (p.startswith(SHARED) and all(resources(it))):
                bad.append(f'{name} 的 parallel 只能是 "yes"、"shared:<資源>[,<資源>]" 或 "exclusive"：{p!r}')
            elif p != 'yes' and not str(it.get('note', '')).strip():
                bad.append(f'{name} 不能並行，要在 note 寫原因')
            if 'sec' in it and 'sec_draft' in it or any(
                    type(it[k]) not in (int, float) or it[k] <= 0 for k in ('sec', 'sec_draft') if k in it):
                bad.append(f'{name} 的基準用時 sec、sec_draft 只能有一個，而且要大於 0')
        bad += [f'[resources] {k} 要是 1 以上的整數' for k, v in self.caps.items() if type(v) is not int or v < 1]
        if not self.items:
            bad.append('沒有任何測項')
        if bad:
            raise ValueError(f'{self.path.name}：' + '；'.join(bad))

    def workers(self):
        """預設同時跑幾個：settings.workers 是 1 以下的小數就當作邏輯核心數的比例，其他是固定的個數。"""
        share = self.settings.get('workers', 0.5)
        return max(2, int((os.cpu_count() or 4) * share)) if share <= 1 else int(share)

    def unregistered(self):
        """磁碟上符合 settings.test_files、卻沒有測項負責的檔；和測項寫了、磁碟上沒有的檔。"""
        patterns = self.settings.get('test_files', [])
        disk = {p.relative_to(self.root).as_posix() for g in patterns for p in self.root.glob(g) if p.is_file()}
        planned = {f for it in self.items for f in it['files']}
        return ([f'磁碟上有、計畫沒登記：{f}' for f in sorted(disk - planned)] if patterns else []) + \
               [f'計畫有、磁碟上沒有：{f}' for f in sorted(planned) if not (self.root / f).exists()]


def find_plan(given):
    if given:
        return Path(given)
    here = Path.cwd()
    for folder in (here, *here.parents):
        if (folder / PLAN_NAME).is_file():
            return folder / PLAN_NAME
    raise ValueError(f'找不到 {PLAN_NAME}（從 {here} 往上找）；用 --plan 指定')


def resources(it):
    p = it['parallel']
    return {x.strip() for x in p[len(SHARED):].split(',')} if p.startswith(SHARED) else set()


# ---------------------------------------------------------------- 單項預估（規格 §4.1–§4.3）

def base_of(it):
    """計畫裡的基準用時（秒）：正式的 sec，或還沒有全套紀錄的 sec_draft；沒有是 None。"""
    return it.get('sec', it.get('sec_draft'))


def usable(plan, rows, serial=False):
    """每個測項可以拿來預估的紀錄：綠的、同樣是並行（或 --serial）跑的、而且是基準改成現在這個值之後跑的。"""
    base = {it['name']: base_of(it) for it in plan}
    out = {name: [] for name in base}
    for r in rows:
        if (r.get('result') == 'pass' and r['id'] in base and r.get('base') == base[r['id']]
                and (r.get('workers') == 1) == serial):
            out[r['id']].append(r)
    return out


def slower(then, now):
    """同時跑的從 then 個變成 now 個，每個測項慢幾倍（不會小於 1）。

    核心數的一半以內慢得少，用平方根；超過就是在搶核心，照比例（規格 §4.3 的實測）。
    """
    half = (os.cpu_count() or 4) / 2
    before, after = (n / half if n > half else (n / half) ** 0.5 for n in (then, now))
    return max(1, after / before)


def _last(rows, *scopes, workers=None):
    """最近 5 次的用時；給了 workers（這次同時跑幾個）就把同時跑得比較少時留下的先放大。"""
    return [r['sec'] * (slower(r['workers'], workers) if workers and r.get('workers') else 1)
            for r in rows if r['scope'] in scopes][-5:]


def speed_of(plan, mine, workers=None):
    """這台電腦跑測試要花基準的幾倍時間；能比的測項太少時是 None。

    只跑指定測項時電腦忽閒忽忙，量到的不準：有全套或冒煙就不看它；只有它的時候，只往慢的調。
    """
    def median(secs_of):                    # 基準太短的大半是啟動時間，看不出快慢
        ratios = [statistics.median(secs) / base_of(it) for it in plan
                  if (base_of(it) or 0) >= 1 and (secs := secs_of(mine[it['name']]))]
        return statistics.median(ratios) if len(ratios) >= MIN_SPEED_ITEMS else None

    sure = median(lambda rows: _last(rows, 'full', workers=workers)
                  or [s / SMOKE_LIGHT for s in _last(rows, 'smoke', workers=workers)])
    if sure is not None:
        return sure
    rough = median(lambda rows: _last(rows, 'items', workers=workers))
    return None if rough is None else max(rough, 1)


def estimates(items, rows, scope, serial=False, plan=None, workers=None):
    """回傳（每個測項的預估秒數, 每個測項的依據, 這台的快慢）；依據是 本機、基準、暫定 或 無紀錄。"""
    plan = plan or items
    mine = usable(plan, rows, serial)
    speed = speed_of(plan, mine, workers)
    bases = [b for b in map(base_of, plan) if b]
    fallback = statistics.quantiles(bases, n=4)[2] if len(bases) > 1 else bases[0] if bases else DEFAULT_SEC
    est, source = {}, {}
    for it in items:
        name, base = it['name'], base_of(it)
        scaled = [base * (speed or 1)] if base else []
        same, other = _last(mine[name], scope, workers=workers), _last(mine[name], *SCOPES, workers=workers)
        if same:                            # 變慢馬上跟上，變快慢慢跟
            floor = scaled if len(same) < MIN_SAME else []
            est[name], source[name] = max([statistics.median(same), same[-1], *floor]), '本機'
        elif other:
            est[name], source[name] = max([statistics.median(other), *scaled]), '本機'
        elif scaled:
            est[name], source[name] = scaled[0], '基準' if 'sec' in it else '暫定'
        else:
            est[name], source[name] = fallback * (speed or 1), '無紀錄'
    return est, source, speed


def cautious(sec):
    return sec * MARGIN + MARGIN_SEC


def time_limit(it, workers, speed):
    """並行時整台電腦忙，給計畫時限的 3 倍；這台比較慢時跟著放寬（不縮短）。"""
    return it['timeout'] * (BUSY_FACTOR if workers > 1 else 1) * max(1, speed or 1)


# ---------------------------------------------------------------- 排程與模擬（規格 §5）

class Schedule:
    """下一個跑誰。真正的執行與預估的模擬都用它，兩邊才對得上。

    可並行與共用資源的先跑，exclusive 的留到最後一個一個跑。要用的資源滿了就先派別的。
    同一個資源的測項得排隊，所以用整串還沒跑的總和排序，最長的那一串最早開始。
    """

    def __init__(self, items, est, caps=None):
        self.est, self.caps = est, caps or {}
        self.pending = [it for it in items if it['parallel'] != EXCLUSIVE]
        self.exclusive = sorted((it for it in items if it['parallel'] == EXCLUSIVE), key=lambda it: -est[it['name']])
        self.used, self.running, self.alone = Counter(), 0, False

    def _cap(self, resource):
        return self.caps.get(resource, 1)

    def _weight(self, it):
        own = self.est[it['name']]
        chains = [sum(self.est[o['name']] for o in self.pending if r in resources(o)) / self._cap(r) for r in resources(it)]
        return max([own, *chains]), own

    def pick(self):
        """回傳可以馬上開始的測項；現在沒有就回 None（還有沒跑完的：等別人結束再問）。"""
        if self.alone:
            return None
        ready = [it for it in self.pending if all(self.used[r] < self._cap(r) for r in resources(it))]
        if ready:
            it = max(ready, key=self._weight)
            self.pending.remove(it)
        elif not self.pending and self.exclusive and not self.running:
            it = self.exclusive.pop(0)
        else:
            return None
        return self.take(it)

    def take(self, it):
        self.used.update(resources(it))
        self.running += 1
        self.alone = it['parallel'] == EXCLUSIVE
        return it

    def finish(self, it):
        self.used.subtract(resources(it))
        self.running -= 1
        if it['parallel'] == EXCLUSIVE:
            self.alone = False

    def empty(self):
        return not self.pending and not self.exclusive


def simulate(items, est, workers, running=(), caps=None):
    """照排程規則跑一遍要多久；running 是已經在跑的（測項, 還要幾秒）。"""
    sched, now, heap, seq = Schedule(items, est, caps), 0, [], len(running)
    for n, (it, left) in enumerate(running):
        heapq.heappush(heap, (left, n, sched.take(it)))
    while True:
        while len(heap) < workers and (it := sched.pick()):
            heapq.heappush(heap, (now + est[it['name']], seq, it))
            seq += 1
        if not heap:
            return now
        now, _, it = heapq.heappop(heap)
        sched.finish(it)


def time_left(pending, running, est, workers, caps=None):
    """跑到一半時還要多久；running 是（測項, 已經跑了幾秒）。

    超過自己預估的，當作還要已經跑的一半：拖得越久給得越長，新的預計時間才不會一報再報。
    """
    left = [(it, max(est[it['name']] - spent, spent / 2 if spent > est[it['name']] else 0, 5)) for it, spent in running]
    return simulate(pending, est, workers, left, caps)


# ---------------------------------------------------------------- 排程分析（規格 §8）

def bounds(items, est, workers, caps=None):
    """全套不可能比這些更短：{瓶頸: 秒}。最大的那一個就是瓶頸。"""
    caps = caps or {}
    alone = sum(est[it['name']] for it in items if it['parallel'] == EXCLUSIVE)     # 它跑的時候別人都不能跑
    rest = [it for it in items if it['parallel'] != EXCLUSIVE]
    out = {'worker 不夠': sum(est[it['name']] for it in rest) / workers + alone}
    if rest:
        top = max(rest, key=lambda it: est[it['name']])
        out[f'最長的一項 {top["name"]}'] = est[top['name']] + alone
    for r in sorted({r for it in rest for r in resources(it)}):
        out[f'資源 {r}'] = sum(est[it['name']] for it in rest if r in resources(it)) / caps.get(r, 1) + alone
    return out


def bottleneck(items, est, workers, caps=None):
    """（決定全套最短要多久的是什麼, 最短幾秒）。"""
    limit = bounds(items, est, workers, caps)
    neck = max(limit, key=limit.get)
    alone = sum(est[it['name']] for it in items if it['parallel'] == EXCLUSIVE)
    return 'exclusive 的測項' if alone > limit[neck] / 2 else neck, limit[neck]


def with_workers(est, before, after):
    """同時跑的從 before 個改成 after 個之後，每個測項估幾秒：開得越多，每個越慢。"""
    return {k: v * slower(before, after) for k, v in est.items()}


def moves(items, est, caps, workers, cores):
    """可以縮短全套的每一種改法：（說明, 改完的（items, est, caps, workers））。只列出來，不判斷值不值得。"""
    times = {w: simulate(items, with_workers(est, workers, w), w, caps=caps) for w in range(1, cores + 1)}
    best = min(w for w in times if times[w] <= min(times.values()) * 1.02)
    if best > workers:
        yield f'同時跑改成 {best} 個', (items, with_workers(est, workers, best), caps, best)
    for r in sorted({r for it in items for r in resources(it)}):
        some, cap = [it for it in items if r in resources(it)], caps.get(r, 1)
        if len(some) > cap:
            yield (f'資源 {r}（{len(some)} 項、合計 {short(sum(est[it["name"]] for it in some))}）改成同時可以 {cap + 1} 個',
                   (items, est, {**caps, r: cap + 1}, workers))
    top = max(items, key=lambda it: est[it['name']])
    whole = top.get('part of', top['name'])         # 已經切過的，再多切一段
    parts = [it for it in items if it.get('part of', it['name']) == whole]
    sec, n = sum(est[it['name']] for it in parts), len(parts) + 1
    pieces = [{**top, 'name': f'{whole}#{k}', 'part of': whole} for k in range(1, n + 1)]
    yield (f'把 {whole}（{short(sec)}）切成 {n} 段',
           ([it for it in items if it not in parts] + pieces, {**est, **{it['name']: sec / n for it in pieces}}, caps, workers))
    alone = [it for it in items if it['parallel'] == EXCLUSIVE]
    if alone:
        yield f'{len(alone)} 個 exclusive 的測項改成可以並行', ([{**it, 'parallel': 'yes'} if it in alone else it for it in items], est, caps, workers)


def advise(plan, rows, workers, asked=()):
    """排程分析：同時跑幾個最好、瓶頸是什麼、改哪裡省最多、新測項讓全套多幾秒。只用模擬，不跑測試。"""
    items, caps, cores = plan.items, plan.caps, os.cpu_count() or 4
    est, source, _ = estimates(items, rows, 'full', workers=workers)
    now = simulate(items, est, workers, caps=caps)
    neck, limit = bottleneck(items, est, workers, caps)
    out = [f'排程分析：{len(items)} 個測項、{cores} 個邏輯核心、目前同時跑 {workers} 個（{basis(source, 0)}）',
           f'全部相加 {short(sum(est.values()))}；全套 {short(now)}（沒有加餘裕），下限 {short(limit)}：{neck}', '',
           '| 同時跑 | 全套 | 瓶頸 | worker 忙碌 |', '|---|---|---|---|']
    for w in sorted({*range(1, min(cores, 8) + 1), max(cores * 3 // 4, 1), cores, workers}):
        at = with_workers(est, workers, w)
        t = simulate(items, at, w, caps=caps)
        out.append(f'| {w}{"（目前）" if w == workers else ""} | {short(t)} | {bottleneck(items, at, w, caps)[0]} | '
                   f'{sum(at.values()) / w / t if t else 0:.0%} |')

    def tried(state):
        return sorted(((simulate(*after[:2], after[3], caps=after[2]), text, after)
                       for text, after in moves(*state, cores)), key=lambda x: x[0])

    def free(after):                                # 名額多到不必排隊：每個測項用自己的一份時的樣子
        more = [r for r in after[2] if after[2][r] != caps.get(r, 1)]
        return (f'；完全不必排隊 → {short(simulate(items, est, workers, caps={**caps, more[0]: len(items)}))}' if more else '')

    state, was = (items, est, caps, workers), now
    worth = [x for x in tried(state) if was - x[0] >= max(WORTH_SEC, was * WORTH)]
    out += ['', '**只改一項的話**（省最多的在前面）', '']
    out += [f'{n}. {text} → {short(t)}（省 {short(now - t)}）{free(after)}' for n, (t, text, after) in enumerate(worth, 1)] \
        or ['沒有單獨改一項就明顯變快的地方。']
    steps = []
    while len(steps) < 5 and (t := (best := tried(state)[0])[0]) <= was - max(WORTH_SEC, was * WORTH):
        steps.append(f'{best[1]} → {short(t)}')
        state, was = best[2], t
    if len(steps) > 1:
        out += ['', '**照順序一路改下去**', '', *(f'{n}. {x}' for n, x in enumerate(steps, 1))]
    out += ['', '這些是模擬。多開會讓每個測項變慢，已經照整輪都滿載算進去（偏保守）；調高名額、切開之後也會慢一些，沒有算進去，省下的會比較少。先確認那個資源'
                '真的能同時用、測項真的能切開，每改一項就實際跑一次全套，全綠而且真的變快才留下。']

    fresh = [it for it in items if it['name'] in asked or not asked and 'sec' not in it]
    if fresh and len(fresh) < len(items):
        out += ['', '**新測項讓全套多幾秒**', '']
        for it in fresh:
            more = now - simulate([o for o in items if o is not it], est, workers, caps=caps)
            out.append(f'- {it["name"]}（自己 {short(est[it["name"]])}，{it["parallel"]}）：全套多 {short(max(more, 0))}')
    if text := cpu_note(rows, neck, len(items)):
        out += ['', text]
    return '\n'.join(out)


def cpu_note(rows, neck, size):
    """最近一次跑完的全套（計畫有 size 項）用了多少 CPU、要不要多開；沒有量到時是空字串。"""
    runs = {}
    for r in rows:
        if r.get('run') and r['scope'] == 'full' and r.get('cpu') is not None and r.get('cores'):
            runs.setdefault(r['run'], []).append(r)
    done = [run for run in runs if len(runs[run]) >= size * 0.9]     # 還在跑、中途關掉的不算；之後又加了幾項的還算
    if not done:
        return ''
    last = runs[max(done)]
    begin = [datetime.fromisoformat(r['start']).timestamp() for r in last]
    wall = max(b + r['sec'] for b, r in zip(begin, last)) - min(begin)
    share = sum(r['cpu'] for r in last) / wall / last[0]['cores'] if wall else 0
    return (f'最近一次全套（{last[0]["workers"]} 個同時跑）CPU 平均用了 {share:.0%}。'
            + ('已經差不多用滿：再多開，每個測項都會變慢。' if share > 0.9 else
               f'瓶頸是「{neck}」，多開沒有用，先改瓶頸。' if neck != 'worker 不夠' else
               '還有餘裕，瓶頸又是 worker 不夠：可以多開 1–2 個試一次，真的變快才留下。' if share < 0.7 else ''))


# ---------------------------------------------------------------- 顯示

def say(text):
    """印在畫面上。接收輸出的程式先關掉了（例：接 | head）就不再印，測試照樣跑完。"""
    try:
        print(text, flush=True)
    except OSError:
        sys.stdout = open(os.devnull, 'w', encoding='utf-8')


def hms(sec):
    sec = round(sec)
    return f'{sec // 3600:02d}:{sec // 60 % 60:02d}:{sec % 60:02d}'


def short(sec):
    """排程分析用：不到 1 分鐘時顯示到小數一位，小專案才看得出差別。"""
    return f'{sec:.1f} 秒' if round(sec, 1) < 60 else hms(sec)


def basis(source, speed):
    """預估的依據各幾項：看得出這次的預估有多可靠。"""
    n = {k: list(source.values()).count(k) for k in ('本機', '基準', '暫定', '無紀錄')}
    if n['無紀錄'] == len(source):
        return f'無紀錄 {len(source)}'
    text = '依據：' + '、'.join(f'{k} {v}' for k, v in n.items() if v)
    return text + ('，還沒校正這台的快慢' if speed is None and n['基準'] + n['暫定'] else '')


def estimate_line(items, scope, total, note):
    n = Counter('並行' if it['parallel'] == 'yes' else '獨佔' if it['parallel'] == EXCLUSIVE else '共用' for it in items)
    now = datetime.now()
    return (f'{SCOPES[scope]}：{len(items)} 個測項（並行 {n["並行"]}、共用 {n["共用"]}、獨佔 {n["獨佔"]}；'
            f'{note}）｜預估 {hms(total)}｜開始 {now:%Y-%m-%d %H:%M:%S} → '
            f'預計 {now + timedelta(seconds=total):%Y-%m-%d %H:%M:%S} 完成')


# ---------------------------------------------------------------- 基準用時（規格 §7）

def paces(rows):
    """每一輪全套整台電腦的快慢：那一輪「用時 ÷ 當時的基準」的中位數。"""
    ratios = {}
    for r in rows:
        if r.get('run') and r['scope'] == 'full' and r.get('result') == 'pass' and (r.get('base') or 0) >= 1:
            ratios.setdefault(r['run'], []).append(r['sec'] / r['base'])
    return {run: statistics.median(v) for run, v in ratios.items() if len(v) >= MIN_SPEED_ITEMS}


def new_baselines(plan, rows):
    """用這台的紀錄算出要改的基準：{測項: (鍵, 秒數)}。

    寫進去的是基準那台的速度，所以每一筆先除以那一輪整台的快慢：這台比較慢、或那天剛好在忙，都不是測項變長。
    """
    mine = usable(plan, rows)
    speed, pace = speed_of(plan, mine) or 1, paces(rows)
    out = {}
    for it in plan:
        rs, old = mine[it['name']], base_of(it)
        full = [r['sec'] / pace.get(r.get('run'), speed) for r in rs if r['scope'] == 'full']
        recent = _last(rs, *SCOPES)
        if 'sec' in it:
            key, sec = 'sec', _changed(full, old)
        elif full:
            key, sec = 'sec', statistics.median(full[-5:])
        else:
            key, sec = 'sec_draft', max(recent[-3:]) / speed if recent else None
        if sec is None or key in it and abs(sec - old) <= max(old * TOLERANCE, TOLERANCE_SEC):
            continue
        out[it['name']] = (key, round(max(sec, 0.1), 1) if sec < 10 else round(sec))
    return out


def _changed(full, old):
    """既有的基準依最近 3 次全套該是多少；次數不夠是 None。

    每台電腦擅長的不一樣，直接拿秒數比，兩台會輪流把基準改來改去。所以和這個基準底下最早的紀錄比，
    照變化的比例改：只有這台自己看到它變短才會調低。比基準長很多時直接往上調（預估寧可偏長）。
    """
    if len(full) < MIN_FULL:
        return None
    now, first = statistics.median(full[-MIN_FULL:]), full[:-MIN_FULL][:MIN_FULL]
    return max(now, old * now / min(first) if first else old)


def edit_plan(text, changes):
    """只改（或在 name 的下一行加上）每個測項的 sec、sec_draft，其他內容與換行照舊；改完重新解析，不符就不寫。"""
    lines, name, spot = text.splitlines(keepends=True), None, {}
    for i, line in enumerate(lines):
        if line.startswith('['):
            name = None
        elif m := re.match(r'name\s*=\s*"([^"]+)"', line):
            name = m[1]
            if name in changes:
                spot.setdefault(name, (i, False))
        elif name in changes and re.match(r'(sec|sec_draft)\s*=', line):
            spot[name] = (i, True)
    for name, (i, replace) in sorted(spot.items(), key=lambda x: -x[1][0]):
        key, sec = changes[name]
        body = lines[i].rstrip('\r\n')
        end = lines[i][len(body):] or ('\r\n' if '\r\n' in text else '\n')
        new = f'{key} = {sec}{end}'
        lines[i:i + 1] = [new] if replace else [body + end, new]
    out = ''.join(lines)
    want = tomllib.loads(text)
    for it in want['item']:
        if it['name'] in changes:
            it.pop('sec', None)
            it.pop('sec_draft', None)
            it.update([changes[it['name']]])
    if tomllib.loads(out) != want:
        raise ValueError(f'計畫檔的寫法認不出來，沒有改：{"、".join(changes)}')
    return out


def save_baseline(plan, rows):
    """更新計畫的基準用時。回傳（說明, 是不是每個測項都有基準了）。"""
    changes = new_baselines(plan.items, rows)
    lost = [it['name'] for it in plan.items if base_of(it) is None and it['name'] not in changes]
    lost = f'還沒有紀錄：{"、".join(lost)}，先用 regress.py {",".join(lost)} 跑綠再執行一次' if lost else ''
    if not changes:
        return lost or '基準用時不用改', not lost
    text = edit_plan(plan.path.read_bytes().decode('utf-8'), changes)
    tmp = plan.path.with_name(f'{plan.path.name}.{os.getpid()}.tmp')
    try:
        tmp.write_bytes(text.encode('utf-8'))
        os.replace(tmp, plan.path)
    finally:
        tmp.unlink(missing_ok=True)
    old = {it['name']: it for it in plan.items}
    groups = {'新增': [], '暫定': [], '轉正': [], '調整': []}
    for name, (key, sec) in changes.items():
        was = base_of(old[name])
        kind = '暫定' if key == 'sec_draft' else '新增' if was is None else '調整' if 'sec' in old[name] else '轉正'
        groups[kind].append(f'{name} {sec}' if was is None else f'{name} {was}→{sec}')
    return (f'基準用時寫進 {plan.path.name}（秒），記得 commit：'
            + '；'.join(f'{k} {len(v)}（{"、".join(v)}）' for k, v in groups.items() if v) + (f'\n{lost}' if lost else '')), not lost


def baseline_hint(plan, rows, ran, full_green):
    """什麼時候該更新基準；不用時是空字串。"""
    missing = [it['name'] for it in ran if base_of(it) is None]
    if missing:
        return (f'還沒有基準用時：{"、".join(missing)}。跑綠之後執行 regress.py --save-baseline，和測試一起 commit；'
                f'再用 regress.py --advise 看它們讓全套多幾秒')
    n = len(new_baselines(plan.items, rows)) if full_green else 0
    return f'基準用時可以更新 {n} 項：regress.py --save-baseline，改完 commit' if n else ''


# ---------------------------------------------------------------- 用時紀錄（規格 §3.2）

def _git(root, *args):
    p = subprocess.run(['git', *args], cwd=root, stdin=subprocess.DEVNULL, capture_output=True, timeout=60)
    if p.returncode:
        raise ValueError(f'git {" ".join(args)} 失敗：{p.stderr.decode("utf-8", "replace").strip()}')
    return p.stdout.decode('utf-8', 'replace')


def logs_root(root):
    return Path(os.environ.get('REGRESS_LOGS') or Path(tempfile.gettempdir()) / f'regress-{root.name}')


def timings_file(root):
    """放在 git 的共用資料夾：同一個 repo 的所有工作目錄（worktree）共用，也不會被 commit。"""
    if os.environ.get('REGRESS_DATA'):
        return Path(os.environ['REGRESS_DATA']) / 'timings.jsonl'
    try:
        common = (root / _git(root, 'rev-parse', '--git-common-dir').strip()).resolve()
        return common / 'regress' / 'timings.jsonl'
    except (ValueError, OSError):
        return logs_root(root) / 'timings.jsonl'


def _parse_row(line):
    try:
        r = json.loads(line)
        return r if isinstance(r, dict) and isinstance(r['id'], str) and r['sec'] >= 0 and r['scope'] else None
    except (ValueError, KeyError, TypeError):
        return None


def read_timings(path):
    try:
        lines = path.read_text(encoding='utf-8', errors='replace').splitlines()
    except OSError:
        return []
    return [r for r in map(_parse_row, lines) if r]


def append_timing(path, row):
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, 'ab') as f:
        f.write((json.dumps(row, ensure_ascii=False) + '\n').encode('utf-8'))


def trim_timings(path):
    """每個測項、每種範圍只留最近 20 筆（常跑冒煙的，全套的紀錄才不會被擠掉）；讀不懂的行原樣留著。"""
    try:
        lines = path.read_text(encoding='utf-8', errors='replace').splitlines()
        seen, kept = Counter(), []
        for line in reversed(lines):
            if r := _parse_row(line):
                seen[r['id'], r['scope']] += 1
                if seen[r['id'], r['scope']] > KEEP_ROWS:
                    continue
            kept.append(line)
        if len(kept) < len(lines):
            tmp = path.with_name(f'{path.name}.{os.getpid()}.tmp')
            tmp.write_bytes(''.join(f'{x}\n' for x in reversed(kept)).encode('utf-8'))
            os.replace(tmp, path)
    except OSError:
        pass                                # 紀錄只影響預估，不影響測試結果


# ---------------------------------------------------------------- 範圍（規格 §2）

def _covered(path, pattern):
    return path.startswith(pattern) if pattern.endswith('/') else path == pattern


def affected(plan, base):
    """依改過的檔（已 commit、還沒 commit、新檔）選測項，加上冒煙。回傳（測項, 沒有測項涵蓋的程式檔）。"""
    changed = set()
    for args in (('diff', '--relative', '--name-only', f'{base}...HEAD'), ('diff', '--relative', '--name-only', 'HEAD'),
                 ('ls-files', '--others', '--exclude-standard')):
        changed |= set(filter(None, _git(plan.root, '-c', 'core.quotepath=off', *args).splitlines()))
    if any(_covered(c, p) for c in changed for p in plan.settings.get('everything', [])):
        return plan.items, []
    hit = [it for it in plan.items if it['smoke'] or any(_covered(c, p) for c in changed for p in it['covers'] + it['files'])]
    lost = sorted(c for c in changed if any(_covered(c, p) for p in plan.settings.get('sources', []))
                  and not any(_covered(c, p) for it in plan.items for p in it['covers']))
    return hit, lost


def select(plan, what, base):
    if base:
        picked, lost = affected(plan, base)
        return picked, 'items', lost
    if not what or what == 'full':
        return plan.items, 'full', []
    if what == 'smoke':
        return [it for it in plan.items if it['smoke']], 'smoke', []
    names = [x.strip() for x in what.split(',') if x.strip()]
    if unknown := [n for n in names if n not in {it['name'] for it in plan.items}]:
        raise ValueError(f'計畫裡沒有這些測項：{", ".join(unknown)}')
    return [it for it in plan.items if it['name'] in names], 'items', []


# ---------------------------------------------------------------- 執行（規格 §6）

class TreeCpu:
    """一個行程和它開的所有行程總共用了幾秒 CPU（Windows 的 Job 物件，結束的也算在內）；量不到時是 None。"""

    class _Info(ctypes.Structure):          # JOBOBJECT_BASIC_ACCOUNTING_INFORMATION
        _fields_ = [('user', ctypes.c_int64), ('kernel', ctypes.c_int64), ('period', ctypes.c_int64 * 2),
                    ('counts', ctypes.c_uint32 * 4)]

    def __init__(self, proc):
        self.job = None
        if os.name != 'nt':
            return
        handle, self.api = ctypes.c_void_p, ctypes.WinDLL('kernel32', use_last_error=True)
        self.api.CreateJobObjectW.restype = handle
        self.api.CreateJobObjectW.argtypes = (handle, ctypes.c_wchar_p)
        self.api.AssignProcessToJobObject.argtypes = (handle, handle)
        self.api.QueryInformationJobObject.argtypes = (handle, ctypes.c_int, handle, ctypes.c_uint32, handle)
        self.api.CloseHandle.argtypes = (handle,)
        self.job = self.api.CreateJobObjectW(None, None)
        if self.job and not self.api.AssignProcessToJobObject(self.job, int(proc._handle)):
            self.close()

    def seconds(self):
        info = self._Info()
        if self.job and self.api.QueryInformationJobObject(self.job, 1, ctypes.byref(info), ctypes.sizeof(info), None):
            return (info.user + info.kernel) / 1e7
        return None

    def close(self):
        if self.job:
            self.api.CloseHandle(self.job)
            self.job = None


class Runner:
    def __init__(self, items, est, workers, scope, log_dir, timings, root, *, caps=None, ran=None, progress=False,
                 speed=None):
        self.items, self.est, self.workers, self.scope = items, est, workers, scope
        self.log_dir, self.timings, self.root, self.show = log_dir, timings, root, progress
        self.caps, self.ran, self.speed = caps, ran, speed
        self.patience = float(os.environ.get('REGRESS_QUIET') or QUIET_SEC) * max(1, speed or 1)
        self.quiet = {}                     # 測項 → 已經幾秒沒有進度（跑完的是最久的那一次）
        self.cpu = {}                       # 測項 → 整棵行程樹用了幾秒 CPU；量不到是 None
        self.sched = Schedule(items, est, caps)
        self.cond = threading.Condition()
        self.results = {}
        self.started = {}                   # 正在跑的測項 → (測項, 開始的時刻)
        try:
            self.commit = _git(root, 'rev-parse', '--short', 'HEAD').strip()
        except (ValueError, OSError):
            self.commit = ''

    def progress(self, text, show=None):
        line = f'{datetime.now():%H:%M:%S} {text}'
        try:
            with open(self.log_dir / 'progress.txt', 'a', encoding='utf-8') as f:
                f.write(line + '\n')
        except OSError:
            pass                            # 進度只給人看：寫不進去也要把測試跑完
        if self.show if show is None else show:
            say(line)

    def run(self, budget):
        """跑完才回來；過了 budget 秒還沒跑完就印新的預計時間，不讓等的人不知道還要多久。"""
        due = time.monotonic() + budget
        threads = [threading.Thread(target=self._work, daemon=True) for _ in range(min(self.workers, len(self.items)))]
        for t in threads:
            t.start()
        for t in threads:
            while t.is_alive():
                t.join(max(due - time.monotonic(), 0.01))
                if t.is_alive() and time.monotonic() >= due:
                    due = time.monotonic() + self.late()

    def late(self):
        """印出還剩什麼與新的預計完成時間；回傳新的預估還要幾秒。"""
        with self.cond:
            now = time.monotonic()
            running = [(it, now - t0) for it, t0 in self.started.values()]
            waiting = self.sched.pending + self.sched.exclusive
            left = cautious(time_left(waiting, running, self.est, self.workers, self.caps))
            names = [it['name'] + (f'（已經 {self.quiet[it["name"]]:.0f} 秒沒有進度）' if self.quiet.get(it['name'], 0) >= 30 else '')
                     for it, _ in running]
            what = f'正在跑：{"、".join(names)}' + (f'；還沒開始 {len(waiting)} 項' if waiting else '')
            line = (f'⏰ 比預計的久：還有 {len(running) + len(waiting)} 項沒跑完（{what}）｜'
                    f'新的預計 {datetime.now() + timedelta(seconds=left):%Y-%m-%d %H:%M:%S} 完成')
            say(line)
            self.progress(line, show=False)         # 上面已經印在畫面上
        return left

    def _work(self):
        while True:
            with self.cond:
                while (it := self.sched.pick()) is None:
                    if self.sched.empty():
                        return
                    self.cond.wait()
                self.started[it['name']] = it, time.monotonic()
                self.progress(f'開始 {it["name"]}（預估 {self.est[it["name"]]:.0f} 秒）')
            try:
                res = self._one(it)
            except Exception as e:          # 執行器自己的錯也算這個測項紅，不能悄悄少跑
                res = {'result': 'fail', 'sec': 0, 'note': f'執行器出錯：{type(e).__name__}: {e}', 'log': ''}
            with self.cond:
                self.results[it['name']] = res
                self.started.pop(it['name'], None)
                self.sched.finish(it)
                self.progress(f'{RESULT_TEXT[res["result"]]} {it["name"]} {res["sec"]:.1f} 秒'
                              f'（{len(self.results)}／{len(self.items)}）')
                self.cond.notify_all()

    def _command(self, it):
        first, *rest = [x.replace('{python}', sys.executable) for x in it['run']]
        local = self.root / first           # repo 裡的程式（例：.venv/Scripts/python）；其他的從 PATH 找，Windows 的 .cmd 也找得到
        return [str(local) if local.is_file() else shutil.which(first) or first, *rest]

    def _one(self, it):
        name = it['name']
        log = self.log_dir / f'{re.sub(r"[^A-Za-z0-9_.-]", "_", name)}.txt'
        tmp = tempfile.mkdtemp(prefix='rr-')
        env = {**os.environ, 'TEMP': tmp, 'TMP': tmp, 'TMPDIR': tmp, 'PYTHONUNBUFFERED': '1',
               'REGRESS_STACK': str(self.patience / 2)}
        limit = time_limit(it, self.workers, self.speed)
        started, t0, note = datetime.now().astimezone(), time.monotonic(), ''
        try:
            with open(log, 'wb') as f:
                p = subprocess.Popen(self._command(it), cwd=self.root, env=env, stdin=subprocess.DEVNULL, stdout=f,
                                     stderr=subprocess.STDOUT, start_new_session=os.name != 'nt')
                code, ended = self._watch(name, p, f, limit)
                if ended:
                    kill_tree(p)
            sec = int((time.monotonic() - t0) * 1000) / 1000
            text = log.read_text(encoding='utf-8', errors='replace')
            if ended:
                where = stuck_at(text, self.root)
                result, note = ended, (f'超過 {limit:.0f} 秒' if ended == 'timeout' else
                                       f'已經 {self.quiet[name]:.0f} 秒沒有進度（沒有新的輸出，CPU 也沒有動）')
                note += f'，停在 {where}' if where else ''
            else:
                result, note = judge(code, text, it.get('ran', self.ran))
            if result == 'hang':
                line = f'⛔ 判定卡死：{name} {note}。已經結束它、算紅，其他測項繼續跑'
                say(line)
                self.progress(line, show=False)
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
        with self.cond:
            try:
                cpu = self.cpu.get(name)
                append_timing(self.timings, {
                    'id': name, 'start': started.isoformat(), 'sec': sec, 'result': result,
                    'workers': self.workers, 'commit': self.commit, 'scope': self.scope, 'base': base_of(it),
                    'run': self.log_dir.name, 'quiet': round(self.quiet.get(name, 0), 1),
                    'cpu': None if cpu is None else round(cpu, 1), 'cores': os.cpu_count()})
            except OSError as e:            # 紀錄只影響下次的預估，不影響測試結果
                self.progress(f'用時沒有記下來（{name}）：{e}')
        return {'result': result, 'sec': sec, 'note': note, 'log': str(log), 'tests': count_of(text, it.get('ran', self.ran))}

    def _watch(self, name, p, out, limit):
        """等它跑完，每秒看一次有沒有進度。回傳（結束碼, ''），或（None, 'timeout' 或 'hang'）：還沒結束，要由呼叫的人結束它。

        進度 = 有新的輸出，或整棵行程樹又用了一點 CPU。超過寬鬆的預估、又很久沒有進度，才判定卡死。
        """
        start = seen = time.monotonic()
        size, used, longest, allowed = 0, 0, 0, cautious(self.est[name])
        cpu = TreeCpu(p)
        try:
            while True:
                try:
                    return p.wait(max(0.01, min(1, start + limit - time.monotonic()))), ''
                except subprocess.TimeoutExpired:
                    pass
                now, new_size, new_used = time.monotonic(), os.fstat(out.fileno()).st_size, cpu.seconds()
                if new_used is None or new_size != size or new_used - used >= BUSY_CPU:
                    seen, size, used = now, new_size, new_used or 0
                self.quiet[name] = now - seen
                longest = max(longest, now - seen)
                if now - start >= limit:
                    return None, 'timeout'
                if now - seen >= self.patience and now - start > allowed:
                    return None, 'hang'
        finally:
            self.quiet[name], self.cpu[name] = longest, cpu.seconds()
            cpu.close()


RESULT_TEXT = {'pass': '綠', 'fail': '紅', 'timeout': '逾時', 'hang': '卡死'}


def kill_tree(p):
    if os.name == 'nt':
        subprocess.run(['taskkill', '/T', '/F', '/PID', str(p.pid)], stdin=subprocess.DEVNULL, capture_output=True,
                       timeout=60)
    else:
        try:
            os.killpg(p.pid, signal.SIGKILL)        # 開的時候給了自己的 session，整組一起結束
        except ProcessLookupError:
            pass
    try:
        p.wait(30)
    except subprocess.TimeoutExpired:
        pass


def count_of(text, ran):
    """從輸出讀「跑了幾條」（最後一次出現的）；沒有設定樣式、或對不到時是 None。"""
    m = re.findall(ran, text, re.M) if ran else []
    return int(m[-1]) if m else None


def judge(code, text, ran):
    if code:
        return 'fail', first_error(text) or f'結束碼 {code}'
    if ran:
        n = count_of(text, ran)
        if n is None:
            return 'fail', '結束碼是 0，但輸出裡找不到跑了幾條（計畫的 ran 對不到）'
        if n == 0:                          # 一條都沒跑（例：找不到工具而整支略過）不能當成綠
            return 'fail', '結束碼是 0，但一條都沒有跑'
    return 'pass', ''


def stuck_at(text, root):
    """停在哪裡：log 裡有 Python faulthandler 的執行緒位置就用它（最裡面那一層屬於這個 repo 的），沒有就用最後一行輸出。"""
    here = os.path.normcase(str(root)) + os.sep
    for thread in reversed(re.split(r'^(?:Current t|T)hread 0x', text.rpartition('Timeout (')[2], flags=re.M)[1:]):
        frames = [f for f in re.findall(r'File "([^"]+)", line (\d+) in (\S+)', thread)
                  if os.path.normcase(f[0]).startswith(here) and 'site-packages' not in f[0]]
        named = [f[2] for f in frames if re.match(r'test|setUp|tearDown', f[2])]
        if named:
            return f'{Path(frames[0][0]).relative_to(root).as_posix()}:{frames[0][1]}（{named[-1]}）'
    lines = [x.strip() for x in text.splitlines() if x.strip()]
    return f'最後一行輸出「{_cell(lines[-1], 80)}」之後' if lines else ''


def first_error(text):
    """log 裡第一個失敗的錯誤行（認得 unittest、pytest、node:test、jest、vitest、go test 的寫法）；找不到就用失敗的測試名稱。"""
    head = re.search(r'^\s*(?:(?:FAIL|ERROR|FAILED)\b|--- FAIL|not ok\b|[✕✗✖×●]\s).*', text, re.M)
    for body in (text[head.start():] if head else text, text):
        if m := re.search(r'^\s*(?:E\s+)?(?:error: )?[\'"]?[A-Za-z_][\w.]*(?:Error|Exception|Expired|Interrupt)\b.*', body, re.M):
            return m[0].strip()
    return head[0].strip() if head else ''


# ---------------------------------------------------------------- 報告（規格 §3.4）

def _cell(text, limit=200):
    text = ' '.join(str(text).split()).replace('|', '\\|')
    return text if len(text) <= limit else text[:limit] + '…'


def report(run, total_est, begun, sec, mismatch, show_all):
    items, res = run.items, run.results
    bad = [it['name'] for it in items if res.get(it['name'], {}).get('result') != 'pass']
    tests = [r['tests'] for r in res.values() if r.get('tests') is not None]
    out = ['']
    if bad or mismatch:
        out.append(f'❌ 失敗 {len(bad)}／{len(items)}' + (f'，另有 {len(mismatch)} 支檔對不上' if mismatch else ''))
    else:
        out.append(f'✅ ALL GREEN {len(items)}／{len(items)}')
    diff = sec - total_est
    out.append((f'{sum(tests)} 條測試｜' if tests else '')
               + f'用時 {hms(sec)}（預估 {hms(total_est)}，差 {"+" if diff >= 0 else "−"}{hms(abs(diff))}）｜'
                 f'{begun:%Y-%m-%d %H:%M:%S} → {datetime.now():%Y-%m-%d %H:%M:%S}｜{run.workers} 個 worker'
               + (f'｜CPU 平均 {sum(run.cpu.values()) / sec / (os.cpu_count() or 1):.0%}'
                  if sec and run.cpu and None not in run.cpu.values() else ''))
    if bad:
        rows = [f'| {n} | {RESULT_TEXT[res[n]["result"]]} | {res[n]["sec"]:.1f} 秒 | `{res[n]["log"]}` | {_cell(res[n]["note"])} |'
                if n in res else f'| {n} | 沒有跑到 | | | |' for n in bad]
        out += ['', '**失敗、逾時、卡死**', '', '| 測項 | 結果 | 用時 | log | 第一個錯誤 |', '|---|---|---|---|---|', *rows[:20]]
        if len(rows) > 20:
            (run.log_dir / 'failures.txt').write_text('\n'.join(rows), encoding='utf-8')
            out.append(f'其餘 {len(rows) - 20} 個寫在 `{run.log_dir / "failures.txt"}`')
    order = sorted((it for it in items if it['name'] in res), key=lambda it: -res[it['name']]['sec'])
    listed = order if show_all or len(order) <= 30 else order[:10]
    out += ['', '**用時**' + ('' if len(listed) == len(order) else '（最慢的 10 個）'), '',
            '| 測項 | 並行 | 實際 | 預估 |', '|---|---|---|---|']
    out += [f'| {it["name"]} | {it["parallel"]} | {res[it["name"]]["sec"]:.1f} | {run.est[it["name"]]:.1f} |' for it in listed]
    if len(listed) < len(order):
        groups = Counter()
        for it in order:
            groups[it['parallel']] += res[it['name']]['sec']
        out += ['', '各段合計：' + '、'.join(f'{k} {v:.0f} 秒' for k, v in groups.items())]
    if mismatch:
        out += ['', '**對不上的**（計畫與磁碟）', '', *(f'- {x}' for x in mismatch)]
    out += ['', f'log：`{run.log_dir}`｜用時紀錄：`{run.timings}`']
    return '\n'.join(out), bool(bad or mismatch)


def new_log_dir(root):
    root.mkdir(parents=True, exist_ok=True)
    stamp = f'{datetime.now():%Y%m%d-%H%M%S}'
    for n in range(100):
        path = root / f'{stamp}-{n:02d}'
        try:
            path.mkdir()
            return path
        except FileExistsError:
            continue
    raise OSError(f'建不出 log 資料夾：{root}')


def prune_logs(root):
    """只動自己建的（名稱是時間）：留最近 5 次，加上最近一次有紅的全套。"""
    dirs = sorted((d for d in root.iterdir() if d.is_dir() and re.fullmatch(r'\d{8}-\d{6}-\d\d', d.name)), reverse=True)
    keep = set(dirs[:KEEP_LOGS])
    keep |= set([d for d in dirs if (d / 'RED-FULL').exists()][:1])
    # 還沒跑完的是別的工作目錄正在跑的：不能刪；一天前的當作中途被關掉
    recent = f'{datetime.now() - timedelta(days=1):%Y%m%d-%H%M%S}'
    keep |= {d for d in dirs if not (d / 'DONE').exists() and d.name > recent}
    for d in dirs:
        if d not in keep:
            shutil.rmtree(d, ignore_errors=True)


# ---------------------------------------------------------------- 入口

def main(argv=None):
    for stream in (sys.stdout, sys.stderr):         # Windows 的主控台預設不是 UTF-8：印 ⏰、⛔ 會出錯
        stream.reconfigure(encoding='utf-8', errors='replace')
    ap = argparse.ArgumentParser(prog='regress.py', description='回歸執行器：開跑前報幾點幾分跑完')
    ap.add_argument('what', nargs='?', help='沒給＝全套；smoke＝冒煙；或用逗號隔開的測項名稱')
    ap.add_argument('--plan', help=f'測試計畫（預設從目前的資料夾往上找 {PLAN_NAME}）')
    ap.add_argument('--affected', metavar='基準', help='依改過的檔選測項，加上冒煙（例：main）')
    ap.add_argument('--estimate', action='store_true', help='只印預估')
    ap.add_argument('--serial', action='store_true', help='一次只跑一個測項')
    ap.add_argument('--workers', type=int, help='同時跑幾個（預設：邏輯核心數的一半，或計畫的 settings.workers）')
    ap.add_argument('--all', action='store_true', help='報告列出每個測項的用時')
    ap.add_argument('--progress', action='store_true', help='把進度也印在畫面上')
    ap.add_argument('--advise', action='store_true', help='不跑測試：分析排程的瓶頸；可以指定測項，看它讓全套多幾秒')
    ap.add_argument('--save-baseline', action='store_true', help='不跑測試：用這台的紀錄更新計畫的基準用時')
    ap.add_argument('--check', action='store_true', help='不跑測試：測試檔都有登記、測項都有基準用時')
    args = ap.parse_args(argv)
    try:
        plan = Plan(find_plan(args.plan))
        workers = 1 if args.serial else max(1, args.workers or plan.workers())
        items, scope, lost = select(plan, args.what, args.affected)
        if not items:
            raise ValueError('這個範圍沒有任何測項')
        timings = timings_file(plan.root)
        rows = read_timings(timings)
        if args.save_baseline:
            text, done = save_baseline(plan, rows)
            say(text)
            return 0 if done else 1
    except (ValueError, OSError) as e:
        say(f'REGRESS FAIL {e}')
        return 2
    if args.advise:
        say(advise(plan, rows, workers, [it['name'] for it in items] if args.what else ()))
        return 0
    if args.check:
        bad = plan.unregistered() + [f'沒有基準用時：{it["name"]}（跑綠之後執行 regress.py --save-baseline）'
                                     for it in plan.items if base_of(it) is None]
        say('\n'.join(bad) or f'計畫沒有問題：{len(plan.items)} 個測項')
        return 1 if bad else 0

    est, source, speed = estimates(items, rows, scope, workers == 1, plan.items, workers)
    total = cautious(simulate(items, est, workers, caps=plan.caps))
    say(estimate_line(items, scope, total, basis(source, speed)))
    if lost:
        say('沒有測項涵蓋的程式檔（自己補選測項，並補計畫的 covers）：' + '、'.join(lost))
    if args.estimate:
        return 0

    mismatch = plan.unregistered() if scope == 'full' else []
    log_dir = new_log_dir(logs_root(plan.root))
    run = Runner(items, est, workers, scope, log_dir, timings, plan.root, caps=plan.caps, ran=plan.settings.get('ran'),
                 progress=args.progress, speed=speed)
    begun, t0 = datetime.now(), time.monotonic()
    run.run(total)
    text, red = report(run, total, begun, time.monotonic() - t0, mismatch, args.all)
    say(text)
    if hint := baseline_hint(plan, read_timings(timings), items, scope == 'full' and not red):
        say(f'\n{hint}')
    if red and scope == 'full':
        (log_dir / 'RED-FULL').touch()
    (log_dir / 'DONE').touch()
    trim_timings(timings)
    prune_logs(log_dir.parent)
    return 1 if red else 0


if __name__ == '__main__':
    sys.exit(main())
