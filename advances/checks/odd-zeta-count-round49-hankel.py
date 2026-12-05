"""Lazy phase tests for the mod-343 signed threshold from Round 48."""

from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
from runpy import run_path
from time import monotonic


HERE = Path(__file__).resolve().parent
CORE = run_path(str(HERE / 'odd-zeta-count-round48-fractional-depth.py'))
PHASES, CHILDREN = (CORE[name] for name in ('PHASES', 'CHILDREN'))
BOTTOM, JOIN, KILLED = (CORE[name] for name in ('bottom', 'join', 'killed'))
CORE['interface'].__wrapped__.__globals__.update(PREC=3, MOD=343, RESERVE=4)
CORE['EXAMPLES']['values'] = lru_cache(maxsize=None)(CORE['EXAMPLES']['values'])
DEAD = (True, ((), (), ()))


@lru_cache(maxsize=None)
def signed_at(h, n, chart):
    if h == 0:
        state = BOTTOM(PHASES[chart], n)
    else:
        q, digit = divmod(n, 7)
        children = []
        for j in CHILDREN[chart]:
            child = signed_at(h-1, q, j)
            # A disconnected top factor survives with every later cutoff.
            if child[0]:
                return DEAD
            children.append(child)
        state = JOIN(q % 343, pow(7, h-1, 343), digit, tuple(children))
    return DEAD if state[0] else state


def bad_charts(h, n, first_only=False, hints=()):
    priority = dict.fromkeys(tuple(hints) + tuple(range(len(PHASES))))
    failed = []
    before = monotonic()
    for chart in priority:
        if not KILLED(signed_at(h, n, chart)):
            failed.append(chart)
            if first_only:
                break
    mode = 'witness' if first_only else 'all'
    print(f'h={h} n={n} {mode} bad={failed} ({monotonic()-before:.2f}s)',
          flush=True)
    return tuple(failed)


def threshold(h, low, high, hints=()):
    """Search between a proven bad inclusive lower and a proven good upper."""
    while high - low > 1:
        mid = (low + high) // 2
        witness = bad_charts(h, mid, first_only=True, hints=hints)
        if witness:
            low, hints = mid, witness
        else:
            high = mid
    failed = bad_charts(h, low, hints=hints)
    assert failed
    assert not bad_charts(h, high)
    print(f'threshold h={h} last-bad={low} first-good={high}', flush=True)
    return low, failed


def main():
    parser = ArgumentParser()
    parser.add_argument('--target', type=int, nargs=2, action='append', default=[])
    parser.add_argument('--continue-h3', type=int, metavar='STOP')
    options = parser.parse_args()
    for h, n in options.target:
        bad_charts(h, n)
    if options.continue_h3 is not None:
        last_bad = 8916
        hints = ()
        for h in range(4, options.continue_h3 + 1):
            low = 7*(last_bad-2)
            upper = min(26*7**h, 7*(last_bad+3))
            last_bad, hints = threshold(h, low, upper, hints)


if __name__ == '__main__':
    main()
