"""Finite branch-and-certify of L=26 inner third layers by phase unions."""

from argparse import ArgumentParser
from collections import deque
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


BASE = Path(__file__).resolve().parent
PRIOR = run_path(str(BASE / "odd-zeta-count-round45-l26-depth.py"))
R45 = PRIOR["R45"]
CUTS = [a for a in PRIOR["CUTS"] if a <= F(1,2)]


def initialize():
    shared = R45["quotient"].__wrapped__.__globals__
    shared.update(P_DIGITS=PRIOR["DIGITS"],MODULUS=PRIOR["MODULUS"],
                  bases=PRIOR["bases"],bottom=PRIOR["bottom"])


def count_points(a,b,window):
    return (b*window).__ceil__()-(a*window).__floor__()-1


def interval_bound(a,b,budget,window):
    zero = PRIOR["inner"](F(0),343)
    assert zero==[854,700,0]
    pending = deque()
    checkpoints = [x for x in [F(0),F(1,8),F(1,4),F(3,8),F(1,2)] if a<=x<=b]
    checkpoints = sorted({a,b,*checkpoints})
    for left,right in zip(checkpoints,checkpoints[1:]):
        assert left in CUTS and right in CUTS
        pending.append((left,right,2))
    stable = []
    for _ in range(budget):
        if not pending:
            break
        left,right,previous = pending.popleft()
        profile = PRIOR["inner"]((left,right),343)
        c = min(previous,profile[-1])
        print(f"{left}..{right}: profile={profile}, bound={c}, "
              f"T=7^5 points={count_points(left,right,window)}",flush=True)
        splits = [x for x in CUTS if left<x<right]
        if c and splits:
            middle = splits[len(splits)//2]
            pending.append((left,middle,c))
            pending.append((middle,right,c))
        else:
            stable.append((left,right,c))
    bound = sorted(stable+list(pending))
    coefficient = sum((r-l)*c for l,r,c in bound)
    sample = sum(count_points(l,r,window)*c for l,r,c in bound)
    print(f"coverage={bound} ; coefficient per T/343={coefficient}, "
          f"T=7^5 upper={sample}; unresolved={len(pending)}",flush=True)
    return bound


if __name__=="__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--range",nargs=2,type=F,default=(F(0),F(1,2)))
    parser.add_argument("--budget",type=int,default=8)
    parser.add_argument("--single",nargs=2,type=F)
    opts = parser.parse_args()
    initialize()
    if opts.single:
        a,b = opts.single
        print(f"{a}..{b}: {PRIOR['inner']((a,b),343)}",flush=True)
    else:
        interval_bound(*opts.range,opts.budget,7**5//343)
