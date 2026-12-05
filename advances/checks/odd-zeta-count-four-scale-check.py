"""Exact certificate with a disjoint four-scale correction to the private budget."""

from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
CHECKER = run_path(str(HERE / "odd-zeta-count-private-high-split-check.py"))
LOW = CHECKER["LOW"]
ORIGINAL = LOW["private_envelope"]
TRIM = LOW["TRIM_PRIMES"]
PRIMES = (2,3,5,7,11,13)


@lru_cache(None)
def discounts(cap):
    mean = LOW["JOINT"]["tail_mean_lower"](TRIM)
    hinge = LOW["JOINT"]["hinge_integral"]
    left,right = F(1,5),F(1,4)
    masks = [
        (density,weight)
        for active,density,weight in LOW["WEIGHTED"]["masks"](TRIM)
        if 2 not in active and 3 not in active
    ]
    return [
        sum(density*max(F(0),hinge(weight*mean,threshold,left,right)
                        -hinge(weight,2*threshold,left,right))
            for density,weight in masks)
        for threshold in (cap*F(i,90) for i in range(91))
    ]


def private_envelope(cap,primes,gamma,z_lo):
    assert {2,3} <= set(primes) and F(1,4) <= cap
    lines = ORIGINAL(cap,primes,gamma,z_lo)
    return [(intercept+credit/z_lo,slope)
            for (intercept,slope),credit in zip(lines,discounts(cap),strict=True)]


if __name__ == "__main__":
    LOW["private_envelope"] = private_envelope
    CHECKER["certify"](F(43,100),F(133,400),F(17251005,10**7),F(17251008,10**7),
                       primes=PRIMES,refinement_floor=F(1,10))
