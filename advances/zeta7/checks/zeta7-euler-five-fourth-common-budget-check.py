"""Certified height for adding a final five-block depth-four window."""

from fractions import Fraction as F
from math import factorial, gcd
from pathlib import Path
from runpy import run_path

ROOT=Path(__file__).parent
OLD=run_path(str(ROOT/'zeta7-euler-four-five-sharp-joint-check.py'))


def extend(wider, shapes):
    OLD['verify'](wider,shapes)
    if wider:
        original=(F('.14627'),F('.14630'))
        ceiling=F(45719,360000)+F(1,13)-F(1,17)+F(67,55000)
        chosen=(F('.192'),F('.19201'))
        before=F(69100209,18700000)
        expected=F(69100022,18700000)
    else:
        original=(F('.14814'),F('.14815'))
        ceiling=F('.14820')
        chosen=(F('.192'),F('.19204'))
        before=F(106937,45000)
        expected=F(534676,225000)
    assert F('.188')<chosen[0]<chosen[1]<(F('.1986') if wider else F('.199'))
    delta=chosen[1]-chosen[0]
    extra=max(original)+delta
    assert extra<ceiling
    assert before-delta==expected,(before-delta,expected)
    print('Additional strip',chosen,'last height before small-prime multiplier',
          extra,'new denominator constant',expected,flush=True)


def check_workbench_counts():
    d0=20_000_000_000
    assert F(11,4)**22<8_000_000_000
    assert sum(F(24**i,factorial(i)) for i in range(100))>d0
    assert F('.4275')*d0-1>8_000_000_000
    error=2*F('.481')/(840*22)+F(24,140000)+F(2,8*d0)
    assert F('.005')/8-error>F('.00039')
    for q in range(1,30):
        if gcd(q,30)!=1:
            continue
        for phase in (0,4):
            possibilities=[]
            for m in range(1,30,2):
                t=2*m-4*q
                if (t-phase*q)%6:
                    continue
                residue=(m-1)%5 if phase==0 else (2*m-q)%5
                if residue:
                    continue
                possibilities.append(m)
                assert gcd(m,30)==1
                assert (t+3*q)%(3 if phase==0 else 5)==0
            assert len(possibilities)==1


if __name__=='__main__':
    check_workbench_counts()
    modes=OLD['FOUR']['zerosets']()
    extend(False,modes)
    extend(True,modes)
