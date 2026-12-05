"""Exact margins and combined cost for both four-block repair bands."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
EIGHT = run_path(str(ROOT / 'zeta7-euler-pure-six-eight-band-joint-check.py'))
HIGH = run_path(str(ROOT / 'zeta7-euler-pure-six-high-shift-check.py'))


def verify():
    lam, rho, sigma = F(312,10000), F(3438,10000), F(3,8)
    low_four = (F(2001,10000),F(2082,10000))
    high_width = F(24,1000)
    low_width = low_four[1]-low_four[0]
    height = max(F(63,1000)+high_width, F(1165,10000)+low_width,lam+2*high_width)
    assert height == F(1246,10000)
    EIGHT['window_margins'](lam,rho,F(166,1000),F(110,1000),eight_start=rho/3)

    for x in low_four:
        b,u = 1-4*x,sigma-x
        assert lam < F(15,100) < F(16,100) < u < b < x
        assert F(15,100)+3*x > 2*sigma and 1-3*x > sigma

    a,lower = 1-sigma, F(3045,1000)
    t = lam/a
    assert EIGHT['exp_upper'](lower) < (1-rho)/lam
    assert lam*lower+a*(t-t*t/2) > F(12542,100000) > height
    HIGH['envelope_bounds'](a,rho,F(610621,10**6),F(610622,10**6),20000,14456)
    log_two = F(34657,50000)
    assert EIGHT['exp_upper'](log_two) < 2
    assert F(7228,10000)*log_two-height > F(3764,10000)

    old_rho,old_cap = F(348,1000),F(32821,9000)
    savings = 7*(low_width+high_width-(old_rho-rho)/2)
    assert savings == F(21,100) and old_cap-savings == F(30931,9000)
    assert savings-(F(392,1000)-F(3764,10000)) == F(1944,10000)
    print('Exact checks passed: .1246 height, .3764 decay, cap 30931/9000, net .1944')


if __name__ == '__main__':
    verify()
