"""Exact window margins, height inequality, and common denominator budget."""

from fractions import Fraction as F
from math import factorial
from pathlib import Path
from runpy import run_path


def exp_upper(x):
    n = 24
    return sum(x**i/factorial(i) for i in range(n)) + x**n/factorial(n)/(1-x/(n+1))


def window_margins(lam, rho, six_end, nine_end, eight_start=F(112,1000)):
    sigma = F(3,8)
    # Each comparison is affine in x, so the two endpoints verify the full window.
    for x in (F(145,1000), F(156,1000)):
        low, high = max(lam,F(1,2)-3*x), sigma-2*x
        assert low < high < min(x,1-6*x) and rho > 2*x
        assert F(3,4) < low+6*x and high+6*x < 1
    for x in (F(157,1000),six_end):
        low, high = max(lam,1-6*x,F(1,2)-3*x), sigma-2*x
        assert low < high < x and rho > 2*x
        assert F(1,2) < low+3*x < high+3*x < F(3,4)
        assert F(3,4) < low+5*x < high+5*x < 1
    for x in (F(126,1000), F(142,1000)):
        low, high = max(lam,1-7*x,F(1,2)-3*x,F(3,4)-6*x), sigma-2*x
        assert low < high < x and rho > 2*x
    for x in (eight_start, F(124,1000)):
        low, high = max(lam,1-8*x,F(3,4)-6*x,sigma-3*x), x
        assert low < high < sigma-2*x and rho > 2*x
        assert sigma-2*x-lam <= x
    for x in (F(106,1000), nine_end):
        low, high = max(lam,1-9*x,F(3,4)-7*x), sigma-3*x
        assert low < high < x and rho > 3*x


def verify():
    root = Path(__file__).parent
    helper = run_path(str(root / 'zeta7-euler-pure-six-high-shift-check.py'))
    lam, rho, sigma = F(51,1000), F(324,1000), F(3,8)
    height = F(1803,10000)
    assert lam+rho == sigma
    a, log_lower = 1-sigma, F(2584,1000)
    z = lam/a
    assert exp_upper(log_lower) < (1-rho)/lam
    assert lam*log_lower + a*(z-z*z/2) > F(1807,10000) > height
    helper['envelope_bounds'](a,rho,F(621273,10**6),F(621274,10**6),20000,13986)
    assert exp_upper(F(34657,50000)) < 2
    assert F(6993,10000)*F(34657,50000)-height > F(304,1000)
    window_margins(lam,rho,F(1619,10000),F(1079,10000))

    old = F(34301,12000)+28*(F(1,7)-F(1,10))-7*(F(5,48)-F(1,10))
    old_rho = F(667,2000)
    lost_six = F(166,1000)-F(1619,10000)
    new_width = F(299,10000)
    extra = (F(1,3)-rho)+(old_rho-F(1,3))+(old_rho/2-F(1,6))+(F(1,6)-rho/2)+lost_six
    new = old + 7*(extra-new_width)
    assert height == F(309,2000)-lost_six+new_width
    assert (old,new,old-new) == (F(16117,4000),F(9871,2500),F(1617,20000))
    assert old-new-(F(338,1000)-F(304,1000)) == F(937,20000)
    print('Exact checks passed: window margins, height, decay .304, common cap 3.9484, net .04685')


if __name__ == '__main__':
    verify()
