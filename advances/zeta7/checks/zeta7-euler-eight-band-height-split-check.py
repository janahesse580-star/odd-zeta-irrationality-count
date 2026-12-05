"""Exact constants for the eight-band split-height budget."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
EIGHT = run_path(str(ROOT / 'zeta7-euler-pure-six-eight-band-joint-check.py'))
PRIOR = run_path(str(ROOT / 'zeta7-euler-pure-six-high-shift-check.py'))


def verify():
    lam, rho, sigma = F(285,10000), F(3465,10000), F(3,8)
    assert lam+rho == sigma
    EIGHT['window_margins'](lam,rho,F(166,1000),F(110,1000),eight_start=rho/3)
    pair_width = sum(F(x,10000) for x in (600,240,125,110,90))
    triple_width = sum(F(x,10000) for x in (110,320,110,90)) - (rho/3-F(112,1000))
    assert (pair_width,triple_width) == (F(1165,10000),F(595,10000))
    assert max(pair_width,triple_width,F(4,100)) == pair_width

    a, entropy_log = 1-sigma, F(313,100)
    z = lam/a
    assert EIGHT['exp_upper'](entropy_log) < (1-rho)/lam
    assert lam*entropy_log+a*(z-z*z/2) > F(11705,100000) > pair_width
    PRIOR['envelope_bounds'](a,rho,F(609210,10**6),F(609211,10**6),20000,14518)
    log_two = F(34657,50000)
    assert EIGHT['exp_upper'](log_two) < 2
    assert F(7259,10000)*log_two-pair_width > F(3866,10000)

    old = F(16117,4000)
    saving = 7*(F(348,1000)-F(3335,10000)+rho/2-F(3335,20000)+F(32,1000))
    saving += 7*(F(112,1000)-F(1,9))
    assert F(1,9) < rho/3 < F(124,1000) < F(1,8)
    assert saving == F(679,1800) and old-saving == F(131473,36000)
    print('Exact checks passed: height .1165, decay .3866, common cap 131473/36000')


if __name__=='__main__':
    verify()
