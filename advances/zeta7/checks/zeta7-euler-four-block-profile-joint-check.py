"""Exact local-profile, analytic and denominator-budget constants."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
EIGHT = run_path(str(ROOT / 'zeta7-euler-pure-six-eight-band-joint-check.py'))
HIGH = run_path(str(ROOT / 'zeta7-euler-pure-six-high-shift-check.py'))


def verify():
    lam, rho, sigma = F(27,1000), F(348,1000), F(3,8)
    pair_width = F(1165,10000)
    gain = F(435,100000)
    height = pair_width-gain
    z0 = F(1014,10000)
    ell = lambda x: sigma-x-max(lam,1-4*x)
    high = (F(24214,100000),F(24659,100000))
    intervals = ((F(225,1000),F(24212,100000)),(F(24661,100000),F(249,1000)))
    crossing = (1-lam)/4
    assert high[1]-high[0] > gain
    assert min(map(ell, high)) > z0
    deficit = F(0)
    for l,r in intervals:
        assert not l < crossing < r
        assert max(ell(l),ell(r)) < z0
        deficit += (r-l)*(1-(ell(l)+ell(r))/(2*z0))
    assert deficit > gain and height == F(11215,100000)

    EIGHT['window_margins'](lam,rho,F(166,1000),F(11,100),eight_start=rho/3)
    log_lower, a = F(318,100), 1-sigma
    y = lam/a
    assert EIGHT['exp_upper'](log_lower) < (1-rho)/lam
    assert lam*log_lower+a*(y-y*y/2) > F(11227,100000) > height
    HIGH['envelope_bounds'](a,rho,F(608431,10**6),F(608432,10**6),4000,2910)
    log_two = F(34657,50000)
    assert EIGHT['exp_upper'](log_two) < 2 and F(291,400)*log_two-height > F(392,1000)

    saving = 7*(F(348,1000)-F(3335,10000)+rho/2-F(3335,20000)+F(32,1000)+F(112,1000)-F(1,9))
    assert saving == F(13769,36000) and F(16117,4000)-saving == F(32821,9000)
    assert F(595,10000)-(rho-F(3465,10000))/3 == F(59,1000)
    print('Exact checks passed: .11215 height, .392 decay, common cap 32821/9000')


if __name__ == '__main__':
    verify()
