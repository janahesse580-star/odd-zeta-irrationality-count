"""Exact interval, rank-cost and real-axis checks for the expanded square bands."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
BASE = run_path(str(ROOT / 'zeta7-euler-pure-six-eight-band-joint-check.py'))
REAL = run_path(str(ROOT / 'zeta7-euler-pure-six-high-shift-check.py'))


def verify():
    rmax = F(3,8)
    lag, shift = F('.0414'),F('.3336')
    assert lag+shift==rmax and shift>F(1,3)
    BASE['window_margins'](lag,shift,F('.166'),F('.110'),eight_start=shift/3)
    seven = (F('.126'),F('.142'))
    eight = (F('.1147'),F('.124'))
    nine = ((F('.1043'),F('.1083')),(F('.110'),F('.1110')))
    nine_low = (F('.1005'),F('.1041'))

    for x in seven:
        u = rmax-2*x
        assert max(lag,1-7*x,F(1,2)-3*x,F(3,4)-5*x)<u<x
        assert max(u,1-7*x,F(3,4)-5*x)<x
        assert 2*x<shift<3*x
    for x in eight:
        assert max(lag,1-8*x,F(3,4)-6*x,rmax-3*x,F(1,2)-4*x)<x<rmax-2*x
        assert rmax-2*x-lag<x and 2*x<shift<3*x
    for x in (nine[0][0],nine[1][1]):
        u = rmax-3*x
        assert max(lag,1-9*x,F(3,4)-7*x)<u<x
        assert 3*x<shift<4*x
    for x in nine_low:
        u = rmax-3*x
        assert lag<u<1-9*x and max(u,1-9*x,F(3,4)-7*x)<x
        assert 3*x<shift<4*x
    for x in (F('.2001'),F('.2082')):
        assert lag<F('.15')<F('.16')<rmax-x<1-4*x<x
        assert F('.15')+3*x>2*rmax and 1-3*x>rmax
    assert F('.16675')<shift/2<F('.1745')

    new_windows = (seven,eight,*nine)
    additional_width = sum(b-a for a,b in new_windows)
    outside_original_nine = F('.106')-nine[0][0]+nine[1][1]-F('.110')
    assert additional_width==F('.0303') and outside_original_nine==F('.0027')
    crt_width = F('.011')+F('.011')+F('.009')+F('.016')+(F('.124')-F(1,9))
    crt_width += F('.004')+F('.024')+F('.0036')+additional_width
    assert crt_width<F('.122')
    medium = F('.1246')+additional_width
    assert medium==F('.1549')

    fleft,fright = F('.225'),F('.249')
    corner = (1-lag)/4
    ell = lambda x: (rmax-x-max(lag,1-4*x))/2
    assert fleft<corner<fright
    assert (ell(fleft),ell(fright),ell(corner))==(F('.025'),F('.0423'),F('.046975'))
    phase_start = 3*shift-1
    assert phase_start==F('.0008')<ell(fleft)<ell(corner)<3*rmax-1
    max_cost = lag+(fright-fleft)-(ell(corner)-phase_start)**2/(6*ell(corner))
    assert max_cost<F('.0579')
    extra_upper = F('.3735')-F('.342')
    first_common = lag+fright-fleft
    assert shift<F('.342')<F('.3735')<rmax
    assert F('.0579')+first_common+extra_upper==F('.1548')<medium

    a = 1-rmax
    z = lag/a
    assert BASE['exp_upper'](F('2.778'))<(a+lag)/lag
    assert F('2.778')*lag+a*(z-z*z/2)>F('.15503')>medium
    REAL['envelope_bounds'](a,shift,F('.6160410'),F('.6160411'),50000,35542)
    assert BASE['exp_upper'](F('.69314'))<2
    assert F('.71084')*F('.69314')-medium>F('.3378')

    savings = 7*(additional_width+outside_original_nine-F('.0008'))
    savings += first_common-F('.0552')+extra_upper-F('.0057')
    savings -= 3*F('.0096')+7*F('.003')+7*(F('.3438')-shift)/2
    assert savings==F('.1759')
    assert F(296575,90000)-savings==F(35093,11250)
    assert savings-(F('.3756')-F('.3378'))==F('.1381')

    assert 1-rmax>=F(5,8)
    assert F('.0004')-4*F(11,8)/(840*31)-F(33,10**7)>F('.00018')
    print('Exact checks passed: height .1549, real decay .3378, cap 35093/11250, net gain .1381')


if __name__=='__main__':
    verify()
