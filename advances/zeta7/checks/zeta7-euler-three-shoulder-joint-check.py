"""Exact common budgets after adding the one-digit three-block shoulder."""

from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
SMALL = run_path(str(ROOT / 'zeta7-euler-small-and-proportional-joint-check.py'))
FULL, JOINT, PAIR, REAL, ARCH = (SMALL[name] for name in ('FULL','JOINT','PAIR','REAL','ARCH'))
ZERO = (F(0),)*3
LEFT, RIGHT = F('.3126'),F('.3328')


def shoulder(lag,rho):
    # The phase densities use Y singles above the physical truncation b=1−3x.
    cut = (1-lag)/3
    assert F('.3125')<LEFT<cut<RIGHT<rho
    for x in (LEFT,RIGHT):
        u,b = F(3,8)-x,1-3*x
        assert 0<b<u<x and lag<u
        assert max(u,b)<F(3,4)-2*x<x
        assert u+2*x<F(3,4) and b+2*x>F(1,2)
    normal = defaultdict(lambda:ZERO)
    total = F(0)
    for a,b,m,c in ((LEFT,cut,F(2),F('-.625')),(cut,RIGHT,F(-1),F(3,8)-lag)):
        assert min(m*a+c,m*b+c)>0
        PAIR['include'](normal,a,b,[(m/2,c/2),(m,c)])
        total += m*(b*b-a*a)/2+c*(b-a)

    local = run_path(str(ROOT / 'zeta7-euler-pure-six-seven-nine-next-check.py'))
    vectors = [((1,0),(0,0))]
    for phase in (3,5):
        v = local['integer_shape'](((0,1),phase,1,0))
        vectors.append((v[1],v[2]))
    minor = [[v[0][0],*v[1]] for v in vectors]
    assert abs(local['determinant'](minor))==1
    return normal,total/F('.20')


def verify_windows(lag,rho,low_eight_end=None):
    ARCH['window_margins'](lag,rho,F('.166'),F('.1110'),eight_start=rho/3)
    bands = ((9,(F('.1005'),F('.1041'))),)
    if low_eight_end:
        bands += ((8,(F('.1114'),low_eight_end)),)
    for nu,band in bands:
        for x in band:
            u = F(3,8)-3*x
            assert lag<u<1-nu*x and 3*x<rho<4*x
            assert max(u,1-nu*x,F(3,4)-(nu-2)*x)<x
    for x in (F('.145'),F('.156')):
        assert F(3,8)-2*x<1-6*x and 2*x<rho<3*x


def verify_proportional():
    lag,rho = F('.039'),F('.336')
    verify_windows(lag,rho,F('.1119'))
    for x in (F('.1668'),F('.1678')):
        assert F(1,6)<x and 2*x<rho<3*x and lag<F(3,8)-2*x<1-5*x<x
        assert F(3,8)+2*x<F(3,4) and lag+5*x>F(3,4)
    high_events,tail = shoulder(lag,rho)
    auto = F('.3358')-F('.334')
    assert auto==F('.0018') and F('.3358')<rho
    high = JOINT['verify_top'](lag,F('.0835'),auto=auto,full_five=True,
                              extra_events=high_events,extra_large=tail)
    medium_events = PAIR['create_events'](lag,True)
    PAIR['include'](medium_events,LEFT,RIGHT,[(F(3),F('-.75'))])
    middle = FULL['verify_middle'](lag,F('.0835'),medium_events)
    height = F('.0835')+F('.0521')+F('.011')+F('.001')
    assert height==F('.1476')>F('.0835')+lag+F('.024')+F('.0008')>F('.1443')
    assert PAIR['beta_lower'](lag,F('2.834'))>F('.14830')>height
    REAL['envelope_bounds'](F(5,8),rho,F('.61475319'),F('.61475320'),50000,35686)
    assert ARCH['exp_upper'](F('.69314'))<2
    assert F('.71372')*F('.69314')-height>F('.3471')

    gain = 7*(RIGHT-LEFT)-7*(F('.0015')-F('.001'))-7*(F('.337')-rho)/2
    gain -= 7*(F('.0008')-F('.0005'))+3*(F('.0028')-auto)
    gain += lag-F('.038')
    assert gain==F('.1303')
    cap = F(252061,90000)-gain
    assert cap==F(120167,45000)
    assert gain-(F('.3505')-F('.3471'))==F('.1269')
    print(f'Proportional: {middle} medium, {high} high intervals; height .1476, decay .3471, cap 120167/45000')


def verify_with_small():
    lag,rho,alpha = F('.0414'),F('.3336'),F('.002')
    verify_windows(lag,rho)
    assert 2*rho+alpha<1 and alpha<lag
    high_events,tail = shoulder(lag,rho)
    high = JOINT['verify_top'](lag,F('.081'),auto=F('.00015'),full_five=True,
                              extra_events=high_events,extra_large=tail)
    medium_events = SMALL['medium_events'](lag)
    PAIR['include'](medium_events,LEFT,RIGHT,[(F(3),F('-.75'))])
    middle = FULL['verify_middle'](lag,F('.0824'),medium_events)
    assert F('.0824')+F('.0521')+F('.011')==F('.1455')
    local = F('.081')+lag+F('.024')+F('.0008')
    theta,crt = F('.0104'),F('.0078')
    assert F(3,4)*theta==crt and local==F('.1472')>F('.1455')>F('.1435')
    height = local+crt
    assert height==F('.1550')
    assert PAIR['exp_upper'](F(5))<(1-rho)/alpha<400
    assert alpha*5>crt and alpha*7<height
    assert PAIR['beta_lower'](lag,F('2.7785'))>F('.15505')>height
    REAL['envelope_bounds'](F(5,8),rho,F('.6160410'),F('.6160411'),50000,35542)
    assert F('.71084')*F('.69314')-height>F('.3377')

    cap = F(509981,180000)-7*(RIGHT-LEFT)
    assert cap==F(484529,180000)
    gain = F(120167,45000)+7*crt-cap
    assert gain==F('.03315') and gain-(F('.3471')-F('.3377'))==F('.02375')
    print(f'With small primes: {middle} medium, {high} high intervals; height .1550, decay .3377, cap 484529/180000')


if __name__=='__main__':
    verify_proportional()
    verify_with_small()
