"""Exact budgets for the automatic-five band and the protected small-prime CRT."""

from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
FULL = run_path(str(ROOT / 'zeta7-euler-five-six-full-square-check.py'))
PAIR, JOINT, ARCH, REAL = (FULL[name] for name in ('PAIR','JOINT','ARCH','REAL'))
ZERO = (F(0),)*3


def medium_events(lag):
    """Rebuild the pair shoulder that changes when L/d passes .04."""
    events = defaultdict(lambda:ZERO)
    include = PAIR['include']
    include(events,F('.2515'),F('.3115'),
            [(F(3),F('-.75')),(F(-1),F('.375')-lag),(F(2),F('-.375')-lag)])
    include(events,F('.1745'),F('.187'),[(F(6*k),F(-k)) for k in range(1,4)])

    lo,hi = F('.126'),F('.142')
    switch0,switch5 = (1-lag)/7,(F('.75')-lag)/5
    assert lo<switch0<switch5<hi
    pairs = ([(n,0) for n in range(7)]+[(n,1) for n in range(8)]
             +[(n,2) for n in range(2,8)])
    for x,y,m,b,n,c in (
        (lo,switch0,F(5),F('-.625'),F(3),F('-.375')),
        (switch0,switch5,F(-2),F('.375')-lag,F(3),F('-.375')),
        (switch5,hi,F(-2),F('.375')-lag,F(-2),F('.375')-lag),
    ):
        include(events,x,y,[(i*m+j*n,i*b+j*c) for i,j in pairs])
    for nu,lo,hi,m,b in (
        (8,F('.1147'),F('.124'),F(1),F(0)),
        (9,F('.1043'),F('.1110'),F(-3),F('.375')),
    ):
        switch = (1-lag)/nu
        assert lo<switch<hi
        for x,y,n,c in ((lo,switch,m+nu,b-1),(switch,hi,m,b-lag)):
            include(events,x,y,[(j*n,j*c) for j in range(7,16)])
    return events


def verify_automatic_five():
    left,right = F('.1668'),F('.1683')
    lag,rho = F('.038'),F('.337')
    for x in (left,right):
        assert F(1,6)<x and 2*x<rho<3*x and lag<F(3,8)-2*x<1-5*x<x
        assert F(3,8)-2*x+4*x<F(3,4) and lag+5*x>F(3,4)
    width = right-left
    assert F('.13905')+width==F('.14055')<F('.1450')
    assert F(126503,45000)-7*width==F(252061,90000)


def verify_small_and_proportional():
    lag,rho,alpha = F('.0414'),F('.3336'),F('.002')
    sigma = F(3,8)
    assert lag+rho==sigma and 2*rho+alpha<1 and 0<alpha<lag
    ARCH['window_margins'](lag,rho,F('.166'),F('.1110'),eight_start=rho/3)
    for x in (F('.1005'),F('.1041')):
        assert lag<sigma-3*x<1-9*x and 3*x<rho<4*x
        assert max(sigma-3*x,1-9*x,F(3,4)-7*x)<x
    assert F('.166666')<rho/2<F('.1745')
    first_crt = F('.011')+F('.011')+F('.009')+F('.016')+F('.124')-F(1,9)
    first_crt += F('.004')+F('.024')+F('.0036')+F('.032')+F('.020')
    assert first_crt<F('.1435')
    bound = F('.078')
    middle = FULL['verify_middle'](lag,bound,medium_events(lag))
    assert F('.0521')+F('.011')+bound==F('.1411')

    auto = F('.33355')-F('.3334')
    assert F(1,3)<F('.3334')<F('.33355')<rho and auto==F('.00015')
    top,extra = F('.079'),F('.3498')-F('.349')
    high = JOINT['verify_top'](lag,top,auto=auto,full_five=True)
    local_height = top+lag+F('.024')+extra
    assert local_height==F('.1452')>F('.1435')>F('.1411')

    theta = F('.013')
    crt = F(3,4)*theta
    height = local_height+crt
    assert crt==F('.00975') and height==F('.15495')
    assert PAIR['exp_upper'](F(5))<(1-rho)/alpha
    assert alpha*5>crt
    assert (1-rho)/alpha<400 and alpha*7<height
    assert PAIR['beta_lower'](lag,F('2.7785'))>F('.15505')>height
    REAL['envelope_bounds'](F(5,8),rho,F('.6160410'),F('.6160411'),50000,35542)
    assert ARCH['exp_upper'](F('.69314'))<2
    assert F('.71084')*F('.69314')-height>F('.3377')

    prior = F(126503,45000)
    change = 3*(F('.0028')-auto)+7*F('.0008')+7*(F('.337')-rho)/2-(lag-F('.038'))
    assert change==F('.02205')
    two_bands = prior+change
    assert two_bands==F(509981,180000)
    previous_separate = F(252061,90000)+7*crt
    assert previous_separate-two_bands==F('.0357')
    assert previous_separate-two_bands-(F('.3505')-F('.3377'))==F('.0229')
    print(f'{middle} medium and {high} high intervals; joint small-prime height .15495, decay .3377, cap 509981/180000')


if __name__=='__main__':
    verify_automatic_five()
    verify_small_and_proportional()
