"""Exact height, archimedean and denominator budgets for full 5/6 square repair."""

from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
JOINT = run_path(str(ROOT / 'zeta7-euler-five-six-square-joint-check.py'))
PAIR, ARCH, REAL = (JOINT[k] for k in ('PAIR','ARCH','REAL'))
ZERO = (F(0),)*3


def verify_middle(lag,bound,events=None):
    area = PAIR['area_event']
    add = PAIR['add']
    value = PAIR['value']
    if events is None:
        events = PAIR['create_events'](lag,True)
    lo,hi = F('.1745'),F('.187')
    original = defaultdict(lambda:ZERO)
    PAIR['include'](original,lo,hi,[(F(6*j),F(-j)) for j in (1,2,3)])
    for cut,(c0,c1,c2) in original.items():
        events[cut] = add(events[cut],(-c0,-c1,-c2))
    # For a=6x−1 the new maximal charged support is
    # a·1(a≤z)+(z−a)·1(2a≤z)−(z−5a)·1(5a≤z)+a·1(6a≤z).
    for k,m in ((1,1),(2,-1),(5,5),(6,1)):
        area(events,lo,hi,(F(6*k),F(-k)),(F(6*m),F(-m)))
    widths = defaultdict(lambda:ZERO)
    for k,sign in ((2,1),(5,-1)):
        area(widths,lo,hi,(F(6*k),F(-k)),(F(0),F(sign)))
    for cut,(c0,c1,c2) in widths.items():
        assert c2==0
        events[cut] = add(events[cut],(F(0),c0,c1))

    poly = ZERO
    points = sorted(events)
    for left,right in zip(points,points[1:]):
        poly = add(poly,events[left])
        a,b,c = add(poly,(F(0),-bound,F(0)))
        probes = [left,right]
        if c<0 and left<-b/(2*c)<right:
            probes.append(-b/(2*c))
        assert max(value((a,b,c),z) for z in probes)<=0,(left,right)
    poly = add(poly,events[points[-1]])
    assert poly[1:]==(0,0) and poly[0]<bound*points[-1]
    return len(points)-1


def verify():
    lag,rho = F('.038'),F('.337')
    assert lag+rho==F(3,8)
    ARCH['window_margins'](lag,rho,F('.166'),F('.1110'),eight_start=rho/3)
    for nu,band in ((8,(F('.1114'),F('.1122'))),(9,(F('.1005'),F('.1041')))):
        for x in band:
            assert lag<F(3,8)-3*x<1-nu*x and 3*x<rho<4*x
            assert max(F(3,8)-3*x,1-nu*x,F(3,4)-(nu-2)*x)<x
    for x in (F('.145'),F('.156')):
        assert F(3,8)-2*x<1-6*x and 2*x<rho<3*x
    for x in (F('.1745'),F('.187'),F('.188'),F('.199')):
        assert F('.75')-4*x<1-5*x and x<rho<2*x
    for x in (F('.157'),F('.166')):
        assert F(3,8)+2*x<F(3,4) and F(3,4)-5*x<lag

    first_crt = F('.011')+F('.011')+F('.009')+F('.016')+F('.124')-F(1,9)
    first_crt += F('.004')+F('.024')+F('.0036')+F('.0008')+F('.032')+F('.020')
    assert first_crt<F('.1443')
    medium_intervals = verify_middle(lag,F('.07595'))
    assert F('.0521')+F('.011')+F('.07595')==F('.13905')

    auto = F('.3368')-F('.334')
    assert F(1,3)<F('.334')<F('.3368')<rho and auto==F('.0028')
    top,first,extra = F('.0822'),lag+F('.024'),F('.0008')
    top_intervals = JOINT['verify_top'](lag,top,auto=auto,full_five=True)
    height = top+first+extra
    assert height==F('.1450')>F('.1443')>F('.13905')
    assert PAIR['beta_lower'](lag,F('2.858'))>F('.14544')>height

    REAL['envelope_bounds'](F(5,8),rho,F('.61421892'),F('.61421896'),50000,35744)
    assert ARCH['exp_upper'](F('.69314'))<2
    assert F('.71488')*F('.69314')-height>F('.3505')
    savings = 7*F('.0435')-F('.0012')
    savings -= 3*(F('.0085')-auto)+7*(F('.0027')-F('.0008'))
    savings -= 7*(F('.3427')-rho)/2
    savings += first-F('.0563')+extra-F('.0088')
    assert savings==F('.25065')
    assert F(551129,180000)-savings==F(126503,45000)
    assert savings-(F('.3714')-F('.3505'))==F('.22975')
    mangoldt = (3*rho-1)/2-4*F(11,8)/(840*22)
    assert mangoldt-F(24,110000)>F('.0049')
    print(f'{medium_intervals} medium intervals, {top_intervals} high intervals; .1450 height, .3505 decay, cap 126503/45000')


if __name__=='__main__':
    verify()
