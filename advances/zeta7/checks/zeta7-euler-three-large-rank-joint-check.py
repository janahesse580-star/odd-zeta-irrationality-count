"""Exact common budgets for the large-rank third-block denominator repair."""

from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
PREVIOUS = run_path(str(ROOT / 'zeta7-euler-refined-first-stage-joint-check.py'))
JOINT, PAIR, WIDE = (PREVIOUS[k] for k in ('JOINT','PAIR','WIDE'))
BASE = JOINT['BASE']
LO, HI = JOINT['LEFT'], JOINT['RIGHT']
ZERO = (F(0),)*3


def medium_profile(lag, derivative_bands):
    events = (JOINT['SMALL']['medium_events'](lag) if lag>F('.04')
              else PAIR['create_events'](lag,True))
    low = (F(-1),F(3,8)-lag)
    single = (F(3),F('-.75'))
    double = tuple(2*x for x in single)
    lines = [single,low,PAIR['add'](single,low)]
    for a,b in ((LO,JOINT['OLD_LEFT']),(JOINT['OLD_RIGHT'],HI)):
        PAIR['include'](events,a,b,lines)
    PAIR['include'](events,BASE['LEFT'],BASE['RIGHT'],[single])

    for a,b in derivative_bands:
        assert LO<=a<b<=HI
        old = defaultdict(lambda:ZERO)
        PAIR['include'](old,a,b,lines)
        for point,poly in old.items():
            events[point]=PAIR['add'](events[point],tuple(-v for v in poly))
        PAIR['include'](events,a,b,lines+[double,PAIR['add'](double,low)])

    # For the two five-block pair groups the rank at every node is
    # uniformly 0, 1, or 2 within a group. Their lengths are a and 2a.
    old_five = defaultdict(lambda:ZERO)
    five_left,five_right = F('.1745'),F('.187')
    PAIR['include'](old_five,five_left,five_right,
                    [(F(6*j),F(-j)) for j in (1,2,3)])
    for point,poly in old_five.items():
        events[point]=PAIR['add'](events[point],tuple(-v for v in poly))
    PAIR['include'](events,five_left,five_right,
                    [(F(6*j),F(-j)) for j in range(1,7)])
    return events


def beta_quartic_lower(lag):
    bound = F('2.778608')
    assert PAIR['exp_upper'](bound)<(F(5,8)+lag)/lag
    x = lag/F(5,8)
    return lag*bound+F(5,8)*(x-x*x/2+x**3/3-x**4/4)


def verify(wider):
    lag,rho = F('.0414'),F('.3336')
    assert lag+rho==F(3,8)
    BASE['verify_windows'](lag,rho)
    auto = (F('.3334'),F('.33355'))
    top = F('.12655')
    high_count=WIDE['check_exact_bound'](WIDE['top_events'](lag,rho,auto),top)

    if wider:
        derivative = ((LO,F('.2675')),(F('.2918'),HI))
        mid_bound = F('.0833')
        u_width,f_width = F('.0190'),F(0)
        first = F(45719,360000)+F(1,13)-F(1,17)+F(67,55000)
        small = F('.008625')
        prior = F(14562731,3740000)
        prior_upper_lift = F('.01655')
        prior_three_lift = F('.00245')
        decay = F('.33768')
    else:
        derivative = ((LO,HI),)
        mid_bound = F('.09039')
        u_width,f_width = F('.0258'),F('.0003')
        first = PREVIOUS['first_stage_cost']()
        small = F(0)
        prior = F(93853,36000)
        prior_upper_lift = F('.0104')
        prior_three_lift = F(0)
        decay = F('.33920')

    medium_count = WIDE['check_exact_bound'](medium_profile(lag,derivative),mid_bound)
    high_third = HI-LO
    assert high_third==F('.0622')
    middle = mid_bound+F('.0521')+F('.011')
    assert F('.3498')<F('.349')+u_width<F(3,8)
    assert F('.225')<F('.230')<=F('.230')+f_width<F('.249')
    last = max(top,high_third)+u_width+f_width+F('.0008')
    height = max(middle,first,last)+small
    assert height==(F('.155025') if wider else F('.15349'))
    assert beta_quartic_lower(lag)>F('.15511')>height
    JOINT['REAL']['envelope_bounds'](
        F(5,8),rho,F('.6160410'),F('.6160411'),50000,35542)
    assert JOINT['ARCH']['exp_upper'](F('.69314'))<2
    assert F('.71084')*F('.69314')-height>decay

    depth_three = sum(b-a for a,b in derivative)
    gain = high_third-prior_three_lift+depth_three+u_width+f_width-prior_upper_lift
    cap = prior-gain
    if wider:
        assert gain==F('.1001')
    else:
        assert gain==F('.1401')
        prior_best = F(463937,180000)
        assert prior_best-cap==F('.11050')
        assert prior_best-cap-(F('.3465')-decay)==F('.10320')
    print(f'{"Wider" if wider else "Proportional"}: {medium_count} medium, {high_count} high intervals; '
          f'depth-three width {float(depth_three):.5f}, gain {float(gain):.5f}, '
          f'height {float(height):.6f}, decay {float(decay)}, cap {cap}')


if __name__=='__main__':
    verify(False)
    verify(True)
