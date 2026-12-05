"""Certify the common four/five-block denominator budgets with exact fractions."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).parent
PREV = run_path(str(ROOT / 'zeta7-euler-three-seven-four-third-joint-check.py'))
FOUR = run_path(str(ROOT / 'zeta7-euler-four-hermite-charge-check.py'))
DENSE,E2,JOINT,PAIR,WIDE,PREVIOUS = (
    PREV[k] for k in ('DENSE','E2','JOINT','PAIR','WIDE','PREVIOUS')
)


def width(band):
    lo,hi=band
    return hi-lo


def interval(lo,hi):
    return F(lo),F(hi)


def verify(wider, four_shapes):
    full_four = interval('.225','.249')
    omit = interval('.271','.28755')
    delta_three = DENSE['HI']-DENSE['LO']
    assert delta_three==F('.0622')
    second = F('.0008')
    if wider:
        lag,rho = F('.0414'),F('.3336')
        auto = interval('.3334','.33355')
        fifth = [interval('.188','.1986')]
        old_four,extra_four = F('.018'),F('.0021')
        first_win = F('.00095')
        left,right = F('.26708'),F('.2918')
        top_cap,mid_cap = F('.13392'),F('.08321')
        previous_den = F(17352891,4675000)
        first = F(45719,360000)+F(1,13)-F(1,17)+F(67,55000)
        small = F('.0087')
        real = F('.33769')
    else:
        lag,rho = F('.039'),F('.336')
        auto = interval('.334','.3358')
        fifth = [interval('.175','.1757'), interval('.188','.199')]
        old_four,extra_four = F('.0191'),F('.0029')
        first_win = F('.0009')
        left,right = F('.267'),F('.2912')
        top_cap,mid_cap = F('.13474'),F('.08465')
        previous_den = F(86149,36000)
        first = PREVIOUS['first_stage_cost']()+F('.0008')
        small = F(0)
        real = F('.3465')

    assert DENSE['LO']<left<omit[0]<omit[1]<right<DENSE['HI']
    assert full_four[0]<F('.236')<F('.236')+extra_four<full_four[1]
    assert lag<1-4*(F('.236')+extra_four)
    for x in full_four:
        assert lag<F('.11')<F('.12')<F(3,8)-x
        assert 1-4*x<F('.11') and x<rho<2*x
        assert F('.11')+3*x>F(1,2)
        assert F('.12')+2*x<F(3,4)
    for a,b in fifth:
        for x in (a,b):
            u = F(3,8)-x
            split = 1-5*x
            assert x<rho<2*x
            assert max(lag,split,F(1,2)-2*x)<min(x,u)
            if a<F('.188'):
                assert 0<u-x<lag<split<x<u
            else:
                assert u<x and lag<u

    mid_events=E2['events_with_derivative'](
        lag,DENSE['LO'],left,extra=((right,DENSE['HI']),))
    mid_intervals=WIDE['check_exact_bound'](mid_events,mid_cap)
    top_events,_=FOUR['top_with_exact_four'](lag,auto,full_four,four_shapes)
    top_intervals=WIDE['check_exact_bound'](top_events,top_cap)
    delta_five = sum(map(width,fifth))
    middle = mid_cap+F('.0521')+F('.011')+(F(0) if wider else F('.00045'))
    top = top_cap+delta_five+first_win+second
    dense = 2*delta_three-width(omit)+width(full_four)+delta_five+extra_four+first_win+second
    assert delta_three+width(full_four)+delta_five<top_cap
    height = max(first,middle,top,dense)+small
    assert F('.3498')<F('.349')+first_win<F('.375')

    if wider:
        assert height==first+small<F('.155015')
        assert DENSE['beta_quartic_lower'](lag)>F('.15511')>height
        JOINT['REAL']['envelope_bounds'](
            F(5,8),rho,F('.6160410'),F('.6160411'),50000,35542)
        assert F('.71084')*F('.69314')-height>real
    else:
        assert height==F('.1482')
        assert PAIR['beta_lower'](lag,F('2.834'))>F('.14830')>height
        JOINT['REAL']['envelope_bounds'](
            F(5,8),rho,F('.61475319'),F('.61475320'),50000,35686)
        assert F('.71372')*F('.69314')-height>real
    gain = 2*(width(full_four)-old_four+delta_five)-width(omit)
    new_den = previous_den-gain
    assert gain==F('.01665')
    assert new_den==(F(69100209,18700000) if wider else F(106937,45000))
    print(f'lag {lag}: {mid_intervals} middle and {top_intervals} high intervals')
    print(f'  top {float(top):.5f}, dense {float(dense):.5f}, total {float(height):.10f}')
    print(f'  denominator {new_den}, real >{float(real):.5f}, saving {gain}')


if __name__=='__main__':
    assert JOINT['ARCH']['exp_upper'](F('.69314'))<2
    shapes=FOUR['zerosets']()
    assert tuple(map(len,shapes))==(18,785)
    verify(False,shapes)
    verify(True,shapes)
