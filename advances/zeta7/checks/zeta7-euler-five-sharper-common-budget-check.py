"""Common fifth-block enlargement after exact upper Hermite pricing."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

ROOT=Path(__file__).parent
FIVE=run_path(str(ROOT/'zeta7-euler-five-hermite-charge-check.py'))
V4=run_path(str(ROOT/'zeta7-euler-five-fourth-common-budget-check.py'))
PREV=V4['OLD']
FOUR,WIDE,PAIR=(FIVE[k] for k in ('FOUR','WIDE','PAIR'))
DENSE,E2,JOINT,PREVIOUS=(PREV[k] for k in ('DENSE','E2','JOINT','PREVIOUS'))


def check(wider, four, fifth):
    upper_band=(F('.188'),F('.199'))
    four_band=(F('.225'),F('.249'))
    if wider:
        lag,rho=F('.0414'),F('.3336')
        auto=(F('.3334'),F('.33355'))
        old_five,old_two=F('.0106'),F('.00175')
        five_extra,four_extra=F('.00001'),F('.0021')
        lower_width=F('.00302')
        mid_bound,top_bound=F('.08321'),F('.14328')
        left,right=F('.26708'),F('.2918')
        first=F(45719,360000)+F(1,13)-F(1,17)+F(67,55000)
        small=F('.0087')
        expected_height=first+small
        previous_den=F(34550011,9350000)
        real=F('.33769')
    else:
        lag,rho=F('.039'),F('.336')
        auto=(F('.334'),F('.3358'))
        old_five,old_two=F('.0117'),F('.00170')
        five_extra,four_extra=F('.00004'),F('.0029')
        lower_width=F('.00418')
        mid_bound,top_bound=F('.08465'),F('.14397')
        left,right=F('.267'),F('.2912')
        first=PREVIOUS['first_stage_cost']()+F('.0008')
        small=F(0)
        expected_height=F('.14820')
        previous_den=F(133669,56250)
        real=F('.34650')

    new_five=F('.011')+lower_width
    increment=new_five-old_five
    loss=increment-old_two
    omit=(F('.271'),F('.28755')+loss)
    assert DENSE['LO']<left<omit[0]<omit[1]<right<DENSE['HI']
    lower=(F('.175'),F('.175')+lower_width)
    for a,b in (lower, upper_band):
        for x in (a,b):
            u=F(3,8)-x
            split=1-5*x
            assert x<rho<2*x
            assert max(lag,split,F(1,2)-2*x)<min(x,u)
            if a==lower[0]:
                assert F('.1745')<x<F('.187')
                assert 0<u-x<lag<split<x<u
            else:
                assert u<x and lag<u

    FIFTH_GEOMETRY=FIVE['verify_geometry']
    FIFTH_GEOMETRY(lag)
    events,_=FOUR['top_with_exact_four'](lag,auto,four_band,four)
    FIVE['replace_upper'](events,lag,upper_band,fifth)
    top_cells=WIDE['check_exact_bound'](events,top_bound)
    mid_events=E2['events_with_derivative'](
        lag,DENSE['LO'],left,extra=((right,DENSE['HI']),))
    mid_cells=WIDE['check_exact_bound'](mid_events,mid_bound)
    middle=mid_bound+F('.0521')+F('.011')+(F(0) if wider else F('.00045'))
    top=top_bound+lower_width
    dense=2*F('.0622')-(omit[1]-omit[0])+F('.024')+new_five+four_extra
    extra_stage=max(top,dense)+five_extra
    height=max(middle,first,extra_stage)+small
    assert height==expected_height
    if wider:
        assert DENSE['beta_quartic_lower'](lag)>F('.15511')>height
        JOINT['REAL']['envelope_bounds'](
            F(5,8),rho,F('.6160410'),F('.6160411'),50000,35542)
        assert F('.71084')*F('.69314')-height>real
    else:
        assert PAIR['beta_lower'](lag,F('2.834'))>F('.14830')>height
        JOINT['REAL']['envelope_bounds'](
            F(5,8),rho,F('.61475319'),F('.61475320'),50000,35686)
        assert F('.71372')*F('.69314')-height>real
    gain=2*increment-old_two-loss
    assert gain==increment==(F('.00342') if wider else F('.00348'))
    print('lag',lag,'middle/top',mid_cells,top_cells,'additional stage',extra_stage,
          'actual total height',float(height),'saving',gain,'denominator cap',previous_den-gain,flush=True)


if __name__=='__main__':
    V4['check_workbench_counts']()
    assert JOINT['ARCH']['exp_upper'](F('.69314'))<2
    matched,prefix,high=FIVE['modes']()
    modes=tuple(dict.fromkeys([mode for v,d,*_ in matched for mode in (v,d)]
                              +[mode for mode,*_ in prefix+high]))
    indices,bits=FIVE['bit_patterns'](modes)
    fifth=FIVE['integer_patterns']((matched,prefix,high,indices,bits))
    four=FOUR['zerosets']()
    check(False,four,fifth)
    check(True,four,fifth)
