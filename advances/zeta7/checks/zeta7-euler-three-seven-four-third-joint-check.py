"""Exact joint height and denominator bounds, with both new block repairs."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
FORMER = run_path(str(ROOT / 'zeta7-euler-three-sixth-joint-check.py'))
E2 = run_path(str(ROOT / 'zeta7-euler-g3-derivative-medium-check.py'))
FOUR = run_path(str(ROOT / 'zeta7-euler-four-third-digit-check.py'))
DENSE, JOINT, PAIR, WIDE, PREVIOUS = (
    FORMER[k] for k in ('DEPTH3','JOINT','PAIR','WIDE','PREVIOUS')
)


def check(wider):
    delta_three = DENSE['HI']-DENSE['LO']
    assert delta_three==F('.0622')
    second = F('.0008')
    if wider:
        lag,rho = F('.0414'),F('.3336')
        auto = (F('.3334'),F('.33355'))
        prev_top,mid_bound = F('.12655'),F('.08321')
        delta_four,first_win = F('.0180'), F('.00095')
        extra_four = F('.0021')
        old_first_win = F('.01895')
        left,right = F('.26708'),F('.2918')
        old_cap,old_real = F(7048831,1870000),F('.33769')
        first = F(45719,360000)+F(1,13)-F(1,17)+F(67,55000)
        small = F('.0087')
        real = F('.33769')
        assert small==3*F('.0116')/4
    else:
        lag,rho = F('.039'),F('.336')
        auto = (F('.334'),F('.3358'))
        prev_top,mid_bound = F('.12739'),F('.08465')
        delta_four,first_win = F('.0191'),F('.00090')
        extra_four = F('.0029')
        old_first_win = F('.01818')
        left,right = F('.267'),F('.2912')
        old_cap,old_real = F(2209363,900000),F('.34830')
        first = PREVIOUS['first_stage_cost']()+F('.0008')
        small = F(0)
        real = F('.3465')

    four_window = (F('.228'),F('.228')+delta_four)
    assert four_window[0]<F('.236')<F('.236')+extra_four<four_window[1]
    assert lag<F(1)-4*(F('.236')+extra_four)
    for x in four_window:
        assert F('.225')<x<F('.249')
        assert lag<F('.11')<F('.12')<F(3,8)-x
        assert 1-4*x<F('.11') and x<rho<2*x
        assert F('.11')+3*x>F(1,2)
        assert F('.12')+2*x<F(3,4)

    assert DENSE['LO']<left<right<DENSE['HI']
    derivative_width = left-DENSE['LO']+DENSE['HI']-right
    assert F('.3498')<F('.349')+first_win<F('.375')
    mid_events = E2['events_with_derivative'](
        lag,DENSE['LO'],left,extra=((right,DENSE['HI']),))
    mid_count = WIDE['check_exact_bound'](mid_events,mid_bound)
    top_count = WIDE['check_exact_bound'](WIDE['top_events'](lag,rho,auto),prev_top)
    middle = mid_bound+F('.0521')+F('.011')+(F(0) if wider else F('.00045'))
    top = prev_top+delta_four+first_win+second
    final = 2*delta_three+delta_four+extra_four+first_win+second
    height = max(first,middle,top,final)+small
    assert delta_three+delta_four<prev_top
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

    gain = 2*delta_four+extra_four+derivative_width+first_win-old_first_win
    net = gain+real-old_real
    cap = old_cap-gain
    label = 'Wider' if wider else 'Proportional'
    assert gain==(F('.05758') if wider else F('.06182'))
    assert net==(F('.05758') if wider else F('.06002'))
    print(f'{label}: {mid_count} middle, {top_count} high cells; '
          f'height {float(height):.8f}, decay {float(real):.5f}, cap {cap}; '
          f'saved {float(gain):.5f}, net {float(net):.5f}')


if __name__=='__main__':
    assert F('.005')-4*F('.867')/(840*22)-F(24,110000)>F('.0045')
    FOUR['check_shape_rank']()
    E2['fifth_lower_character_check']()
    assert JOINT['ARCH']['exp_upper'](F('.69314'))<2
    check(False)
    check(True)
