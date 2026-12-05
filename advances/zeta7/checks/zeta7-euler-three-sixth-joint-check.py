"""Exact budgets for the sixth-coefficient correction in the three-block band."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
DEPTH3 = run_path(str(ROOT / 'zeta7-euler-three-large-rank-joint-check.py'))
JOINT, PAIR, WIDE = (DEPTH3[key] for key in ('JOINT','PAIR','WIDE'))
PREVIOUS = DEPTH3['PREVIOUS']
WIDTH = DEPTH3['HI']-DEPTH3['LO']


def verify(wider):
    width_j = F('.0008')
    if wider:
        lag,rho = F('.0414'),F('.3336')
        auto = (F('.3334'),F('.33355'))
        top,mid = F('.12655'),F('.08147')
        width_u = F('.01895')
        first = F(45719,360000)+F(1,13)-F(1,17)+F(67,55000)
        middle = mid+F('.0521')+F('.011')
        joint_cap = F(14188357,3740000)+F('.00005')-(WIDTH-F('.0379'))
        theta = F('.0116')
        small = 3*theta/4
        decay = F('.33769')
    else:
        lag,rho = F('.039'),F('.336')
        auto = (F('.334'),F('.3358'))
        top,mid = F('.12739'),F('.08284')
        width_u = F('.01818')
        first = PREVIOUS['first_stage_cost']()+F('.0008')
        middle = mid+F('.0521')+F('.011')+F('.00045')
        joint_cap = F(463937,180000)+F('.01755')-width_u-2*WIDTH+F('.00245')
        small = F(0)
        decay = F('.34830')

    assert F('.3498')<F('.349')+width_u<F('.375')
    high_count = WIDE['check_exact_bound'](WIDE['top_events'](lag,rho,auto),top)
    middle_count = WIDE['check_exact_bound'](DEPTH3['medium_profile'](lag,()),mid)
    base_rank = max(top,WIDTH)
    nonlinear = base_rank+width_u+width_j
    sixth = 2*WIDTH+width_u+width_j
    height = max(first,middle,nonlinear,sixth)+small
    if wider:
        assert height==first+small<F('.155015')
        assert DEPTH3['beta_quartic_lower'](lag)>F('.15511')>height
        JOINT['REAL']['envelope_bounds'](
            F(5,8),rho,F('.6160410'),F('.6160411'),50000,35542)
        assert F('.71084')*F('.69314')-height>decay
        assert F(14188357,3740000)-joint_cap==F('.02425')
        assert small<F('.002')*5
    else:
        assert height==F('.14639')
        assert PAIR['beta_lower'](lag,F('2.834'))>F('.14830')>height
        JOINT['REAL']['envelope_bounds'](
            F(5,8),rho,F('.61475319'),F('.61475320'),50000,35686)
        assert F('.71372')*F('.69314')-height>decay
        assert F(463937,180000)-joint_cap==F('.12258')
    print(f'{"Wider" if wider else "Proportional"}: {middle_count} medium, {high_count} high intervals; '
          f'height {float(height):.7f}, decay {float(decay):.5f}, cap {joint_cap}')


if __name__=='__main__':
    assert JOINT['ARCH']['exp_upper'](F('.69314'))<2
    # The workbench's mod-12 bound gives this positive finite margin
    # for each of the two upper two-block phases when q/d >= .3336.
    bm = 2*F(11,8)/(840*22)
    power_weight = F(24,110000)
    assert (3*F('.3336')-1)/2-bm-power_weight>F('.000033')
    verify(False)
    verify(True)
