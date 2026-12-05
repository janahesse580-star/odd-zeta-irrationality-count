"""Validate first-stage moduli and joint heights for finer Euler prime bands."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
JOINT = run_path(str(ROOT / 'zeta7-euler-three-square-joint-check.py'))
WIDE = run_path(str(ROOT / 'zeta7-euler-wide-block-profile-check.py'))
LOCAL = JOINT['LOCAL']
PAIR = JOINT['PAIR']


def verify_low_character_projections():
    def coefficients(mode):
        poly = (LOCAL['integer_shape'](mode)+[(0,0)]*5)[1:5]
        return tuple(v for pair in poly for v in pair)

    def abel_projection(mode):
        poly = LOCAL['integer_shape'](mode)
        return poly[1]+LOCAL['exact_abel'](poly[1:])

    basis = JOINT['JOINT']['row_basis']
    old = LOCAL['H7']
    plus_left,plus_right = LOCAL['certify_pair_difference'](old,3,5)
    size = len(basis([coefficients(plus_left),coefficients(plus_right)],8))
    assert size==2
    assert len(basis([coefficients(plus_left),coefficients(plus_right),
                      coefficients(old)],8))==size
    for nu in (8,9):
        order = 2 if nu==8 else 3
        top = [(kept,phase,order,0) for kept,phase in sorted(LOCAL['TOP'][nu])]
        pairs = set()
        for mode in top:
            a,b = LOCAL['PAIR_RETENTIONS'][nu][mode[0]]
            pairs.update(LOCAL['certify_pair_difference'](mode,a,b))
        paired = [abel_projection(m) for m in pairs]
        assert len(basis(paired,4))==4
        assert LOCAL['EXTRA'][f'{nu}u'] in pairs

    six = run_path(str(ROOT / 'zeta7-euler-five-six-full-second-digit-check.py'))
    upper = six['UPPER6']
    vectors = [six['vector'](m,6) for m in upper]
    high_first = six['vector'](((0,1,3),3,1,0),6)
    # The three-deletion first digit is already in the span of
    # singleton values and double-deletion derivatives.
    assert tuple(3*x for x in high_first)==tuple(
        a+b+c-d for a,b,c,d in zip(vectors[3],vectors[4],vectors[6],vectors[7],strict=True)
    )
    assert len(basis(vectors[:6],10))==6
    assert len(basis(vectors[:8],10))==8
    assert len(basis(vectors,10))==9
    for phase,kept in ((2,(0,1,2,4)),(3,(0,1,2,3))):
        first = six['vector']((kept,phase,2,0),6)
        assert len(basis(vectors[:6]+[first],10))==6


def first_stage_cost():
    # The upper 6/7/8/9 low characters factor through one digit;
    # the full systems still have modulus q squared.
    bands = (
        ('4',F('.225'),F('.249'),1),
        ('5 upper',F('.188'),F('.199'),1),
        ('6 lower',F('.145'),F('.156'),2),
        ('6 upper',F('.157'),F('.166'),1),
        ('7',F('.126'),F('.142'),1),
        ('8',F(1,9),F('.124'),1),
        ('9 upper',F('.1043'),F('.1110'),1),
        ('9 lower',F('.1005'),F('.1041'),1),
    )
    board = sum((stop-start)*power for _,start,stop,power in bands)
    assert board==F(9467,90000)<F('.10519')
    return board


def verify_proportional():
    lag,rho = F('.039'),F('.336')
    mid = F('.08465')
    middle_count,_ = JOINT['joint_profile'](
        lag,rho,F('.0018'),False,F('.1375'),mid)
    top = F('.12739')
    auto = (F('.334'),F('.3358'))
    high_count = WIDE['check_exact_bound'](WIDE['top_events'](lag,rho,auto),top)
    old_first_lift = F('.00985')
    upper_two_lift,three_lift = F('.01755'),F('.00245')
    second_lift = F('.0008')
    assert F('.3498')<F('.349')+upper_two_lift<F(3,8)
    assert JOINT['LEFT']<F('.28')<F('.28')+three_lift<JOINT['RIGHT']
    middle = mid+F('.0521')+F('.011')+F('.00045')
    first = first_stage_cost()+F('.0008')
    height = max(first,middle,top+upper_two_lift+three_lift+second_lift)
    assert height==F('.1482')
    assert PAIR['beta_lower'](lag,F('2.834'))>F('.14830')>height
    JOINT['REAL']['envelope_bounds'](
        F(5,8),rho,F('.61475319'),F('.61475320'),50000,35686)
    assert JOINT['ARCH']['exp_upper'](F('.69314'))<2
    assert F('.71372')*F('.69314')-height>F('.3465')
    cap = F(116441,45000)-upper_two_lift-three_lift+old_first_lift
    assert F(116441,45000)-cap==F('.01015')
    print(f'Proportional: {middle_count} medium, {high_count} high intervals; '
          f'height {float(height)}, decay .3465, cap {cap}')


def verify_wider():
    lag,rho,alpha = F('.0414'),F('.3336'),F('.002')
    theta = F('.0115')
    JOINT['BASE']['verify_windows'](lag,rho)
    top,mid = F('.12655'),F('.0833')
    medium_count,_ = JOINT['joint_profile'](
        lag,rho,F('.00015'),True,F('.1352'),mid)
    auto = (F('.3334'),F('.33355'))
    high_count = WIDE['check_exact_bound'](WIDE['top_events'](lag,rho,auto),top)

    ten = F(1,110)
    eleven = F(1,11)-rho/4
    twelve = F(1,12)-F(5,64)
    assert 0<eleven<F(1,11)-F(1,12)
    assert 0<twelve<F(1,12)-F(1,13)
    through_sixteen = F(1,13)-F(1,17)
    seventeen_cut = F(5,88)
    seventeen = seventeen_cut-rho/6
    assert F(1,18)<rho/6<seventeen_cut<F(1,17)
    first = first_stage_cost()+ten+eleven+twelve+through_sixteen+seventeen
    assert first==F(45719,360000)+through_sixteen+seventeen<F('.146315')
    reserve = F('.1464')-first
    assert reserve>F('.000085')

    middle = mid+F('.0521')+F('.011')
    old_first_lift = F('.0104')
    upper_two_lift,three_lift = F('.01655'),F('.00245')
    second_lift = F('.0008')
    assert F('.3498')<F('.349')+upper_two_lift<F(3,8)
    last = top+upper_two_lift+three_lift+second_lift
    crt = 3*theta/4
    height = max(first,middle,last)+crt
    assert height==F('.155025')
    assert 2*rho+alpha<1 and 0<alpha<lag
    assert PAIR['exp_upper'](F(5))<(1-rho)/alpha<400
    assert alpha*5>crt and alpha*7<height
    assert PAIR['beta_lower'](lag,F('2.7785'))>F('.15505')>height
    JOINT['REAL']['envelope_bounds'](F(5,8),rho,F('.6160410'),F('.6160411'),50000,35542)
    assert JOINT['ARCH']['exp_upper'](F('.69314'))<2
    assert F('.71084')*F('.69314')-height>F('.33768')

    ratio_cut = F(3,44)
    assert F(1,15)<rho/5<ratio_cut<F(1,14)
    caps = 21*ten+28*(F(1,11)-F(1,15))+7*(F(1,14)-ratio_cut)+35*(F(1,15)-F(1,17))
    caps += 35*(seventeen_cut-F(1,18))+42*(F(1,17)-seventeen_cut)
    lift_gain = upper_two_lift+three_lift-old_first_lift
    cap = F(93853,36000)+caps-lift_gain
    gain = 7*(ten+eleven+twelve+through_sixteen+seventeen)+lift_gain
    assert lift_gain==F('.0086') and gain>F('.29648')
    print(f'Through seventeen blocks: {medium_count} medium, {high_count} high intervals; '
          f'first-stage height {float(first):.8f}, reserve {float(reserve):.8f}; '
          f'height {float(height):.8f}, decay .33768, cap {cap}, gain {float(gain):.8f}')


if __name__=='__main__':
    verify_low_character_projections()
    verify_proportional()
    verify_wider()
