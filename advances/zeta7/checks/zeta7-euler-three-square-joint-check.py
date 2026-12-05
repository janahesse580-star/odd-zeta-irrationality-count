"""Exact support and joint height bounds for the lower three-block square repair."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
BASE = run_path(str(ROOT / 'zeta7-euler-three-shoulder-joint-check.py'))
LOCAL = run_path(str(ROOT / 'zeta7-euler-pure-six-seven-nine-next-check.py'))
SMALL, FULL, JOINT, PAIR, REAL, ARCH = (BASE[k] for k in ('SMALL','FULL','JOINT','PAIR','REAL','ARCH'))
ZERO = (F(0),)*3
LEFT, RIGHT = F('.25015'), F('.31235')
OLD_LEFT, OLD_RIGHT = F('.2515'), F('.3115')


def modes_and_weights():
    def mode(kept, phase, order):
        poly = LOCAL['integer_shape']((kept, phase, order, 0)) + [(0,0)]*3
        return poly[1]+poly[2]+poly[3]

    low = [
        (mode((0,1,2),2,1),(3,0,0)), (mode((0,1,2),4,1),(3,0,0)),
        (mode((0,1,3),3,1),(2,0,0)), (mode((0,1,3),5,1),(2,0,0)),
    ]
    high = [
        (mode((0,2),0,0),(0,2,0)), (mode((0,2),4,0),(0,2,0)),
        (mode((0,1),3,0),(0,2,1)), (mode((0,1),5,0),(0,2,1)),
    ]
    assert abs(LOCAL['determinant']([v for v,_ in low+[high[0],high[2]]]))==2
    modes = low+high
    basis = JOINT['row_basis']
    flats = {basis([modes[j][0] for j in selected],6)
             for k in range(6) for selected in combinations(range(8),k)}
    active_weights = set()
    for span in flats:
        active = [weight for v,weight in modes if len(basis(span+(v,),6))>len(span)]
        active_weights.add(tuple(sum(w[j] for w in active) for j in range(3)))
    assert len(flats)==197 and len(active_weights)==67
    assert (10,8,2) in active_weights and (0,0,0) not in active_weights
    return active_weights


def low_three_profile(lag):
    for x in (LEFT,RIGHT):
        u,b = F(3,8)-x,1-3*x
        assert 0<lag<u<b<x
        assert b<F(3,4)-2*x<x and u+2*x<F(3,4)<lag+3*x
        assert 1-2*x>F(3,8) and lag+2*x>F(1,2)
    weights = modes_and_weights()
    lines = sorted({(F(0),F(0))}|{
        ((-l+4*h+3*e)/F(4),(l*(F(3,8)-lag)-h-F(3,4)*e)/4)
        for l,h,e in weights
    })
    events = defaultdict(lambda:ZERO)
    PAIR['include'](events,LEFT,RIGHT,lines)

    # If the complementary-rank branch can occur, replace the discrete
    # bill by a full digit. The maximum n(x) comes from (10,8,2).
    width = defaultdict(lambda:ZERO)
    m,b = F(7),-F('1.4375')-F(5,2)*lag
    assert all(a*x+c<=m*x+b for a,c in lines for x in (LEFT,RIGHT))
    PAIR['area_event'](width,LEFT,RIGHT,(-m,F(3,4)-b),(F(0),F(1)))
    for cut,(c0,c1,c2) in width.items():
        assert c2==0
        events[cut]=PAIR['add'](events[cut],(F(0),c0,c1))
    threshold = (-m,F(3,4)-b)
    cuts = {LEFT,RIGHT}
    for (a,c),(a1,c1) in combinations(set(lines)|{threshold},2):
        if a!=a1 and LEFT<(c1-c)/(a-a1)<RIGHT:
            cuts.add((c1-c)/(a-a1))
    cuts = sorted(cuts)
    for left,right in zip(cuts,cuts[1:]):
        x = (left+right)/2
        def at(line):
            return line[0]*x+line[1]
        ordered = sorted(lines,key=at)
        for (a,c),(a1,c1) in zip(ordered,ordered[1:]):
            last = max((a1,c1),threshold,key=at)
            PAIR['area_event'](events,left,right,last,(a-a1,c-c1))
    return events


def joint_profile(lag,rho,auto,small,top_bound,middle_bound):
    high,large = BASE['shoulder'](lag,rho)
    for cut,poly in low_three_profile(lag).items():
        high[cut]=PAIR['add'](high[cut],poly)
    high_count = JOINT['verify_top'](lag,top_bound,auto=auto,full_five=True,
                                    extra_events=high,extra_large=large+RIGHT-LEFT)
    medium = SMALL['medium_events'](lag) if small else PAIR['create_events'](lag,True)
    lines = [(F(3),F('-.75')),(F(-1),F(3,8)-lag),(F(2),-F(3,8)-lag)]
    for a,b in ((LEFT,OLD_LEFT),(OLD_RIGHT,RIGHT)):
        PAIR['include'](medium,a,b,lines)
    PAIR['include'](medium,BASE['LEFT'],BASE['RIGHT'],[(F(3),F('-.75'))])
    middle_count = FULL['verify_middle'](lag,middle_bound,medium)
    return middle_count,high_count


def check_proportional():
    lag,rho=F('.039'),F('.336')
    BASE['verify_windows'](lag,rho,F('.1119'))
    auto = F('.0018')
    top,mid = F('.1375'),F('.08465')
    middle_count,high_count = joint_profile(lag,rho,auto,False,top,mid)
    first = F('.1435')+F('.0008')
    five_auto = F('.00045')
    for x in (F('.1668'), F('.1668')+five_auto):
        assert F(1,6)<x and 2*x<rho<3*x and lag<F(3,8)-2*x<1-5*x<x
        assert F(3,8)+2*x<F(3,4) and lag+5*x>F(3,4)
    middle = mid+F('.0521')+F('.011')+five_auto
    extra_u,j = F('.00985'),F('.0008')
    assert F('.3498')<F('.349')+extra_u<F(3,8)
    height = max(first,middle,top+extra_u+j)
    assert height==F('.1482')
    assert PAIR['beta_lower'](lag,F('2.834'))>F('.14830')>height
    REAL['envelope_bounds'](F(5,8),rho,F('.61475319'),F('.61475320'),50000,35686)
    assert ARCH['exp_upper'](F('.69314'))<2
    assert F('.71372')*F('.69314')-height>F('.3465')
    improvement = 2*(OLD_RIGHT-OLD_LEFT)+9*((RIGHT-LEFT)-(OLD_RIGHT-OLD_LEFT))
    improvement -= lag+F('.024')-extra_u+7*(F('.001')-five_auto)
    cap = F(120167,45000)-improvement
    print(f'Only proportional: {middle_count} medium, {high_count} high intervals; '
          f'height {float(height):.5f}, decay .3465, cap {cap}, improvement {float(improvement):.6f}')


def check_small(ten_block=False):
    lag,rho,alpha=F('.0414'),F('.3336'),F('.002')
    BASE['verify_windows'](lag,rho)
    assert 2*rho+alpha<1 and alpha<lag
    auto,top,mid = F('.00015'),F('.1352'),F('.0833')
    middle_count,high_count = joint_profile(lag,rho,auto,True,top,mid)
    ten_width = F(1,110) if ten_block else F(0)
    theta = F('.0032') if ten_block else F('.0115')
    extra_u,j = (F('.01655') if ten_block else F('.0104')),F('.0008')
    assert F('.3498')<F('.349')+extra_u<F(3,8)
    first = F('.1435')+ten_width
    middle = mid+F('.0521')+F('.011')
    local_height = max(first,middle,top+extra_u+j)
    crt = 3*theta/4
    height = local_height+crt
    assert PAIR['exp_upper'](F(5))<(1-rho)/alpha<400
    assert alpha*5>crt and alpha*7<height
    assert height==(F('.1459')+F(1,110) if ten_block else F('.155025'))
    assert PAIR['beta_lower'](lag,F('2.7785'))>F('.15505')>height
    REAL['envelope_bounds'](F(5,8),rho,F('.6160410'),F('.6160411'),50000,35542)
    real = F('.3377') if ten_block else F('.33768')
    assert F('.71084')*F('.69314')-height>real
    improvement = 2*(OLD_RIGHT-OLD_LEFT)+9*((RIGHT-LEFT)-(OLD_RIGHT-OLD_LEFT))
    improvement -= lag+F('.024')-extra_u
    cap = F(484529,180000)-improvement+21*ten_width
    label = 'With small primes and ten blocks' if ten_block else 'With small primes'
    print(f'{label}: {middle_count} medium, {high_count} high intervals; '
          f'height {float(height):.8f}, decay {float(real)}, cap {cap}')
    return cap,theta


if __name__=='__main__':
    check_proportional()
    small_cap,small_theta = check_small()
    wider_cap,wider_theta = check_small(ten_block=True)
    outside_small_bound = F(21,4)*(small_theta-wider_theta)
    common_gain = small_cap+F(28,110)-wider_cap-outside_small_bound
    assert common_gain==F(7,110)+F('.00615')-F('.043575')>F('.0262')
