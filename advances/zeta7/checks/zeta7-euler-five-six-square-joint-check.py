"""Rational rank-integral and archimedean certificates for the wider 5/6 repair."""

from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
PAIR = run_path(str(ROOT / 'zeta7-euler-seven-pair-height-profile-check.py'))
LOCAL = run_path(str(ROOT / 'zeta7-euler-pure-six-seven-nine-next-check.py'))
ARCH = run_path(str(ROOT / 'zeta7-euler-pure-six-eight-band-joint-check.py'))
REAL = run_path(str(ROOT / 'zeta7-euler-pure-six-high-shift-check.py'))

ZERO = (F(0),)*3


def row_basis(rows,dim):
    matrix = [list(map(F,row)) for row in rows]
    rank = 0
    for j in range(dim):
        pivot = next((i for i in range(rank,len(matrix)) if matrix[i][j]),None)
        if pivot is None:
            continue
        matrix[rank],matrix[pivot] = matrix[pivot],matrix[rank]
        divisor = matrix[rank][j]
        matrix[rank] = [v/divisor for v in matrix[rank]]
        for i,row in enumerate(matrix):
            if i != rank and row[j]:
                matrix[i] = [a-row[j]*b for a,b in zip(row,matrix[rank])]
        rank += 1
    return tuple(tuple(row) for row in matrix[:rank])


def one_delete_weights(nu,orders):
    modes = []
    for rho in range(6):
        for omit in range(nu-3,nu):
            phase = (rho+omit)%6
            if phase%3==0 or (phase%2==0 and omit!=nu-1):
                continue
            kept = tuple(i for i in range(nu) if i!=omit)
            poly = LOCAL['integer_shape']((kept,rho,nu-4,0))
            vector = tuple(x for k in range(1,orders+1) for x in poly[k])
            modes.append((vector,2 if phase%2 else 1))
    dim = 2*orders
    assert len(modes)==8 and sum(weight for _,weight in modes)==14
    assert len(row_basis([v for v,_ in modes],dim))==dim
    flats = {row_basis([modes[i][0] for i in indices],dim)
             for j in range(dim) for indices in combinations(range(len(modes)),j)}
    return flats,{sum(w for v,w in modes if len(row_basis(span+(v,),dim))>len(span))
                  for span in flats}


def verify_top(lag,bound,auto=F('.0048'),full_five=False,extra_events=None,extra_large=F(0)):
    include = PAIR['include']
    area_event = PAIR['area_event']
    add = PAIR['add']
    value = PAIR['value']
    w6 = [0,2,3,4,5,6,7,8,9,10,11,12,14]
    w4 = [0,6,7,8,9,10,11,12,14]
    for nu,orders,weights,card in ((5,3,w6,63),(5,2,w4,42),(6,3,w6,63)):
        flats,active = one_delete_weights(nu,orders)
        assert len(flats)==card and active==set(weights)-{0}

    from collections import defaultdict
    events = defaultdict(lambda:ZERO)
    a0,a1 = 3*(F(3,8)-lag)-1,F(1,8)
    events[0] = (F(0),lag+auto,F(0))
    events[a0] = (-a0**2/6,a0/3,F(-1,6))
    events[a1] = (a1**2/6,-a1/3,F(1,6))

    left,right = F('.225'),F('.249')
    corner = (1-lag)/4
    assert left<corner<right
    for x,y,m,b in ((left,corner,F(3,2),F(-5,16)),(corner,right,F(-1,2),(F(3,8)-lag)/2)):
        widths = defaultdict(lambda:ZERO)
        area_event(widths,x,y,(m,b),(F(0),F(1)))
        for cut,(c0,c1,c2) in widths.items():
            assert c2==0
            events[cut] = add(events[cut],(F(0),c0,c1))

    # Sizes of enabled one-deletion supports, with a quarter-AP unit.
    include(events,F('.1745'),F('.187'),[(F(3*n,2),-F(n,4)) for n in w6])
    switch5 = (1-lag)/5
    assert F('.188')<switch5<F('.199')
    for x,y,m,b in ((F('.188'),switch5,F(4),F(-5,8)),(switch5,F('.199'),F(-1),F(3,8)-lag)):
        # For the third root there are two optional half-prime phases on the right.
        lines = [(F(0),F(0))]
        lines.extend(((n*m+2*j)/4,(n*b-F(3,8)*j)/4)
                     for n in (w6 if full_five else w4) if n for j in (0,1,2))
        include(events,x,y,lines)
        assert max(F(7,2)*(m*z+b)+(2*z-F(3,8))/2 for z in (x,y))<F('.55')

    switch6 = (1-lag)/6
    assert F('.157')<switch6<F('.166')
    for x,y,m,b in ((F('.157'),switch6,F(4),F(-5,8)),(switch6,F('.166'),F(-2),F(3,8)-lag)):
        include(events,x,y,[(n*m/4,n*b/4) for n in w6])
        assert max(F(7,2)*(m*z+b) for z in (x,y))<F('.55')
    assert F(7,2)*(6*F('.187')-1)<F('.55')

    cutoff = F(1,5)
    # For larger ranks, all these bands can be billed at their full width.
    assert auto+F('.024')+F('.0125')+F('.011')+F('.009')+(a1*a1-a0*a0)/(6*cutoff)+extra_large<bound
    if extra_events is not None:
        for point,polynomial in extra_events.items():
            events[point] = add(events[point],polynomial)
    points = sorted({cutoff}|{s for s in events if 0<=s<cutoff})
    poly = ZERO
    for left,right in zip(points,points[1:]):
        poly = add(poly,events[left])
        a,b,c = add(poly,(F(0),-bound,F(0)))
        candidates = [left,right]
        if c<0 and left<-b/(2*c)<right:
            candidates.append(-b/(2*c))
        assert max(value((a,b,c),z) for z in candidates)<=0,(left,right)
    return len(points)-1


def verify():
    lag,rho = F('.036'),F('.339')
    assert lag+rho==F(3,8)
    ARCH['window_margins'](lag,rho,F('.166'),F('.1110'),eight_start=rho/3)
    for nu,band in ((8,(F('.1114'),F('.1129'))),(9,(F('.1005'),F('.1041')))):
        for x in band:
            assert lag<F(3,8)-3*x<1-nu*x and 3*x<rho<4*x
            assert max(F(3,8)-3*x,1-nu*x,F(3,4)-(nu-2)*x)<x
    for x in (F('.145'),F('.156')):
        assert F(3,8)-2*x<1-6*x and 2*x<rho<3*x
    for x in (F('.1745'),F('.187'),F('.188'),F('.199')):
        assert F('.75')-4*x<1-5*x and x<rho<2*x
        assert (F(3,8)-x)+2*x<F(3,4)
    for x in (F('.157'),F('.166')):
        assert (F(3,8)-2*x)+4*x<F(3,4) and F(3,4)-5*x<lag

    rank_intervals = PAIR['verify_bound'](lag,F('.07531'),True)
    mid = F('.0521')+F('.07531')+F('.011')
    assert F('.127')+F('.011')<mid==F('.13841')
    top = F('.0765')
    top_intervals = verify_top(lag,top)
    first = lag+F('.024')
    extra = F('.0022')
    assert top+first+extra==F('.1387')>mid
    assert PAIR['beta_lower'](lag,F('2.91'))>F('.1397')>F('.1387')

    REAL['envelope_bounds'](F(5,8),rho,F('.61315452'),F('.61315454'),40000,28690)
    assert ARCH['exp_upper'](F('.69314'))<2
    assert F('.71725')*F('.69314')-F('.1387')>F('.3584')
    savings = 5*(F('.0125')+F('.020'))+4*F('.011')-F('.0012')
    savings -= 3*(F('.0085')-F('.0048'))+7*(F('.0027')-F('.0015'))
    savings -= 7*(F('.3427')-rho)/2
    savings += first-F('.0563')+extra-F('.0088')
    assert savings==F('.16995')
    assert F(551129,180000)-savings==F(260269,90000)
    assert savings-(F('.3714')-F('.3584'))==F('.15695')
    print(f'{rank_intervals} medium intervals, {top_intervals} high intervals; .1387 height, .3584 decay, cap 260269/90000')


if __name__=='__main__':
    verify()
