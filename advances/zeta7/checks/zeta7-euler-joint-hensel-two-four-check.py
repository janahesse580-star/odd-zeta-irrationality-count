"""Simultaneous upper two-block and enhanced four-block lifts on one rational head."""

from fractions import Fraction
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
TWO = run_path(str(ROOT / 'zeta7-euler-pure-six-two-block-hensel-check.py'))
FOUR = run_path(str(ROOT / 'zeta7-euler-four-block-seventh-layer-check.py'))
BASE, TRIPLE, FIELD = (TWO[key] for key in ('BASE', 'TRIPLE', 'FIELD'))


def verify():
    d,p,r,R,L,size = 325,163,81,120,28,12
    upper,four = 113,79
    product = upper*four
    deleted = TWO['FOUR']['separated_roots'](d,p)
    kept = sorted(set(range(1,d+1))-deleted)
    upper_seed,upper_axes = TWO['upper_seed'](d,p,upper,r,R,L,kept,deleted)
    four_seed,four_axes,make_four_curve,_,_,four_deleted = FOUR['four_directions'](
        d,p,four,r,L,size,upper_seed[:L],(32,40,39,35))
    assert deleted==four_deleted

    def crt(left,right):
        result = []
        for a,b in zip(left,right,strict=True):
            assert a%(p*p)==b%(p*p)==0
            a,b = a//(p*p),b//(p*p)
            combined = b+four**2*((a-b)*pow(four**2,-1,upper)%upper)
            modulus = upper*four**2
            result.append(p*p*((combined+modulus//2)%modulus-modulus//2))
        return result

    seed = upper_seed[:L]+crt(upper_seed[L:],four_seed[L:])

    def head(P):
        shifts = TWO['COEFFS'](r,P)
        value = BASE['exact_head'](d,r,FIELD,deleted,shifts)
        assert BASE['residue'](p**7*value,p)==p-1
        return value

    initial = head(seed)
    initial_shifts = TWO['COEFFS'](r,seed)
    upper_phi = TWO['normalized_compact'](kept,initial_shifts,upper)
    groups,_ = TWO['phase_groups'](kept,upper,R)
    upper_moment = TWO['unit_moment'](initial_shifts,upper,groups)

    def upper_curve(s,t):
        return TWO['reduced_value'](upper_phi,upper_moment,upper,s,t,True)

    four_curve = make_four_curve(seed)
    assert upper_curve(0,0)[0]==BASE['residue'](upper**7*initial,upper)
    assert four_curve(0,0)==BASE['residue'](four**7*initial,four)
    s,t,gradient = next((s,t,g) for s in range(upper) for t in range(upper)
                        for value,g in [upper_curve(s,t)] if value==0 and any(g))

    def derivative(s,t,axis):
        values = [four_curve(s+x,t) if axis==0 else four_curve(s,t+x) for x in range(8)]
        rows = [[x**i%four for i in range(8)]+[y] for x,y in enumerate(values)]
        return TRIPLE['solve'](rows,four,8)[1]

    u,v = next((u,v) for u in range(four) for v in range(four)
               if four_curve(u,v)==0 and (derivative(u,v,0) or derivative(u,v,1)))
    upper_inverse = pow(four,-1,upper)
    four_inverse = pow(upper,-1,four)
    upper_moves = [upper_inverse*(s*a+t*b)//upper for a,b in zip(*upper_axes)][L:]
    four_moves = [four_inverse*(u*a+v*b) for a,b in zip(*four_axes)][L:]
    first = [a+product*b for a,b in zip(seed,[0]*L+crt(upper_moves,four_moves))]
    first_head = head(first)
    assert BASE['residue'](upper**7*first_head,upper)==0
    assert BASE['residue'](four**7*first_head,four)==0

    axis = 0 if gradient[0] else 1
    residual = BASE['residue'](upper**6*first_head,upper)
    scale = -residual*pow(four*gradient[axis],-1,upper)%upper
    second_upper = [scale*v//upper for v in upper_axes[axis][L:]]
    second_move = [0]*L+crt(second_upper,[0]*size)
    final = head([a+product*upper*b for a,b in zip(first,second_move)])
    depths = [tuple(-TRIPLE['valuation'](A,q) for q in (upper,four))
              for A in (initial,first_head,final)]
    assert depths==[(7,7),(6,6),(5,6)],depths
    print(f'd={d}, primes {(upper,four)}, simultaneous exact head depths {depths}; protection retained',flush=True)


def check_bounds():
    f = Fraction
    assert f('.0636')+f('.0552')+f('.0057')==f('.1245')<f('.1246')
    for nu,left,right in ((8,f('.1114'),f('.1144')),(9,f('.1005'),f('.1041'))):
        assert f(1,nu+1)<left<right<f(1,nu)
        for x in (left,right):
            assert 3*x<f('.3438')<4*x
            assert f('.0312')<f('.375')-3*x<1-nu*x
            assert f('.375')-3*x-f('.0312')<x
    assert f('.087')+f('.003')+f('.0036')==f('.0936')<f('.1246')
    assert f(153359,45000)-f('.0609')-7*(f('.003')+f('.0036'))==f(297079,90000)
    left,right = f('.1409'),f('.1417')
    assert f('.126')<left<f(173,1225)<right<f('.142')
    width = right-left
    assert f('.1246')+width==f('.1254')<f('.12542')
    assert f(297079,90000)-7*width==f(296575,90000)
    assert f('.3764')-width==f('.3756') and 6*width==f('.0048')

    assert f(13*10**9)*f(5,8)>8*10**9 and 110000**2<13*10**9
    mangoldt = f('.0314')/2-4*f(11,8)/(840*22)
    assert mangoldt-f(24,110000)>f('.0151')
    print('Exact band geometry, joint budgets and effective mod-24 margin verified',flush=True)


if __name__=='__main__':
    verify()
    check_bounds()
