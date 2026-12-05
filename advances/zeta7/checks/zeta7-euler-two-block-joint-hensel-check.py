"""Two simultaneous upper-block Abel lifts on one exact rational head."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
TWO = run_path(str(ROOT / 'zeta7-euler-pure-six-two-block-hensel-check.py'))
BASE, TRIPLE, FIELD = (TWO[key] for key in ('BASE', 'TRIPLE', 'FIELD'))
COEFFS = TWO['COEFFS']


def verify():
    d, p, r, R, L = 357, 179, 102, 132, 28
    q0, q1 = 127, 131
    primes = (q0, q1)
    product = q0*q1
    deleted = TWO['FOUR']['separated_roots'](d,p)
    kept = sorted(set(range(1,d+1))-deleted)
    local = {q:TWO['upper_seed'](d,p,q,r,R,L,kept,deleted) for q in primes}

    def crt(rows):
        result = []
        for a,b in zip(rows[q0],rows[q1]):
            assert a%(p*p)==b%(p*p)==0
            a,b = a//(p*p),b//(p*p)
            z = a+q0*((b-a)*pow(q0,-1,q1)%q1)
            result.append(p*p*((z+product//2)%product-product//2))
        return result

    seed = local[q0][0][:L]+crt({q:local[q][0][L:] for q in primes})
    assert seed[:L]==local[q1][0][:L]
    def head(P):
        value = BASE['exact_head'](d,r,FIELD,deleted,COEFFS(r,P))
        assert BASE['residue'](p**7*value,p)==p-1
        return value

    initial = head(seed)
    stage1, gradients = {},{}
    for q in primes:
        compact = TWO['normalized_compact'](kept,COEFFS(r,seed),q)
        groups,_ = TWO['phase_groups'](kept,q,R)
        moment = TWO['unit_moment'](COEFFS(r,seed),q,groups)
        assert BASE['residue'](q**7*initial,q)==TWO['reduced_value'](compact,moment,q,0,0)
        point = next((s,t,g) for s in range(q) for t in range(q)
                     for value,g in [TWO['reduced_value'](compact,moment,q,s,t,True)]
                     if value==0 and any(g))
        s,t,gradients[q] = point
        inverse = pow(product//q,-1,q)
        U,V = local[q][1]
        stage1[q] = [inverse*(s*a//q+t*b//q) for a,b in zip(U[L:],V[L:])]

    first_coeffs = [a+product*b for a,b in zip(seed,[0]*L+crt(stage1))]
    first = head(first_coeffs)
    assert all(BASE['residue'](q**7*first,q)==0 for q in primes)

    axes = [row[L:] for row in local[q1][1]]
    gradient = gradients[q1]
    axis = 0 if gradient[0] else 1
    move = -BASE['residue'](q1**6*first,q1)*pow(q0*gradient[axis],-1,q1)%q1
    stage2 = {q1:[move*v//q1 for v in axes[axis]]}

    # Exercise a nonzero coordinate vector in the first-row kernel at q0.
    cols,_,_ = TWO['BETA']['upper_equations'](d,q0,L,r,R,kept,deleted)
    for j,col in enumerate(cols):
        trial = [p*p*int(i==j) for i in range(len(cols))]
        for c,U in zip(col,local[q0][1]):
            trial = [a-p*p*c*(b//q0) for a,b in zip(trial,U[L:])]
        if any(v//(p*p)%q0 for v in trial):
            stage2[q0] = trial
            break
    assert q0 in stage2
    _,values,_ = TWO['BETA']['upper_equations'](d,q0,L,r,R,kept,deleted)
    assert values(COEFFS(r,[0]*L+stage2[q0]))==(0,0)
    final = head([a+product*q1*b for a,b in zip(first_coeffs,[0]*L+crt(stage2))])
    assert BASE['residue'](q0**7*final,q0)==0
    assert BASE['residue'](q1**6*final,q1)==0
    depths = [tuple(-TRIPLE['valuation'](v,q) for q in primes) for v in (initial,first,final)]
    assert depths[0]==(7,7) and depths[1]==(6,6) and depths[2]==(6,5)
    assert F(153359,45000)-F(357,10000)==F(60701,18000)
    assert F(888,10000)+F(312,10000)+F(45,10000)==F(1245,10000)<F(1246,10000)
    print(f'Two upper primes {primes}: exact head depths {depths}, protection retained',flush=True)


if __name__=='__main__':
    verify()
