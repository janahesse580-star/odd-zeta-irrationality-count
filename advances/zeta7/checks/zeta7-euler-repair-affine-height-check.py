"""Check short affine repairs of the actual Euler heads, with standard Python only."""

from fractions import Fraction as F
from math import comb, prod
from pathlib import Path
from runpy import run_path


BETA = run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-beta-jet-check.py')))
BASE, BLOCK, TRIPLE = (BETA[name] for name in ('BASE', 'BLOCK', 'TRIPLE'))


def polynomial_product(left, right):
    answer = [0]*(len(left)+len(right)-1)
    for i,x in enumerate(left):
        for j,y in enumerate(right):
            answer[i+j] += x*y
    return answer


def consecutive_product(first, last, omit_first, omit_last):
    answer = [1]
    for i in range(first,last+1):
        if not omit_first <= i <= omit_last:
            answer = polynomial_product(answer,[-i,1])
    return answer


def check_common_basis(r,L,R,q):
    for j in range(L,R-r+1):
        global_polynomial = consecutive_product(L,R,j,j+r)
        local_polynomial = consecutive_product(L,R-q,j,j+r-q)
        assert [a%q for a in global_polynomial] == [a%q for a in local_polynomial]


def certificate(p,r,L,R,triple_targets,upper_targets,four_targets,vector,old_bound,expected_depths):
    d = 2*p-1
    assert len(vector)==R-r+1-L and R<F(3*d,8)
    all_targets = triple_targets+upper_targets+four_targets
    pool = {j for q in BASE['primes_through'](d) if q>F(3*d,8) and q!=p for j in range(q,d+1,q)}
    restored = {u for u in range(1,p) if u in pool and u+p in pool}
    deleted = pool-restored
    kept = [j for j in range(1,d+1) if j not in deleted]
    masked = {j for j in deleted if p<j<=p+R}
    initial_shifts = BASE['coefficients'](r,p,masked,power=2)
    low = [sum(initial_shifts[k]*comb(r+j-k-1,j-k) for k in range(j+1))
           for j in range(len(masked)+1)]
    assert len(low)<=L
    low += [0]*(R-r+1-len(low))
    repaired = low[:L]+[p*p*x for x in vector]
    new_shifts = TRIPLE['coeffs'](r,repaired)
    modulus = prod(all_targets)
    initial_crt = [0]*len(vector)

    for q in all_targets:
        if q in triple_targets:
            check_common_basis(r,L,R,q)
            columns,_,_ = BLOCK['column_form'](d,r,q,R,L,kept,deleted)
            initial = TRIPLE['triple_formula'](d,r,None,q,low,kept,deleted)[2]
            actual = TRIPLE['triple_formula'](d,r,None,q,repaired,kept,deleted)[2]
        elif q in upper_targets:
            columns,values,_ = BETA['upper_equations'](d,q,L,r,R,kept,deleted)
            initial = values(TRIPLE['coeffs'](r,low))
            actual = values(new_shifts)
        else:
            check_common_basis(r,L,R,q)
            columns,values = BETA['four_equation'](d,q,L,r,R,kept,deleted)
            initial = values(low)
            actual = values(repaired)
        assert not any(actual)
        rows = [[p*p*column[i]%q for column in columns]+[-value]
                for i,value in enumerate(initial)]
        assert all((sum(a*x for a,x in zip(row,vector))-row[-1])%q==0 for row in rows)
        digits = TRIPLE['solve'](rows,q,len(vector))
        scale = modulus//q
        weight = scale*pow(scale,-1,q)
        initial_crt = [a+weight*b for a,b in zip(initial_crt,digits)]

    initial_crt = [(a+modulus//2)%modulus-modulus//2 for a in initial_crt]
    assert max(map(abs,initial_crt)) == old_bound > max(map(abs,vector))
    assert repaired[0]==1 and all(new_shifts[k]%(p*p)==0 for k in range(1,R+1) if k+p in deleted)
    head = BASE['exact_head'](d,r,BLOCK['field'],deleted,new_shifts)
    assert BASE['residue'](p**7*head,p)==p-1
    depths = tuple((q,TRIPLE['valuation'](head,q)) for q in sorted(all_targets))
    assert depths==expected_depths
    print(d, r, len(vector), old_bound, max(map(abs,vector)), depths, flush=True)


if __name__=='__main__':
    certificate(197,114,30,146,(107,),(137,),(97,),
                (1163,-1031,-560),680940,((97,-14),(107,-7),(137,-7)))
    certificate(197,108,30,146,(101,107),(137,139),(97,),
                (-27,-18,6,26,15,-1,0,-33,-19),8431418582,
                ((97,-14),(101,-7),(107,-7),(137,-7),(139,-7)))
    certificate(199,106,29,147,(101,),(137,139),(97,),
                (1,2,1,7,6,-3,2,1,1,1,7,0,0),73516733,
                ((97,-14),(101,-7),(137,-7),(139,-7)))
