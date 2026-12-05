"""Exact order-fourteen middle-prime residues for the pure order-six family."""

from math import comb, prod
from pathlib import Path
from runpy import run_path


base = run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-sparse-check.py')))
field = base['Cyclotomic'](6,(1,-1,1))


def compensated_coefficients(r,p,deleted,pad_high=False):
    if not pad_high:
        return base['coefficients'](r,p,deleted,power=2)
    m=len(deleted)
    degree=r+m
    modulus=p*p
    bad=sorted({j%p for j in deleted if 1<=j%p<=degree})
    indices=bad+[k for k in range(degree,0,-1) if k not in bad][:m-len(bad)]
    term=lambda j: (-1)**j*comb(r,j) if 0<=j<=r else 0
    rows=[[term(k-j)%modulus for j in range(1,m+1)]+[-term(k)%modulus] for k in indices]
    for j in range(m):
        pivot=next(i for i in range(j,m) if rows[i][j]%p)
        rows[j],rows[pivot]=rows[pivot],rows[j]
        scalar=pow(rows[j][j],-1,modulus)
        rows[j]=[scalar*a%modulus for a in rows[j]]
        for i,row in enumerate(rows):
            if i!=j:
                rows[i]=[(a-row[j]*b)%modulus for a,b in zip(row,rows[j])]
    witness=[1]+[row[-1] for row in rows]
    result=[sum(witness[j]*term(k-j) for j in range(m+1)) for k in range(degree+1)]
    assert all(result[k]%modulus==0 for k in bad)
    return result


def powers():
    rows=[field.one]
    for _ in range(5):
        rows.append(field.multiply(rows[-1],field.omega))
    return rows


def cyclopower(row,n,q):
    result=field.one
    for _ in range(n):
        result=tuple(x%q for x in field.multiply(result,row))
    return result


def local_formula(q,p,a,shifts,deleted,retained):
    q_unit=prod(j//q if j%q==0 else j for j in retained)%q
    inverse=pow(q_unit,-1,q)
    x=y=0
    for k in range(1,len(shifts)):
        if not (k+q in deleted and k+2*q in deleted):
            continue
        rho=-prod((j-k)%q for j in retained if j!=k)*inverse%q
        assert rho
        if k==a-q:
            assert q<a
            y=shifts[k]*rho%q
        else:
            assert k%6==0 and k+q!=a and k+2*q!=a+p
            x=(x+shifts[k]*rho)%q
    c=prod((j-a)%q for j in retained)*inverse%q
    s=sum(c*pow(a-k,-1,q) for k,c in enumerate(shifts))%q if c else 0
    w=powers()
    aa=field.add((x,0),field.scale(w[-q%6],y))
    compact=-field.trace(field.multiply(cyclopower(aa,7,q),w[(2*q)%6]))%q
    result=(compact-c*x**6*s)%q
    return result,x,y,c


def full_head_residue(q,shifts,retained):
    # Direct reduction of the exact coefficient formula q^14*(QJ-1)/s^7.
    # This branch uses neither a classification of the exceptional classes nor
    # the compressed two-term formula.
    q_unit=prod(j//q if j%q==0 else j for j in retained)%q
    inverse=pow(q_unit,-1,q)
    w=powers()
    value_b=[prod((j-b)%q for j in retained)*inverse%q for b in range(q)]
    scaled_q=[]
    for b in range(q):
        value=field.zero
        for k,c in enumerate(shifts):
            value=field.add(value,field.scale(w[k%6],c*value_b[(k+b)%q]))
        scaled_q.append(tuple(x%q for x in value))
    assert scaled_q[0]==field.zero

    linear=field.zero
    for k,c in enumerate(shifts):
        derivative=0
        value=1
        for j in retained:
            derivative=(derivative*(j-k)-value)%q
            value=value*(j-k)%q
        linear=field.add(linear,field.scale(w[k%6],c*derivative*inverse))
    sixth=cyclopower(linear,6,q)
    # In the full quotient only q^2 Q times q^12 J_6*s^6 survives.
    denominator=field.add(field.one,field.scale(w[q%6],-1))
    denominator_conj=field.add(field.one,field.scale(w[-q%6],-1))
    assert field.multiply(denominator,denominator_conj)==field.one
    trace=field.zero
    for b in range(1,q+1):
        if b==q:
            f=field.multiply(linear,sixth)
        else:
            f=field.scale(field.multiply(scaled_q[b],sixth),pow(b,-1,q))
        trace=field.add(trace,field.multiply(f,field.multiply(w[b%6],denominator_conj)))
    return -field.trace(trace)%q


def main():
    cases=[(302,15,103,102,101,False), (407,15,139,132,137,False),
           (582,15,199,192,197,False), (530,15,181,180,179,True),
           (565,15,193,192,191,True), (1758,15,601,600,587,False)]
    for d,r,p,a,q,pad_high in cases:
        assert 170*d<500*p<171*d and d<3*q and q<p and a%6==0 and d-2*p<a<p
        d0={k for z in base['primes_through'](d) if z>p for k in range(z,d+1,z)}
        deleted=d0|{a,a+p}
        kept=[j for j in range(1,d+1) if j not in deleted]
        assert [j for j in kept if j%q==0]==[q,2*q]
        shifts=compensated_coefficients(r,p,d0,pad_high)
        assert len(shifts)-1<d-2*p
        assert sum(c*pow(a-k,-1,p) for k,c in enumerate(shifts))%p
        result,x,y,c=local_formula(q,p,a,shifts,deleted,kept)
        assert result==full_head_residue(q,shifts,kept)
        if d==302:
            head=base['exact_head'](d,r,field,deleted,shifts)
            assert base['residue'](q**14*head,q)==result!=0
        print((d,p,a,q),(x,y,c),result,flush=True)
    w=powers()
    for q in (11,13,17,19):
        for x in range(q):
            for y in range(q):
                a=field.add((x,0),field.scale(w[-q%6],y))
                t=field.trace(field.multiply(cyclopower(a,7,q),w[2*q%6]))%q
                assert (t==0)==(x==y)


if __name__=='__main__':
    main()
