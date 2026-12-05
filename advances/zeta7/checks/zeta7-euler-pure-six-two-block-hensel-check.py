"""Exact two-block affine compact directions and Hensel lifts."""

from math import comb
from pathlib import Path
from runpy import run_path


SECOND=run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-second-digit-check.py')))
FOUR=run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-four-block-check.py')))
BETA=run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-beta-jet-check.py')))
TRIPLE,BASE,FIELD,W=(SECOND[key] for key in ('triple','base','field','w6'))
ADD,SCALE,MUL,ABEL=(SECOND[key] for key in ('add','scale','multiply','abel'))
COEFFS=TRIPLE['coeffs']


def normalized_compact(kept,shifts,q):
    modulus=q**3
    denominator=TRIPLE['unit_denominator'](kept,q)
    inverse=pow(denominator,-1,q)
    out=[FIELD.zero]*3
    for k,c in enumerate(shifts):
        if not c:
            continue
        local=SECOND['numerator'](kept,k,q,modulus,3)
        out=[ADD(x,SCALE(W[k%6],c*y,modulus),modulus) for x,y in zip(out,local)]
    assert all(x%(q*q)==0 for value in out for x in value)
    return [tuple(x//(q*q)*inverse%q for x in value) for value in out]


def phase_groups(kept,q,R):
    unit=pow(TRIPLE['unit_denominator'](kept,q),-1,q)
    groups=({}, {})
    low2=[]
    for t in range(1,q):
        I=tuple((a-t)//q for a in kept if a%q==t)
        assert len(I)>=1
        if len(I)==1:
            assert I==(0,) and t>R-q
            group=(0,-2*q%6).index(t%6)
            groups[group][t]=-unit*TRIPLE['product_mod']((a-t for a in kept if a!=t),q)%q
        elif len(I)==2 and t<=R-q:
            assert I==(0,1)
            low2.append(t)
    assert all(groups)
    return groups,low2


def unit_moment(shifts,q,groups):
    """q times the unit-class Abel sum of Q(s)/s, modulo q."""
    sigma={**groups[0],**groups[1]}
    w=SECOND['reduce'](W[q%6],q)
    out=FIELD.zero
    for b in range(1,q):
        inverse=pow(b,-1,q)
        for k,c in enumerate(shifts):
            ell,t=divmod(b+k,q)
            if t not in sigma or not c:
                continue
            value=ADD(SCALE(w,ell,q),(-1,0),q)
            phase=W[(b+k)%6]
            out=ADD(out,SCALE(MUL(value,phase,q),c*inverse*sigma[t],q),q)
    return out


def upper_seed(d,p,q,r,R,L,kept,deleted):
    masked={j for j in deleted if p<j<=p+R}
    shifts=BASE['coefficients'](r,p,masked)
    low=[sum(shifts[k]*comb(r+j-k-1,j-k) for k in range(j+1))
         for j in range(len(masked)+1)]
    assert len(low)<=L and COEFFS(r,low)==shifts
    seed=low+[0]*(R-r+1-len(low))
    cols,values,_=BETA['upper_equations'](d,q,L,r,R,kept,deleted)
    colsp=[[p*p*x%q for x in col] for col in cols]
    initial=values(COEFFS(r,seed))
    corrections=TRIPLE['solve']([[col[i] for col in colsp]+[-initial[i]]
                                 for i in range(2)],q,len(cols))
    seed[L:]=[p*p*c for c in corrections]
    assert values(COEFFS(r,seed))==(0,0)
    U=[]
    for axis in range(2):
        v=TRIPLE['solve']([[col[i] for col in colsp]+[int(i==axis)]
                           for i in range(2)],q,len(cols))
        U.append([0]*L+[p*p*q*c for c in v])
    return seed,U


def automatic_seed(p,q,r,R,L,groups,low2):
    u=R-q
    H=R-r-L+1
    evaluation_nodes=[t for group in groups for t in group]
    residue_nodes=[t for t in low2 if t>=L]
    columns=[]
    for j in range(L,L+H):
        coeff=COEFFS(r-q,[0]*j+[p*p]+[0]*(L+H-1-j))
        assert len(coeff)==u+1
        columns.append([coeff[t] for t in residue_nodes]
                       +[sum(c*pow(t-v,-1,q) for v,c in enumerate(coeff))
                          for t in evaluation_nodes])
    U=[]
    for sector in groups:
        target=next(iter(sector))
        rhs=[0]*len(residue_nodes)+[-pow(sector[t],-1,q) if t==target else 0 for t in evaluation_nodes]
        v=TRIPLE['solve']([list(row)+[b] for row,b in zip(zip(*columns),rhs)],q,H)
        U.append([0]*L+[p*p*c for c in v])
    return [1]+[0]*(R-r),U


def reduced_value(phi,M,q,S,T,with_gradient=False):
    delta=(FIELD.one,SECOND['reduce'](W[-2*q%6],q))
    b=phi[2]
    a=ADD(phi[1],ADD(SCALE(delta[0],S,q),SCALE(delta[1],T,q),q),q)
    W2=W[2*q%6]
    E=ADD(ADD(M,SCALE(b,-1,q),q),MUL(W2,a,q),q)
    J=SECOND['inverse_jet']([FIELD.one,a,b],q)
    value=-FIELD.trace(ADD(MUL(J[6],E,q),MUL(MUL(W2,b,q),J[5],q),q))%q
    if not with_gradient:
        return value
    square=SECOND['mulpoly'](J,J,q)
    derivative=ADD(MUL(W2,J[6],q),
                   SCALE(ADD(MUL(square[5],E,q),MUL(MUL(W2,b,q),square[4],q),q),-1,q),q)
    gradient=tuple(-FIELD.trace(MUL(derivative,x,q))%q for x in delta)
    return value,gradient


def run_example(d,p,q,r,R,L):
    deleted=FOUR['separated_roots'](d,p)
    kept=sorted(set(range(1,d+1))-deleted)
    groups,low2=phase_groups(kept,q,R)
    automatic=q<=r
    if automatic:
        seed,U=automatic_seed(p,q,r,R,L,groups,low2)
    else:
        seed,U=upper_seed(d,p,q,r,R,L,kept,deleted)
    expected=([FIELD.zero,FIELD.one,FIELD.zero],
              [FIELD.zero,SECOND['reduce'](W[-2*q%6],q),FIELD.zero])
    assert all(normalized_compact(kept,COEFFS(r,v),q)==target for v,target in zip(U,expected))
    shifts=COEFFS(r,seed)
    phi=normalized_compact(kept,shifts,q)
    M=unit_moment(shifts,q,groups)
    assert phi[0]==FIELD.one
    assert all(unit_moment(COEFFS(r,v),q,groups)==FIELD.zero for v in U)
    if automatic:
        assert M==FIELD.zero

    for s,t in ((1,0),(0,1),(2,1),(5,3)):
        row=[reduced_value(phi,M,q,s*k,t*k) for k in range(8)]
        for _ in range(7):
            row=[(b-a)%q for a,b in zip(row,row[1:])]
        direction=ADD((s,0),SCALE(W[-2*q%6],t,q),q)
        seventh=TRIPLE['middle']['cyclopower'](direction,7,q)
        assert row[0]*pow(5040,-1,q)%q==-FIELD.trace(MUL(W[2*q%6],seventh,q))%q

    point=None
    for S in range(q):
        for T in range(q):
            value,gradient=reduced_value(phi,M,q,S,T,True)
            if value==0 and any(gradient):
                point=S,T,gradient
                break
        if point is not None:
            break
    assert point is not None
    S,T,gradient=point

    def actual(s,t):
        polynomial=[c+s*x+t*y for c,x,y in zip(seed,*U)]
        assert all(c%(p*p)==0 for c in polynomial[L:])
        head=BASE['exact_head'](d,r,FIELD,deleted,COEFFS(r,polynomial))
        if not automatic:
            assert BASE['residue'](p**7*head,p)==p-1
        return head

    initial=actual(0,0)
    assert BASE['residue'](q**7*initial,q)==reduced_value(phi,M,q,0,0)
    head=actual(S,T)
    valuations=[TRIPLE['valuation'](initial,q),TRIPLE['valuation'](head,q)]
    assert valuations[-1]>=-6
    print('q',q,'automatic',automatic,'sectors',tuple(map(len,groups)),
          'smooth',point,'first valuations',valuations,flush=True)
    axis=0 if gradient[0] else 1
    for digit in range(1,7):
        correction=-BASE['residue'](q**(7-digit)*head,q)*pow(gradient[axis],-1,q)%q
        if axis==0:
            S+=q**digit*correction
        else:
            T+=q**digit*correction
        head=actual(S,T)
        valuation=TRIPLE['valuation'](head,q)
        assert valuation>=digit-6
        valuations.append(valuation)
    print('q',q,'complete valuations',valuations,flush=True)


if __name__=='__main__':
    run_example(193,97,67,67,71,1)
    run_example(357,179,131,102,132,28)
