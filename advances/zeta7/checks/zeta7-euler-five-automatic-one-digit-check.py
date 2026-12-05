"""Exact four-mode check and full rational-head valuation for automatic G5."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


PARENT=run_path(str(Path(__file__).with_name('zeta7-euler-five-six-full-second-digit-check.py')))
FOUR,TRIPLE,FIELD,W,COEFFS,ADD,SCALE,OLDER,SHAPE=(PARENT[n] for n in
    ('FOUR','TRIPLE','FIELD','W','COEFFS','ADD','SCALE','OLDER','SHAPE'))
MODES=(((0,1,2),4,1,0),((0,1,3),3,1,0),((0,1,2,4),2,2,0),((0,1,2,3),3,2,0))


def exact_case(d,p,q,r,L,H):
    R=r+L+H-1
    u=R-2*q
    assert 5*q<d<6*q and 2*q<=r and R*8<3*d and L<=u<d-5*q<q
    deleted=FOUR['separated_roots'](d,p)
    kept=sorted(set(range(1,d+1))-deleted)
    by_class=[[] for _ in range(q)]
    for j in kept:
        by_class[j%q].append(j)
    unit=pow(TRIPLE['unit_denominator'](kept,q),-1,q)
    rows=[]
    symbols=[]
    weights=[]
    for t in range(1,q):
        I=tuple((j-t)//q for j in by_class[t])
        rho=t*pow(q,-1,6)%6
        assert len(I)>=3
        if len(I)==3:
            assert t>u
            rows.append(t)
            symbols.append((I,rho,1,0))
            deepest=True
        elif len(I)==4 and L<=t<=u:
            rows.append(t)
            symbols.append((I,rho,2,0))
            deepest=False
        else:
            continue
        sigma=(-1)**len(I)*unit*TRIPLE['product_mod']((j-t for j in kept if j%q!=t),q)%q
        weights.append(-2*sigma%q if deepest else sigma)
    assert set(symbols)==set(MODES) and len(rows)<=H
    cols=[]
    for j in range(L,L+H):
        A=COEFFS(r-2*q,[0]*j+[p*p]+[0]*(L+H-1-j))
        cols.append([A[t] if t<=u else sum(c*pow(t-v,-1,q) for v,c in enumerate(A))
                     for t in rows])

    def direction(mode):
        selected=symbols.index(mode)
        rhs=[int(i==selected)*pow(s,-1,q) for i,s in enumerate(weights)]
        matrix=[list(line)+[a] for line,a in zip(zip(*cols),rhs)]
        return [0]*L+[p*p*x for x in TRIPLE['solve'](matrix,q,H)]

    exponent=4
    modulus=q**(exponent+1)
    table=[(k,OLDER['SECOND']['numerator'](kept,k,q,modulus,exponent+1))
           for k in range(R+1) if len(by_class[k%q])<=exponent]

    def compact(P):
        shifts=COEFFS(r,P)
        polynomial=[FIELD.zero]*(exponent+1)
        for k,local in table:
            polynomial=[ADD(a,SCALE(W[k%6],shifts[k]*b,modulus),modulus)
                        for a,b in zip(polynomial,local)]
        divisor=q**exponent
        assert all(x%divisor==0 for a in polynomial for x in a)
        return [tuple(x//divisor*unit%q for x in a) for a in polynomial]

    axes=[direction(mode) for mode in MODES]
    for axis,mode in zip(axes,MODES):
        expected=(SHAPE(mode)+[FIELD.zero]*5)[:5]
        if q%6==5:
            expected=[(a+b,-b) for a,b in expected]
        assert compact(axis)==[tuple(x%q for x in a) for a in expected]

    seed=[1]+[0]*(L+H-1)
    leading=OLDER['PREV']['leading_head']
    if not leading(compact(seed),q):
        for a in range(1,8):
            trial=[x+a*y for x,y in zip(seed,axes[0])]
            if leading(compact(trial),q):
                seed=trial
                break
    assert leading(compact(seed),q)
    columns=[sum(compact(axis),()) for axis in axes]
    vector=sum(compact(seed),())
    matrix=[list(line)+[-v] for line,v in zip(zip(*columns),vector)]
    sol=TRIPLE['solve'](matrix,q,len(axes))
    after=[v+sum(a*P[j] for a,P in zip(sol,axes)) for j,v in enumerate(seed)]
    assert compact(after)==[FIELD.zero]*5
    depths=PARENT['exact_head_depths'](kept,q,5,[COEFFS(r,P) for P in (seed,after)])
    assert depths==[14,7]
    print('automatic two-Frobenius five-block full head',d,q,depths,flush=True)


if __name__=='__main__':
    assert PARENT['DET']([SHAPE(k)[1]+SHAPE(k)[2] for k in MODES])==-216
    for x in (F(".1668"),F(".1683")):
        L=F(".038")
        assert L<F(3,8)-2*x<1-5*x<F(1,2)-2*x<x
        assert 2*x<F(".337") and 5*x>F(3,4)
    exact_case(1153,577,197,416,11,5)
