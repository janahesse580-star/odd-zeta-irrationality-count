"""Exact second-digit ranks and actual rational-head denominators."""

from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
from runpy import run_path


PARENT=run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-seven-nine-check.py')))
FOUR,TRIPLE,FIELD,W=(PARENT[name] for name in ('FOUR','TRIPLE','FIELD','W'))
ADD,SCALE,MUL,ABEL=(PARENT[name] for name in ('ADD','SCALE','MUL','ABEL'))
TOP=PARENT['TOP']

# A mode is (retained levels, phase exponent, difference order, argument shift).
H7=((0,1,2,4),2,2,0)
K7=((0,1,2,4),3,1,1)
LOW7=(((0,1,2,3,4),2,2,0),((0,1,2,3,5),1,2,0),
      ((0,1,2,3,6),3,2,0),((0,1,2,4,5),4,2,0))
HIGH7=(((0,1,3,4),5,1,0),((0,1,3,6),3,1,0))
BASIS7=(H7,K7)+LOW7+HIGH7
EXTRA={
    '8u':((0,1,2,3,4,5),1,2,0),
    '8l':((0,1,2,3,4,6),0,3,0),
    '9u':((0,1,2,3,4,5,6),0,3,0),
    '9l':((0,1,2,3,4,6,9),0,3,0),
}
PAIR_RETENTIONS={
    8:{(0,1,2,3,5):(4,6),(0,1,2,4,5):(3,7),(0,1,2,4,7):(3,5)},
    9:{(0,1,2,3,4,6):(5,7),(0,1,2,3,5,6):(4,8),(0,1,2,3,5,8):(4,6)},
}


@lru_cache(maxsize=None)
def signed_binomial_row(power):
    values=[1]
    for k in range(power):
        values.append(-values[-1]*(power-k)//(k+1))
    return values


def COEFFS(power,poly):
    row=signed_binomial_row(power)
    result=[0]*(power+len(poly))
    for j,c in enumerate(poly):
        if c:
            for k,b in enumerate(row):
                result[k+j]+=c*b
    return result


def integer_shape(mode):
    I,rho,e,shift=mode
    result=[FIELD.zero]*(len(I)+1)
    for j in range(e+1):
        coeff=[1]
        for root in I:
            constant=shift+j-root
            coeff=[x+constant*y for x,y in zip([0]+coeff,coeff+[0])]
        phase=FIELD.scale(W[(rho+j)%6],(-1)**j*comb(e,j))
        result=[FIELD.add(a,FIELD.scale(phase,b)) for a,b in zip(result,coeff)]
    assert result[0]==FIELD.zero
    return result


def exact_abel(coeff):
    row=[]
    for z in range(1,len(coeff)+1):
        value=FIELD.zero
        for a in reversed(coeff):
            value=FIELD.add(a,FIELD.scale(value,z))
        row.append(value)
    result=FIELD.zero
    for j in range(len(row)):
        result=FIELD.add(result,FIELD.multiply(row[0],W[(2*j+2)%6]))
        row=[FIELD.add(b,FIELD.scale(a,-1)) for a,b in zip(row,row[1:])]
    return result


def determinant(rows):
    rows=[list(map(F,row)) for row in rows]
    det=F(1)
    for i in range(len(rows)):
        p=next((j for j in range(i,len(rows)) if rows[j][i]),None)
        if p is None:
            return 0
        if p!=i:
            rows[p],rows[i]=rows[i],rows[p]
            det=-det
        det*=rows[i][i]
        for j in range(i+1,len(rows)):
            change=rows[j][i]/rows[i][i]
            rows[j]=[a-change*b for a,b in zip(rows[j],rows[i])]
    assert det.denominator==1
    return det.numerator


def exact_seven_geometry():
    nu,e=7,2
    xlo,xhi=F(1,8),F(1,7)
    lines=[(a,-i) for a in (F(3,8),F(3,4),F(1)) for i in range(nu+1)]+[(0,0),(0,1)]
    cuts=sorted({xlo,xhi}|{F(a-b,j-i) for a,i in lines for b,j in lines if i!=j
                            and xlo<F(a-b,j-i)<xhi})
    all_modes=set()
    for x in cuts[1:-1]+[(a+b)/2 for a,b in zip(cuts,cuts[1:])]:
        yc=sorted({F(0),x}|{a+b*x for a,b in lines if 0<a+b*x<x})
        for y in yc[1:-1]+[(a+b)/2 for a,b in zip(yc,yc[1:])]:
            sites=tuple(i for i in range(nu+1) if y+i*x<=1)
            for rho in range(12):
                deletable=[i for i in sites if y+i*x>F(3,8) and (rho+i)%3 and (rho+i)%4
                           and ((rho+i)%2 or y+i*x>F(3,4))]
                for depth in (2,3):
                    for absent in combinations(deletable,len(sites)-nu+depth):
                        I=tuple(i for i in sites if i not in absent)
                        if depth==2 and y<=F(3,8)-e*x:
                            all_modes.add((I,rho%6,e,0))
                        elif depth==3:
                            # This includes low classes in case the actual R is slightly smaller.
                            all_modes.add((I,rho%6,e-1,0))
    return all_modes


def check_ranks():
    def full_vector(shape):
        ticks=(integer_shape(shape)+[FIELD.zero]*6)[1:6]
        return tuple(x for pair in ticks for x in pair)

    columns=[full_vector(k) for k in BASIS7]
    minor=None
    for chosen in combinations(range(10),8):
        det=determinant([[column[i] for i in chosen] for column in columns])
        if det:
            minor=(chosen,det)
            break
    assert minor is not None
    shapes=exact_seven_geometry()
    for mode in shapes:
        ext=columns+[full_vector(mode)]
        assert all(not determinant([[col[i] for i in rows] for col in ext])
                   for rows in combinations(range(10),9))
    print('seven-block modes',len(shapes),'rank minor',minor,flush=True)
    _,pair_C=certify_pair_difference(H7,3,5)
    _,pair_E=certify_pair_difference(H7,3,6)
    pairs=[full_vector(k) for k in LOW7+(pair_C,pair_E)]
    assert determinant([x[:5] for x in pairs[:5]])==555072
    assert all(not determinant([[col[i] for i in rows] for col in pairs])
               for rows in combinations(range(10),6))

    expected={'8u':-357120,'9u':-78257664,'8l':-276480,'9l':-43296768}
    for scope,extra in EXTRA.items():
        nu=int(scope[0])
        e=3 if nu==9 else 2
        order=e-1 if scope=='9l' else e
        top=[(I,rho,order,0) for I,rho in sorted(TOP[nu])]
        # The 8-block order is 2 in both cases: upper Δ², lower high Δ^(3−1).
        cols=[]
        for mode in top+[extra]:
            poly=integer_shape(mode)
            cols.append(poly[1]+exact_abel(poly[1:]))
        assert determinant(cols)==expected[scope]
        print(scope,'four-row determinant',expected[scope],flush=True)
        if scope[-1]=='u':
            pair_modes=set()
            for mode in top:
                first,second=PAIR_RETENTIONS[nu][mode[0]]
                pair_modes.update(certify_pair_difference(mode,first,second))
            assert extra in pair_modes


def certify_pair_difference(mode,first,second):
    I,rho,e,shift=mode
    left=(tuple(sorted(I+(first,))),rho,e,shift)
    right=(tuple(sorted(I+(second,))),rho,e,shift)
    a,b,p=integer_shape(left),integer_shape(right),integer_shape(mode)+[FIELD.zero]
    assert [FIELD.add(x,FIELD.scale(y,-1)) for x,y in zip(a,b)]==[FIELD.scale(x,second-first) for x in p]
    return left,right


def windows():
    L=F(312,10000)
    for x in (F(126,1000),F(142,1000)):
        assert max(L,1-7*x,F(1,2)-3*x,F(3,4)-5*x)<F(3,8)-2*x<x
        assert max(F(3,8)-2*x,1-7*x,F(3,4)-5*x)<x
    for x in (F(1147,10000),F(124,1000)):
        assert max(L,1-8*x,F(3,8)-3*x,F(1,2)-4*x)<x<F(3,8)-2*x
        assert F(3,8)-2*x-L<x
    for x in (F(1043,10000),F(111,1000)):
        assert max(L,1-9*x,F(3,4)-7*x)<F(3,8)-3*x<x
    for nu,a,b in ((8,F(1114,10000),F(1144,10000)),(9,F(1005,10000),F(1041,10000))):
        for x in (a,b):
            assert L<F(3,8)-3*x<1-nu*x<x
            assert max(1-nu*x,F(3,4)-(nu-2)*x)<x


def local_setup(d,p,q,e,r,L,H):
    R=r+L+H-1
    u=R-e*q
    assert u-L<q and q*q>d and R*8<3*d
    nu=d//q
    deleted=FOUR['separated_roots'](d,p)
    kept=sorted(set(range(1,d+1))-deleted)
    unit=pow(TRIPLE['unit_denominator'](kept,q),-1,q)
    by_class=[[] for _ in range(q)]
    for a in kept:
        by_class[a%q].append(a)
    rows,table={},{}
    for t in range(1,q):
        I=tuple((a-t)//q for a in by_class[t])
        h=nu-len(I)
        if h<2:
            continue
        phase=t*pow(q,-1,6)%6
        sigma=(-1)**len(I)*unit*TRIPLE['product_mod']((a-t for a in kept if a%q!=t),q)%q
        table[t]=(h,I,phase,sigma)
        allowed=list(range(t,u+1,q))
        if h==3:
            assert len(allowed)<=1
            rows['regular',t]=0
        for v in allowed:
            if v>=L:
                rows['residue',v]=0
    assert len(rows)<=H
    columns=[]
    for j in range(L,L+H):
        A=COEFFS(r-e*q,[0]*j+[p*p]+[0]*(L+H-1-j))
        columns.append([A[t] if kind=='residue' else sum(c*pow(t-v,-1,q) for v,c in enumerate(A)
                                                        if t!=v and c and (t-v)%q)
                        for kind,t in rows])

    def direction(rhs):
        assert set(rhs)<=set(rows)
        matrix=[list(row)+[rhs.get(key,0)] for key,row in zip(rows,zip(*columns))]
        return [0]*L+[p*p*x for x in TRIPLE['solve'](matrix,q,H)]

    def compact(poly,depth):
        return compressed(poly,depth)

    cached={}

    def compressed(poly,depth):
        power=nu-depth
        modulus=q**(power+1)
        if depth not in cached:
            cached[depth]=[(k,PARENT['SECOND']['numerator'](kept,k,q,modulus,power+1))
                           for k in range(R+1) if len(by_class[k%q])<=power]
        shifts=COEFFS(r,poly)
        out=[FIELD.zero]*(power+1)
        for k,coeffs in cached[depth]:
            out=[ADD(x,SCALE(W[k%6],shifts[k]*y,modulus),modulus) for x,y in zip(out,coeffs)]
        divisor=q**power
        assert all(a%divisor==0 for x in out for a in x)
        return [tuple(a//divisor*unit%q for a in x) for x in out]

    def shape_mod(mode,depth):
        poly=integer_shape(mode)
        if q%6!=1:
            # Evaluate the universal polynomial by conjugating w, including each shift phase.
            poly=[(a+b,-b) for a,b in poly]
        return [tuple(x%q for x in a) for a in (poly+[FIELD.zero]*nu)[:nu-depth+1]]

    def locate(mode,required_h,low):
        I,rho,_,_=mode
        return next(t for t,(h,J,phase,_) in table.items() if (h,J,phase)==(required_h,I,rho)
                    and (L<=t<=u if low else t>u))

    def raw_top(mode):
        t=locate(mode,3,True)
        return direction({('residue',t):pow(table[t][3],-1,q)})

    def clean(poly,top_axes):
        shifts=COEFFS(r,poly)
        leak={}
        for t,(h,I,rho,sigma) in table.items():
            if h==3 and t<=u:
                assert shifts[t]%q==0
                key=(I,rho,e,0)
                leak[key]=(leak.get(key,0)+shifts[t]//q*sigma)%q
        out=list(poly)
        for mode,c in leak.items():
            out=[a-q*c*b for a,b in zip(out,top_axes[mode])]
        return out

    return kept,table,u,direction,compact,shape_mod,locate,raw_top,clean


def full_head_valuator(kept,q,nu,r,R):
    """Compute valuation from the original full rational head modulo q^(7ν−13)."""
    raw=q**(7*nu)
    modulus=q**(7*nu-13)
    work=modulus*q**7
    unit=pow(TRIPLE['product_mod']((a//q if a%q==0 else a for a in kept),work),-1,work)
    last=len(kept)
    support=set(kept)
    B=[0]+[0 if s in support else TRIPLE['product_mod']((a-s for a in kept),work)
           for s in range(1,last+R+1)]
    # Coefficients of sum_{j<last} w^(2j+2) (X-1)^j, using its geometric-series identity.
    abel_weights=[]
    carry=FIELD.zero
    phase=W[(2*last+1)%6]
    signed=(-1)**last
    for i in range(last):
        coefficient=SCALE(phase,-signed,modulus)
        if i==0:
            coefficient=ADD(coefficient,W[1],modulus)
        carry=ADD(MUL(W[1],carry,modulus),coefficient,modulus)
        abel_weights.append(carry)
        signed=-signed*(last-i)//(i+1)

    # Pack integer residues in a base exceeding every coefficient of the convolution.
    stride=(2*work.bit_length()+(R+1).bit_length()+7)//8
    def pack(values):
        return int.from_bytes(b''.join(x.to_bytes(stride,'little') for x in values),'little')
    packed_B=pack(B)
    def evaluate_shifts(powers):
        for coordinate in range(2):
            rows=packed_B*pack([pair[coordinate] for pair in reversed(powers)])
            width=len(B)+len(powers)-1
            rows=rows.to_bytes(width*stride,'little')
            yield [int.from_bytes(rows[k*stride:(k+1)*stride],'little')%work
                   for k in range(len(powers),len(powers)+last)]

    @lru_cache(maxsize=None)
    def raw_jet(k):
        return PARENT['SECOND']['numerator'](kept,k,1,work,7)

    def depth(poly):
        shifts=COEFFS(r,poly)
        powers=[SCALE(W[k%6],c*unit,work) for k,c in enumerate(shifts)]
        normalized=[FIELD.zero]*7
        for k,power in enumerate(powers):
            if power==FIELD.zero:
                continue
            local=raw_jet(k)
            normalized=[ADD(a,SCALE(power,b,work),work) for a,b in zip(normalized,local)]
        assert normalized[0]==(q**nu%work,0)
        inv=[FIELD.one]
        for i in range(1,7):
            out=FIELD.zero
            for j in range(1,i+1):
                out=ADD(out,SCALE(MUL(normalized[j],inv[i-j],work),-q**(nu*(j-1)),work),work)
            inv.append(out)
        jet=[SCALE(c,q**(nu*(6-i)),work) for i,c in enumerate(inv)]
        residue=FIELD.zero
        for s,a in enumerate(zip(*evaluate_shifts(powers)),1):
            value=ADD(MUL(a,PARENT['SECOND']['evalpoly'](jet,s,work),work),(-raw,0),work)
            qpart=q if s%q==0 else 1
            assert all(x%qpart**7==0 for x in value)
            inverse=pow((s//qpart)**7,-1,modulus)
            divided=tuple(x//qpart**7*inverse%modulus for x in value)
            residue=ADD(residue,MUL(abel_weights[s-1],divided,modulus),modulus)
        head=-FIELD.trace(residue)%modulus
        return 7*nu-TRIPLE['valuation'](head,q) if head else '<=13'

    return depth


def repair_polynomials(d,p,q,e,r,L,H,scope,low=None):
    nu=d//q
    kept,table,u,direction,compact,shape_mod,locate,raw_top,clean=local_setup(d,p,q,e,r,L,H)
    actual_top=sorted({(I,rho,e,0) for t,(h,I,rho,_) in table.items() if h==3 and t<=u})
    top_axes={mode:raw_top(mode) for mode in actual_top}
    if low is None:
        low=[1]+[0]*(L-1)
    assert len(low)==L
    base=low+[0]*H
    initial_A=COEFFS(r-e*q,base)
    for mode,axis in top_axes.items():
        I,rho,_,_=mode
        initial=sum(initial_A[t]*sigma for t,(h,J,phase,sigma) in table.items()
                    if t<=u and (h,J,phase)==(3,I,rho))%q
        base=[a-initial*b for a,b in zip(base,axis)]
    assert not any(a!=FIELD.zero for a in compact(base,3))

    if scope=='7':
        modes=BASIS7
    else:
        degree=e if scope[-1]=='u' else e-1
        modes=tuple((I,rho,degree,0) for I,rho in sorted(TOP[nu]))+(EXTRA[scope],)
    axes=[]
    for mode in modes:
        if mode in top_axes:
            axes.append([q*x for x in top_axes[mode]])
            continue
        if mode==K7:
            t=locate(H7,3,True)
            rhs={('regular',t):-pow(e*table[t][3],-1,q)}
        elif mode[2]==e:
            t=locate(mode,2,True)
            rhs={('residue',t):pow(table[t][3],-1,q)}
        else:
            t=locate(mode,3,False)
            rhs={('regular',t):-pow(e*table[t][3],-1,q)}
        axes.append(clean(direction(rhs),top_axes))
    assert all(compact(axis,2)==shape_mod(mode,2) for axis,mode in zip(axes,modes))

    def project(poly):
        if scope=='7':
            return tuple(x for coefficient in poly[1:] for x in coefficient)
        return poly[1]+ABEL(poly[1:],q,1,q)

    actual_phi=compact(base,2)
    for m in range(8):
        if PARENT['PREV']['leading_head'](actual_phi,q):
            break
        base=[a+b for a,b in zip(base,axes[0])]
        actual_phi=compact(base,2)
    assert PARENT['PREV']['leading_head'](actual_phi,q)!=0
    columns=[project(compact(A,2)) for A in axes]
    rhs=project(actual_phi)
    corrections=TRIPLE['solve']([list(row)+[-b] for row,b in zip(zip(*columns),rhs)],q,len(axes))
    after=[x+sum(y*v for y,v in zip(corrections,axis)) for x,axis in zip(base,zip(*axes))]
    after_phi=compact(after,2)
    assert not any(project(after_phi))
    return kept,base,after,after_phi


def modular_example(d,p,q,e,r,L,H,scope,exact=True):
    kept,base,after,after_phi=repair_polynomials(d,p,q,e,r,L,H,scope)
    depths=[]
    if exact:
        measure=full_head_valuator(kept,q,d//q,r,r+L+H-1)
        depths=[measure(base),measure(after)]
        assert depths[0]==21 and depths[1] in (14,'<=13')
    print(scope,'q=',q,'nonzero compact after=',any(a!=FIELD.zero for a in after_phi),
          'head depths=',depths,flush=True)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--full-lower',action='store_true',
                        help='also recalculate the full heads for the larger lower-band examples')
    args=parser.parse_args()
    check_ranks()
    windows()
    modular_example(1225,613,173,2,410,38,11,'7')
    modular_example(1465,733,181,2,479,45,25,'8u')
    modular_example(4617,2309,557,3,1725,1,5,'8l',args.full_lower)
    modular_example(5877,2939,641,3,1999,183,21,'9u',False)
    modular_example(3945,1973,409,3,1472,1,6,'9l',args.full_lower)
