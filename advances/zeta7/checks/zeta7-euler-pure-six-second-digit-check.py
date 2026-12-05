"""Exact scalar curve and a finite second-digit high-block repair."""

from pathlib import Path
from runpy import run_path


high=run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-high-block-check.py')))
triple=high['triple']
middle=triple['middle']
base=triple['base']
field=triple['field']
w6=triple['roots_of_unity']


def reduce(value,modulus):
    return tuple(x%modulus for x in value)


def add(a,b,modulus):
    return reduce(field.add(a,b),modulus)


def scale(a,b,modulus):
    return reduce(field.scale(a,b),modulus)


def multiply(a,b,modulus):
    return reduce(field.multiply(a,b),modulus)


def mulpoly(a,b,modulus):
    values=[field.zero]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            values[i+j]=add(values[i+j],multiply(x,y,modulus),modulus)
    return values


def evalpoly(a,z,modulus):
    value=field.zero
    for c in reversed(a):
        value=add(c,scale(value,z,modulus),modulus)
    return value


def abel(poly,q,start,modulus):
    # Newton expansion around z=start. 1-w=w^{-1}.
    row=[evalpoly(poly,k,modulus) for k in range(start,start+len(poly))]
    result=field.zero
    for j in range(len(row)):
        weight=w6[((2*j+1+start)*q)%6]
        result=add(result,multiply(row[0],weight,modulus),modulus)
        row=[add(y,scale(x,-1,modulus),modulus) for x,y in zip(row,row[1:])]
    return result


def numerator(kept,k,q,modulus,length):
    values=[1]+[0]*(length-1)
    for j in kept:
        for i in range(length-1,0,-1):
            values[i]=((j-k)*values[i]-q*values[i-1])%modulus
        values[0]=(j-k)*values[0]%modulus
    return values


def compact(shifts,kept,q):
    modulus=q**4
    common_unit=pow(triple['unit_denominator'](kept,q),-1,q)
    values=[field.zero]*4
    for k,c in enumerate(shifts):
        term=numerator(kept,k,q,modulus,4)
        for j,value in enumerate(term):
            values[j]=add(values[j],scale(w6[k%6],c*value,modulus),modulus)
    assert all(x%(q**3)==0 for coeff in values for x in coeff)
    return [tuple((x//q**3)*common_unit%q for x in coeff) for coeff in values]


def unit_scalar(shifts,kept,q):
    modulus=q*q
    common_unit=pow(prod_unit_mod(kept,q,modulus),-1,modulus)
    scaled=[]
    for k in range(q+len(shifts)-1):
        term=numerator(kept,k,q,q**3,3)
        assert all(x%q==0 for x in term)
        scaled.append([(x//q)*common_unit%modulus for x in term])
    result=field.zero
    for b in range(1,q):
        value=[field.zero]*3
        for k,c in enumerate(shifts):
            for j,coeff in enumerate(scaled[b+k]):
                value[j]=add(value[j],scale(w6[k%6],c*coeff,modulus),modulus)
        b_inverse=pow(b,-1,modulus)
        value=mulpoly(value,[(b_inverse,0),(-q*b_inverse*b_inverse,0)],modulus)
        result=add(result,multiply(w6[b%6],abel(value,q,0,modulus),modulus),modulus)
    assert all(x%q==0 for x in result)
    return tuple(x//q for x in result)


def prod_unit_mod(kept,q,modulus):
    return triple['product_mod']((j//q if j%q==0 else j for j in kept),modulus)


def inverse_jet(phi,q):
    assert phi[0]==field.one
    j=[field.one]
    for k in range(1,7):
        value=field.zero
        for i in range(1,min(k+1,len(phi))):
            value=add(value,scale(multiply(phi[i],j[k-i],q),-1,q),q)
        j.append(value)
    return j


def polynomial_value(phi0,M,q,s,t,derivative=False):
    w_inverse=w6[-q%6]
    b1=add((s-t,0),scale(w_inverse,-t,q),q)
    b2=scale(w6[-2*q%6],t,q)
    phi=list(phi0)
    phi[1]=add(phi[1],b1,q)
    phi[2]=add(phi[2],b2,q)
    j=inverse_jet(phi,q)
    product=mulpoly(phi,j,q)
    assert product[:7]==[field.one]+[field.zero]*6
    value=add(abel(product[7:],q,1,q),multiply(j[6],M,q),q)
    if not derivative:
        return -field.trace(value)%q
    gradient=[]
    for h in ([field.zero,field.one],
              [field.zero,scale(add(field.one,w_inverse,q),-1,q),w6[-2*q%6]]):
        dj=[scale(x,-1,q) for x in mulpoly(mulpoly(j,j,q),h,q)[:7]]
        left=mulpoly(phi,dj,q)
        right=mulpoly(j,h,q)
        feedback=[add(x,y,q) for x,y in zip(left,right+[field.zero]*(len(left)-len(right)))]
        assert not any(x!=field.zero for x in feedback[:7])
        result=add(abel(feedback[7:],q,1,q),multiply(dj[6],M,q),q)
        gradient.append(-field.trace(result)%q)
    return -field.trace(value)%q,gradient


def main():
    d,r,p,a,q,L,H=233,70,79,78,67,3,2
    _,deleted,kept=high['data'](d,p,a)
    R=r+L+H-1
    local,T,V=high['column_form'](d,r,q,R,L,kept,deleted)
    assert T and any(v>=L for v in V)
    seed=[1,3,2,0,0]
    _,_,start=triple['triple_formula'](d,r,a,q,seed,kept,deleted)
    rows=[[col[i]*p*p for col in local]+[-start[i]] for i in range(2)]
    for j,x in enumerate(triple['solve'](rows,q,H),L):
        seed[j]=p*p*x
    shifts=triple['coeffs'](r,seed)
    _,_,xy=triple['triple_formula'](d,r,a,q,seed,kept,deleted)
    assert xy==(0,0)
    phi=compact(shifts,kept,q)
    M=unit_scalar(shifts,kept,q)
    rational=base['exact_head'](d,r,field,deleted,shifts)
    assert triple['valuation'](rational,q)==-7
    assert base['residue'](q**7*rational,q)==polynomial_value(phi,M,q,0,0)
    for s,t in ((1,0),(0,1),(1,1),(2,9)):
        row=[polynomial_value(phi,M,q,k*s,k*t) for k in range(8)]
        for _ in range(7):
            row=[(y-x)%q for x,y in zip(row,row[1:])]
        b1=add((s-t,0),scale(w6[-q%6],-t,q),q)
        expected=(t-s)*field.trace(multiply(w6[2*q%6],middle['cyclopower'](b1,6,q),q))%q
        assert row[0]*pow(5040,-1,q)%q==expected

    point=None
    for s in range(q):
        for t in range(q):
            if polynomial_value(phi,M,q,s,t)==0:
                value,grad=polynomial_value(phi,M,q,s,t,True)
                assert value==0
                if any(grad):
                    point=s,t,grad
                    break
        if point:
            break
    assert point is not None
    s,t,gradient=point
    shapes=[]
    for axis in range(2):
        rows=[[col[i]*p*p for col in local]+[int(i==axis)] for i in range(2)]
        shapes.append(triple['solve'](rows,q,H))

    def actual(s,t):
        updated=list(seed)
        for j,(x,y) in enumerate(zip(*shapes),L):
            updated[j]+=p*p*q*(x*s+y*t)
        assert all(x%(p*p)==0 for x in updated[L:])
        return base['exact_head'](d,r,field,deleted,triple['coeffs'](r,updated))

    final=actual(s,t)
    assert triple['valuation'](final,q)>=-6
    print('q=',q,'smooth point',point,'starting depth',triple['valuation'](rational,q),
          'second-digit depth',triple['valuation'](final,q),flush=True)
    depths=[triple['valuation'](final,q)]
    for digit in range(1,7):
        residual=base['residue'](q**(7-digit)*final,q)
        axis=0 if gradient[0] else 1
        correction=-residual*pow(gradient[axis],-1,q)%q
        if axis==0:
            s+=q**digit*correction
        else:
            t+=q**digit*correction
        final=actual(s,t)
        assert triple['valuation'](final,q)>=digit-6
        depths.append(triple['valuation'](final,q))
    print('full Hensel depth sequence:',depths,flush=True)


if __name__=='__main__':
    main()
