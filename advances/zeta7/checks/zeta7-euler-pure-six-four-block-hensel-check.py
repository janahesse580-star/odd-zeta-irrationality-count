"""Exact Hermite directions and a complete four-block q-adic lift."""

from pathlib import Path
from runpy import run_path


second = run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-second-digit-check.py')))
triple, base, field, phases = (second[k] for k in ('triple', 'base', 'field', 'w6'))
add, scale, mul, abel, compact = (second[k] for k in ('add', 'scale', 'multiply', 'abel', 'compact'))


def four_block_data(d, p, q, r, L, H):
    R = r+L+H-1
    u, l = R-q, r-q
    deleted = {j for b in base['primes_through'](d) if 8*b>3*d and b!=p
               for j in range(b,d+1,b)}
    deleted -= {j for j in deleted if j<p and j+p in deleted}
    kept = sorted(set(range(1,d+1))-deleted)
    unit = pow(triple['unit_denominator'](kept,q),-1,q)
    low2, low3, high2 = [], [], []
    sigma = {}
    for t in range(1,q):
        levels = tuple((j-t)//q for j in kept if j%q==t)
        assert len(levels)>=2
        if len(levels)==2:
            sigma[t] = unit*triple['product_mod']((j-t for j in kept if j%q!=t),q)%q
            if t<=u:
                assert levels==(0,1) and t%6==(-q)%6
                low2.append(t)
            else:
                assert levels in ((0,1),(0,2)) and t%6==(-q*levels[1])%6
                high2.append((t,levels[1]))
        if len(levels)==3 and t<=u:
            sigma[t] = -unit*triple['product_mod']((j-t for j in kept if j%q!=t),q)%q
            low3.append(t)
    residue_nodes=[t for t in low2+low3 if t>=L]
    columns = []
    for j in range(L,L+H):
        a = triple['coeffs'](l,[0]*j+[p*p])

        def residue(t):
            return a[t] if t<len(a) else 0

        def regular(t):
            return sum(c*pow(t-v,-1,q) for v,c in enumerate(a) if v!=t)%q

        columns.append([residue(t) for t in residue_nodes]
                       +[regular(t) for t in low2]
                       +[regular(t) for t,_ in high2])
    return deleted, kept, sigma, low2, high2, residue_nodes, columns


def main():
    d,p,q,r,L,H=325,163,79,94,8,19
    deleted,kept,sigma,low2,high2,residue_nodes,columns=four_block_data(d,p,q,r,L,H)
    assert low2==[41] and high2==[(65,1),(70,2)]
    assert 34 in residue_nodes and [j for j in kept if j%q==34]==[34,113,192]
    assert len(columns[0])==H
    seed=[1]+[0]*(L+H-1)
    low=triple['coeffs'](r-q,seed)
    a=low[41]*sigma[41]%q
    # Choose a single direction of first-digit Y=1 using the residue row.
    j=next(i for i,col in enumerate(columns) if col[0])
    first=columns[j][0]*sigma[41]%q
    y_direction=[0]*(L+H)
    y_direction[L+j]=p*p*pow(first,-1,q)
    seed=[x-a*y for x,y in zip(seed,y_direction)]

    w_inverse=second['reduce'](phases[-q%6],q)
    w_inverse2=second['reduce'](phases[-2*q%6],q)
    H1=[field.zero,scale(add(field.one,w_inverse,q),-1,q),w_inverse2]
    H2=[field.zero,scale(w_inverse,-1,q),w_inverse]
    P=[field.zero,(2,0),(-3,0),(1,0)]
    shifted_P=[field.zero,(-1,0),field.zero,(1,0)]
    w=second['reduce'](phases[q%6],q)
    G=[mul(w_inverse2,add(x,scale(mul(w,y,q),-1,q),q),q) for x,y in zip(P,shifted_P)]
    compact_target=[add(y,z,q) for y,z in zip(H2+[field.zero],G)]
    shape1=[q*x for x in y_direction]
    got=compact(triple['coeffs'](r,shape1),kept,q)
    assert got==[second['reduce'](x,q) for x in H1+[field.zero]], (got,H1)

    def shape(rhs, requested_h1):
        rows=[list(row)+[b] for row,b in zip(zip(*columns),rhs)]
        U=[0]*L+[p*p*x for x in triple['solve'](rows,q,H)]
        shifts=triple['coeffs'](r,U)
        assert shifts[41]%q==0
        low_leak=shifts[41]//q*sigma[41]%q
        U=[x+(requested_h1-low_leak)*y for x,y in zip(U,shape1)]
        return U

    rhs=[0]*H
    rhs[len(residue_nodes)]=-pow(sigma[41],-1,q)%q
    shape2=shape(rhs,1)
    rhs=[0]*H
    rhs[residue_nodes.index(34)]=pow(sigma[34],-1,q)
    shape3=shape(rhs,0)
    assert compact(triple['coeffs'](r,shape2),kept,q)==H2+[field.zero]
    assert compact(triple['coeffs'](r,shape3),kept,q)==G
    shapeT=[y+z for y,z in zip(shape2,shape3)]
    assert compact(triple['coeffs'](r,shapeT),kept,q)==compact_target
    assert abel(compact_target[1:],q,1,q)==field.zero

    assert abel(H1[1:],q,1,q)==w_inverse
    phi0=compact(triple['coeffs'](r,seed),kept,q)
    assert phi0[0]==field.zero

    def curve(S,T):
        phi=[add(x,add(scale(y,S,q),scale(z,T,q),q),q)
             for x,y,z in zip(phi0,H1+[field.zero],compact_target)]
        factor=middle_power(phi[1],6,q)
        return -field.trace(mul(factor,abel(phi[1:],q,1,q),q))%q

    point=None
    for S in range(q):
        for T in range(q):
            if curve(S,T):
                continue
            # Differentiate the defining product as a polynomial, not by finite difference.
            phi1=add(phi0[1],add(scale(H1[1],S,q),scale(compact_target[1],T,q),q),q)
            A=add(abel(phi0[1:],q,1,q),scale(w_inverse,S,q),q)
            v5, v6=middle_power(phi1,5,q),middle_power(phi1,6,q)
            first_term=scale(mul(mul(v5,H1[1],q),A,q),6,q)
            gS=-field.trace(add(first_term,mul(v6,w_inverse,q),q))%q
            gT=-6*field.trace(mul(mul(v5,compact_target[1],q),A,q))%q
            if gS or gT:
                point=S,T,gS,gT
                break
        if point:
            break
    assert point is not None
    S,T,gS,gT=point

    def actual(coefficients):
        for c in coefficients[L:]:
            assert c%(p*p)==0
        return base['exact_head'](d,r,field,deleted,triple['coeffs'](r,coefficients))

    start=actual(seed)
    assert triple['valuation'](start,q)==-14
    assert base['residue'](q**14*start,q)==curve(0,0)

    def at(S,T):
        return actual([u+S*x+T*y for u,x,y in zip(seed,shape1,shapeT)])

    value=at(S,T)
    assert triple['valuation'](value,q)>=-13
    depths=[triple['valuation'](value,q)]
    print(f'q={q}, Hermite rows={H}, smooth root={point}, starting depth=-14, first lift={depths[0]}',flush=True)
    for i in range(1,14):
        residual=base['residue'](q**(14-i)*value,q)
        step=-residual*pow(gS or gT,-1,q)%q
        if gS:
            S+=q**i*step
        else:
            T+=q**i*step
        value=at(S,T)
        depth=triple['valuation'](value,q)
        assert depth>=i-13
        depths.append(depth)
    print('Four-block exact Hensel valuations:',depths,flush=True)


def middle_power(a,n,q):
    return triple['middle']['cyclopower'](a,n,q)


if __name__=='__main__':
    main()
