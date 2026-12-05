"""Find exact finite noncommuting selectors in compact Farey root grids."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, gcd


def vp(value,p):
    x=F(value)
    assert x
    n,d=abs(x.numerator),x.denominator
    e=0
    while n%p==0:
        n//=p
        e+=1
    while d%p==0:
        d//=p
        e-=1
    return e


def reduce(value,p):
    x=F(value)
    return x.numerator*pow(x.denominator,-1,p)%p


def saturated_nullspace(rows,p):
    data=[list(map(F,row)) for row in rows]
    n=len(data[0])
    pivots=[]
    for i,row in enumerate(data):
        _,j,k=min((vp(data[j][k],p),j,k)
                  for j in range(i,len(data))
                  for k in range(n) if k not in pivots and data[j][k])
        data[i],data[j]=data[j],data[i]
        row=data[i]
        pivot=row[k]
        row[:]=[x/pivot for x in row]
        for e,other in enumerate(data):
            if e!=i:
                factor=other[k]
                other[:]=[x-factor*y for x,y in zip(other,row)]
        pivots.append(k)
    free=[j for j in range(n) if j not in pivots]
    basis=[tuple(F(i==j) if i in free else -data[pivots.index(i)][j] for j in free)
           for i in range(n)]
    assert all(gcd(x.denominator,p)==1 for row in basis for x in row)
    assert all(not sum(row[i]*basis[i][j] for i in range(n))
               for row in rows for j in range(len(free)))
    return basis


def binomial_mod(x,n,p):
    product=1
    while n:
        a,b=x%p,n%p
        if a<b:
            return 0
        product=product*comb(a,b)%p
        x,n=x//p,n//p
    return product


def basis_values(x,D,p):
    mod=p
    while mod<=2*D:
        mod*=p
    z=reduce(x,mod)
    return [(binomial_mod(z,2*j,p)+binomial_mod(-z%mod,2*j,p))
            *pow(2,-1,p)%p for j in range(D+1)]


def rank_mod(rows,p):
    pivots={}
    for row in rows:
        row=list(row)
        for i,x in enumerate(row):
            if x:
                if i not in pivots:
                    inverse=pow(x,-1,p)
                    pivots[i]=[v*inverse%p for v in row[i:]]
                    break
                tail=pivots[i]
                row[i:]=[(a-x*b)%p for a,b in zip(row[i:],tail)]
    return len(pivots)


@lru_cache(None)
def scales_at(B,cap):
    return tuple(d for d in range(2,B+1) if not cap or
                 d*(F(1,2) if d%2==0 else 1)*(F(2,3) if d%3==0 else 1)
                  *(F(4,5) if d%5==0 else 1)*(F(6,7) if d%7==0 else 1)
                  *(F(10,11) if d%11==0 else 1)*(F(12,13) if d%13==0 else 1)
                  <=F(43,100)*B)


@lru_cache(None)
def directions(scales,p,u):
    indices=range(3,3+2*(len(scales)-u),2)
    basis=saturated_nullspace([[m**i-1 for m in scales] for i in indices],p)
    rosters={}
    largest=0
    for d in scales:
        direction=tuple(sum(basis[i][j] for i,m in enumerate(scales) if m%d==0)
                        for j in range(u))
        if not any(direction):
            return None
        valuation=min(vp(t,p) for t in direction if t)
        largest=max(largest,valuation)
        rosters[d]=tuple(reduce(t/p**valuation,p) for t in direction)
    return rosters,largest


def projective_points(p,u):
    for i in range(u):
        for tail in product(range(p),repeat=u-i-1):
            yield (0,)*i+(1,)+tail


def own_frame(rosters,own,p,u):
    rows=[list(rosters[d])+[int(i==j) for j in range(len(own))]
          for i,d in enumerate(own)]
    pivots=[]
    for i in range(len(rows)):
        hits=[(j,k) for j in range(i,len(rows)) for k in range(u)
              if k not in pivots and rows[j][k]]
        if not hits:
            return None
        j,k=min(hits,key=lambda pair:(pair[1],pair[0]))
        rows[i],rows[j]=rows[j],rows[i]
        inverse=pow(rows[i][k],-1,p)
        rows[i]=[x*inverse%p for x in rows[i]]
        for index,row in enumerate(rows):
            if index!=i:
                a=row[k]
                rows[index]=[(x-a*y)%p for x,y in zip(row,rows[i])]
        pivots.append(k)
    free=[j for j in range(u) if j not in pivots]
    transformed={}
    for d,g in rosters.items():
        first=[sum(g[j]*row[u+k] for j,row in zip(pivots,rows))%p
               for k in range(len(own))]
        last=[(g[k]-sum(g[j]*row[k] for j,row in zip(pivots,rows)))%p for k in free]
        transformed[d]=tuple(first+last)
    assert all(transformed[d]==tuple(int(i==j) for j in range(u))
               for i,d in enumerate(own))
    return transformed


def one_case(B,T,p,cap,u,preserve=False):
    scales=scales_at(B,cap)
    if len(scales)<=u or all(d%p for d in scales):
        return None
    result=directions(scales,p,u)
    if result is None:
        return None
    rosters,largest=result
    extra=[0]*u
    if preserve:
        own=[d for d in scales if d%p==0]
        if len(own)>=u:
            return None
        rosters=own_frame(rosters,own,p,u)
        if rosters is None:
            return None
        for i,d in enumerate(own):
            extra[i]=T*sum(gcd(j,d)==1 for j in range(1,d+1))
    points={d:[F(a,d) for a in range(1,T*d+1) if gcd(a,d)==1]
            for d in scales if d%p}
    nodes=[(x,rosters[d]) for d,group in points.items() for x in group]
    label=[int(reduce(x*x,p)==1) for x,_ in nodes]
    if not any(label):
        return None
    D=(len(nodes)+sum(extra)+u-1)//u-1
    weights=[]
    for d,group in points.items():
        one=sum(reduce(x*x,p)==1 for x in group)
        weights.append((rosters[d],len(group)-one,one))
    minimum=len(nodes)
    for v in projective_points(p,u):
        zero=one=0
        for direction,zero_count,one_count in weights:
            if sum(a*b for a,b in zip(v,direction))%p:
                zero+=zero_count
                one+=one_count
        if not one or zero<=D:
            return None
        minimum=min(minimum,zero)
    for degree in range(D,min(D+9,minimum)):
        entries=[]
        for x,g in nodes:
            values=basis_values(x,degree,p)
            entries.append([a*b%p for i,a in enumerate(g)
                            for b in values[:max(0,degree+1-extra[i])]])
        if rank_mod(entries,p)!=len(nodes):
            continue
        zeroes=[x*x for (x,_),bit in zip(nodes,label) if not bit]
        assert len(zeroes)==len(set(zeroes))
        den=max(sum(vp(y-z,p) for z in zeroes if z!=y) for y in zeroes)
        P=den+largest+1
        return (len(scales),len(nodes),degree,minimum,P,largest,sum(extra))
    return None


def lift_case(B,T,p,cap,u,D):
    scales=scales_at(B,cap)
    compact=[d for d in scales if d%p]
    own=[d for d in scales if not d%p]
    rosters,_=directions(scales,p,u)
    rosters=own_frame(rosters,own,p,u)
    if rosters is None:
        return False,0
    phi={d:sum(gcd(j,d)==1 for j in range(1,d+1)) for d in scales}
    drops=[T*phi[d] for d in own]+[0]*(u-len(own))
    if any(D<s for s in drops):
        return False,0
    minimum=min(sum(phi[d] for d in compact if sum(a*b for a,b in zip(v,rosters[d]))%p)
                for v in projective_points(p,u))
    if T*minimum*(1-F(2,p))<=D+F(1,2):
        return False,0
    cuts=sorted({F(0),F(1,2),*(F(j,d) for d in compact for j in range(1,(d+1)//2)
                               if gcd(j,d)==1)})
    modulus=p
    while modulus<=2*D:
        modulus*=p
    for index,(left,right) in enumerate(zip(cuts,cuts[1:])):
        c=(left+right)/2
        rows=[]
        for d in compact:
            start=(-T-c)*d
            stop=(T-c)*d
            for i in range(start.numerator//start.denominator+1,stop.numerator//stop.denominator+1):
                if gcd(i,d)!=1:
                    continue
                t=reduce(F(i,d),modulus)
                values=[binomial_mod(t,j,p) for j in range(2*D+1)]
                rows.append([g*x%p for k,g in enumerate(rosters[d])
                             for x in values[:2*(D-drops[k])+1]])
        if rank_mod(rows,p)!=len(rows):
            return False,index
    return True,len(cuts)-1


def main():
    cases=[((11,2,11,False,4),(10,62,22,23,17,0,20)),
           ((12,1,11,False,4),(11,35,11,12,9,0,10)),
           ((12,2,11,False,4),(11,70,23,26,18,0,20)),
           ((13,1,13,False,4),(12,45,15,18,11,0,12))]
    for args,expected in cases:
        certificate=one_case(*args,preserve=True)
        assert certificate==expected,(args,certificate,expected)
        print("Own-preserving",args,certificate)
    assert lift_case(13,1,13,False,4,16)==(True,23)
    scales=tuple(range(2,14))
    rosters,loss=directions(scales,13,4)
    rosters=own_frame(rosters,[13],13,4)
    vectors=list(projective_points(13,4))
    assert len(vectors)==2380 and loss==0
    weights={d:sum(gcd(j,d)==1 for j in range(1,d+1)) for d in scales[:-1]}
    minimum=min(sum(weights[d] for d in weights
                    if sum(a*b for a,b in zip(v,rosters[d]))%13) for v in vectors)
    assert minimum==21
    print("Infinite-window base",23,"patterns",len(vectors),"vectors",minimum,"minimum weight")


if __name__=="__main__":
    main()
