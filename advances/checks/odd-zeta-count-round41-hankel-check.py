"""Exact local third-Bockstein calculations in the balanced p=5 family."""

from fractions import Fraction as F
from math import gcd, prod
from pathlib import Path
from runpy import run_path


OLD=run_path(str(Path(__file__).with_name("odd-zeta-count-round40-hankel-check.py")))
binom=OLD["binom"]
MOD=OLD["MOD"]
NULL=OLD["local_null"]()
DIR=OLD["CRT_coefficients"]()


def solve(matrix, target):
    """One solution over F5; inputs may be rectangular."""
    if not matrix:
        return []
    A=[[*(v%5 for v in line),b%5] for line,b in zip(matrix,target)]
    n=len(A[0])-1
    pivots=[]
    for j in range(n):
        r=len(pivots)
        found=next((i for i in range(r,len(A)) if A[i][j]),None)
        if found is None:
            continue
        A[r],A[found]=A[found],A[r]
        A[r]=[x*pow(A[r][j],-1,5)%5 for x in A[r]]
        for k in range(len(A)):
            if k!=r and A[k][j]:
                A[k]=[(a-A[k][j]*b)%5 for a,b in zip(A[k],A[r])]
        pivots.append(j)
    assert not any(any(row) for row in A[len(pivots):])
    result=[0]*n
    for i,j in enumerate(pivots):
        result[j]=A[i][-1]
    return result


def rank(matrix):
    return sum(e==0 for e in OLD["SMITH"](matrix,5,1)) if matrix else 0


def differences(values):
    values=list(values)
    out=[]
    while values:
        out.append(values[0]%5)
        values=[y-x for x,y in zip(values,values[1:])]
    return out


def bdot(row,values,modulus):
    return sum(a*b for a,b in zip(row,values))%modulus


def classify(Umod,u,w):
    # r=u+Uw and T=5U.
    s=(u+Umod*w)*(5*Umod)%6
    return 0 if s in (0,1) else 1 if s in (2,5) else 2


def local_rows(Umod,u,w):
    return [(z,6//gcd(u+Umod*(w+5*z),6)) for z in range(-6,6)
            if (u+Umod*(w+5*z))%6]


def null1(rows):
    bulk=[[binom(z,b) for z,d in rows] for b in range(8)]
    systems=bulk+[[MOD(F(DIR[d][i]),5,2) for z,d in rows] for i in range(2)]
    systems.append([binom(z,8) for z,d in rows])
    vec=solve(systems,[0]*8+[1,1,-1])
    correction=solve(bulk,[(-sum(a*b for a,b in zip(row,vec))//5)%5 for row in bulk])
    lift=[x+5*y for x,y in zip(vec,correction)]
    assert all(bdot(row,lift,25)==0 for row in bulk)
    assert [bdot(row,lift,5) for row in systems[8:]]==[1,1,4]
    return lift


def response(Umod,u,f,mode="C"):
    types=[classify(Umod,u,w) for w in range(5)]
    low=differences(f[:4])
    assert sum(low[j]*binom(4,j) for j in range(4))%5==f[4]%5
    blocks=[local_rows(Umod,u,w) for w in range(5)]
    coef_weights=(2,-1,1) if mode=="C" else (1,-1,0)
    lower=[]
    for w,rows in enumerate(blocks):
        lower.append(solve([[binom(z,b) for b in range(8)] for z,d in rows],
                           [-(MOD(F(coef_weights[0]*DIR[d][0]+coef_weights[1]*DIR[d][1]),5,1)
                              +coef_weights[2]*binom(z,8))*f[w]
                            for z,d in rows]))
    coefficients=[differences(row) for row in zip(*lower)]+[[coef_weights[2]*v for v in low]]
    phi,psi={},{}
    for w,rows in enumerate(blocks):
        values=[]
        for z,d in rows:
            j=w+5*z
            fval=bdot(low,[binom(j,a) for a in range(4)],125)
            cval=sum(c*binom(j,i+5*b) for b,line in enumerate(coefficients)
                      for i,c in enumerate(line))
            g=MOD(F(coef_weights[0]*DIR[d][0]+coef_weights[1]*DIR[d][1]),5,3)
            values.append((g*fval+cval)%125)
        assert all(v%5==0 for v in values)
        if types[w]==0:
            shift=0 if (u+Umod*w)%6==0 else 1
            row_weights=[MOD(NULL[z+shift],5,3) for z,d in rows]
            val=bdot(row_weights,values,125)
            assert val%25==0
            phi[w]=val//25
        if types[w]!=2:
            val=bdot(null1(rows),values,25)
            assert val%5==0
            psi[w]=val//5
    return phi,psi


def first_adjoint(bad,alpha):
    return [sum(x*pow((v-w)%5,-1,5) for v,x in zip(bad,alpha)
                if v!=w)%5 for w in range(5)]


def dot_test(Umod,u,alpha,omega0,omega1,f,mode="C"):
    B=[w for w in range(5) if classify(Umod,u,w)==0]
    Y=[w for w in range(5) if classify(Umod,u,w)==2]
    h=first_adjoint(B,alpha)
    assert all((h[w]-omega0-omega1*w)%5==0 for w in Y)
    phi,psi=response(Umod,u,f,mode)
    return (sum(t*phi[w] for w,t in zip(B,alpha))
            -sum((h[w]-omega0-omega1*w)*v for w,v in psi.items()))%5


def table():
    expected=[
        ([[0,4]], [4,0,4], None),
        ([[0,4]], [4,4,4], None),
        ([[2,3],[1,3]], [4,0,3,4], 4),
        ([[3,0,1],[3,3,1],[2,0,2]], [2,2,0,2], 2),
        ([[3,2,4],[3,0,3],[4,3,1]], [2,2,2,2], 2),
        ([[2,0],[2,4]], [0,4,1,4], 4),
    ]
    for Umod in (1,5):
        lines=[]
        for u in range(6):
            B=[w for w in range(5) if classify(Umod,u,w)==0]
            Y=[w for w in range(5) if classify(Umod,u,w)==2]
            constraints=[[*(pow((v-w)%5,-1,5) if w!=v else 0 for v in B),-1,-w]
                         for w in Y]
            dleft=len(B)+2-len(Y)
            space=[]
            for code in range(1,5**(len(B)+2)):
                L=[(code//5**j)%5 for j in range(len(B)+2)]
                if any(bdot(L,line,5) for line in constraints):
                    continue
                if rank(space+[L])>len(space):
                    space.append(L)
                    if len(space)==dleft:
                        break
            polynomials=[]
            for j in range(4-len(Y)):
                polynomials.append([w**j*prod(w-y for y in Y)%5 for w in range(5)])
            matrix=[[dot_test(Umod,u,L[:-2],L[-2],L[-1],f)
                     for f in polynomials] for L in space]
            out=[w for w in range(5) if w not in B]
            relation=solve([list(column) for column in zip(*matrix)],[0]*(len(matrix[0])-1)+[1])
            line=[sum(c*L[i] for c,L in zip(relation,space))%5 for i in range(len(space[0]))]
            gx=None
            if len(out)==3:
                gx=dot_test(Umod,u,line[:-2],line[-2],line[-1],
                            [prod(w-r for r in out)%5 for w in range(5)],"G")
            assert (matrix,line,gx)==expected[(Umod*u)%6]
            assert rank([row[:-1] for row in matrix])==len(space)-1
            if gx is not None:
                assert gx==line[-1]
            lines.append(line)
            print(Umod,u, ''.join("BXY"[classify(Umod,u,w)] for w in range(5)),
                  "B2=",matrix,"eta",line[-1],"G",gx)
        for u,line in enumerate(lines):
            reflected=lines[(Umod-u)%6]
            reflected_at_minus_one=[-v%5 for v in reflected]
            parity_transform=[*(-v%5 for v in line[-3::-1]),
                              (line[-2]+4*line[-1])%5,-line[-1]%5]
            assert reflected_at_minus_one==parity_transform


def profile_consequences():
    for k,expected in [(4,(104,95,11)),(5,(520,510,94)),(6,(2604,2595,511))]:
        T=5**k
        U=T//5
        D=(13*(T+2)+2)//3
        a=2*(D-4*T)
        b1=4*U-a-2
        bad_phase_count=sum(1 for u in range(U) if (U*u)%6 in (3,4))
        n1=(T-(5 if k%2 else 1))//6
        profile=(n1,n1-(10 if k%2 else 9),(b1-bad_phase_count)//2)
        assert profile==expected
        print(f"T={T}: theorem predicts {profile}")


if __name__=="__main__":
    table()
    profile_consequences()
