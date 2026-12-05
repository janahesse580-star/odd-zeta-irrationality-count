"""Fourth-layer pairing on the one growing H channel, via small packets."""

from functools import lru_cache
from math import comb, gcd
from pathlib import Path
from runpy import run_path
from sys import argv

import numpy as np

HERE = Path(__file__).resolve().parent
OLD = run_path(str(HERE / "odd-zeta-count-round42-hankel-check.py"))
THIRD, BLOCK = OLD["THIRD"], OLD["BLOCK"]
binom, mod, classify = THIRD["binom"], THIRD["MOD"], THIRD["classify"]
F, DIR, NULL = THIRD["F"], THIRD["DIR"], THIRD["NULL"]
PAS = np.array([[comb(i,j) if j<=i else 0 for j in range(5)] for i in range(5)])
INVPAS = np.array([[(-1)**(i-j)*comb(i,j) if j<=i else 0 for j in range(5)] for i in range(5)])
LINES = ([4,0,4],[4,4,4],[4,0,3,4],[2,2,0,2],[2,2,2,2],[0,4,1,4])


def field_reduce(M, Y):
    M, Y = M.copy()%5, Y.copy()%5
    pivots = []
    for j in range(M.shape[1]):
        r = len(pivots)
        candidates = np.flatnonzero(M[r:, j])
        if not candidates.size:
            continue
        k = r + candidates[0]
        M[[r,k]], Y[[r,k]] = M[[k,r]].copy(), Y[[k,r]].copy()
        d = pow(int(M[r,j]),-1,5)
        M[r], Y[r] = M[r]*d%5, Y[r]*d%5
        c = M[:,j].copy()
        c[r] = 0
        M = (M-c[:,None]*M[r])%5
        Y = (Y-c[:,None]*Y[r])%5
        pivots.append(j)
    return M, Y, pivots


@lru_cache(maxsize=512)
def small_solver(tuple_rows, width):
    M = np.array(tuple_rows,dtype=np.int64).reshape(-1,width) if width else np.zeros((len(tuple_rows),0),dtype=np.int64)
    _, transformation, pivots = field_reduce(M,np.eye(len(M),dtype=np.int64))
    return transformation,pivots


def solve(M, Y):
    transform,pivots = small_solver(tuple(map(tuple,M%5)),M.shape[1])
    rhs = transform@Y%5
    assert not np.any(rhs[len(pivots):])
    S = np.zeros((M.shape[1],Y.shape[1]), dtype=np.int64)
    S[pivots] = rhs[:len(pivots)]
    return S


def field_kernel(M):
    A, _, pivots = field_reduce(M, M[:,:0])
    rest = [i for i in range(M.shape[1]) if i not in pivots]
    K = np.eye(M.shape[1],dtype=np.int64)[:,rest]
    K[pivots] = -A[:len(pivots), rest]%5
    return K


def small_lucas(n,j):
    if n<0:
        return (-1 if j%2 else 1)*small_lucas(j-n-1,j)%5
    result = 1
    while n or j:
        result = result*PAS[n%5,j%5]%5
        n, j = n//5, j//5
    return result


def field_values(coeffs, Q):
    """Lucas evaluation of a full low-digit coefficient array."""
    A = np.zeros((Q, coeffs.shape[1]), dtype=np.int64)
    A[:len(coeffs)] = coeffs
    stride = 1
    while stride < Q:
        shape = (-1,5,stride,A.shape[1])
        A = np.einsum("ij,bjsk->bisk",PAS,A.reshape(shape)).reshape(A.shape)%5
        stride *= 5
    return A


def field_inverse(values):
    Q = len(values)
    A = values.copy()%5
    stride = 1
    while stride<Q:
        A = np.einsum("ij,bjsk->bisk",INVPAS,A.reshape(-1,5,stride,A.shape[1])).reshape(A.shape)%5
        stride *= 5
    return A


def fit(Q, need, values):
    """Periodic interpolation of an arbitrary RHS, with a rigorous degree cut."""
    if Q == 1:
        return values[:1].copy() if need[0] else values[:0].copy()
    q = Q//5
    points = [np.flatnonzero(need[u::q]) for u in range(q)]
    c = max(map(len,points))
    if c == 0:
        return values[:0].copy()
    ytop = np.zeros((q,values.shape[1]), dtype=np.int64)
    top_need = np.array([len(p)==c for p in points])
    for u in np.flatnonzero(top_need):
        p = points[u]
        ytop[u] = solve(PAS[p,:c],values[u+q*p])[-1]
    top_coeff = fit(q,top_need,ytop)
    top = field_values(top_coeff,q)
    coeffs = np.zeros(((c-1)*q+len(top_coeff),values.shape[1]), dtype=np.int64)
    coeffs[(c-1)*q:] = top_coeff
    low_values = np.zeros((q,c-1,values.shape[1]),dtype=np.int64)
    for u,p in enumerate(points):
        lower_rhs = (values[u+q*p] - PAS[p,c-1,None]*top[u])%5
        if len(p):
            low_values[u] = solve(PAS[p,:c-1],lower_rhs)
    for j in range(c-1):
        x = low_values[:,j]
        step = 1
        while step<q:
            x = np.einsum("ij,bjsk->bisk",INVPAS,x.reshape(-1,5,step,x.shape[1])).reshape(x.shape)%5
            step *= 5
        coeffs[j*q:(j+1)*q] = x
    assert np.array_equal(field_values(coeffs,Q)[need],values[need]%5)
    return coeffs


def rows_for(T, r):
    return [(z,6//gcd(r+T*z,6)) for z in range(-6,6) if (r+T*z)%6]


def localmod(T, r):
    return localmod_phase(T%6,r%6)


@lru_cache(maxsize=12)
def localmod_phase(T, r):
    row = rows_for(T,r)
    low = np.array([[binom(z,b)%5 for b in range(8)] for z,d in row])
    top = np.array([[mod(F(DIR[d][i]),5,1) for i in range(2)] + [binom(z,8)%5] for z,d in row])
    return low,top


def block_values(T, A, B, C, rhs):
    """Eight free coordinates complete the prescribed top three values."""
    U = T//5
    nc = A.shape[1]
    values = np.zeros((T,8,nc),dtype=np.int64)
    for r in range(T):
        low,top = localmod(T,r)
        values[r] = solve(low,(rhs[r]-top@np.array([A[r],B[r],C[r]]))%5)
    return np.einsum("ij,jubc->biuc",INVPAS,values.reshape(5,U,8,nc)).reshape(40,U,nc)%5


def pack_top(W):
    """Newton coefficients in top digit w, separately at every exact u."""
    return np.einsum("ij,juk->iuk",INVPAS,W.reshape(5,W.shape[0]//5,W.shape[1]))%5


@lru_cache(maxsize=None)
def packet_matrix(vmod, Vmod, axis, width, precision):
    modulus = 5**precision
    rows = [(y+5*w+25*z,d) for y in range(5) for w in range(5)
            for z,d in rows_for(25*Vmod,vmod+Vmod*(y+5*w))]
    return np.array([[mod(F(DIR[d][axis]),5,precision)*binom(j,i)%modulus
                     for i in range(width)] for j,d in rows])


def evaluate_packets(T, X, precision):
    U,V = T//5,T//25
    modulus = 5**precision
    output = np.empty((T,10,X[0].shape[-1]),dtype=np.int64)
    for v in range(V):
        indexes = [v+V*(y+5*w) for y in range(5) for w in range(5)]
        constants = np.zeros((250,X[0].shape[-1]),dtype=np.int64)
        for axis, Xaxis in enumerate(X):
            coefs = np.einsum("ij,qjc->qic",INVPAS,
                              Xaxis[:,v::V,:]).reshape(-1,Xaxis.shape[-1])%modulus
            mat = packet_matrix(v%6,V%6,axis,len(coefs),precision)
            constants += mat@coefs
        output[indexes] = (constants%modulus).reshape(25,10,-1)
    return output


@lru_cache(maxsize=None)
def low_pascal25(U, columns):
    valuation, units, inverse = BLOCK["factorial_tables"](U,25)
    row = np.arange(U)[:,None]
    col = np.arange(columns)[None,:]
    difference = row-col
    clipped = np.maximum(difference,0)
    order = np.clip(valuation[row]-valuation[col]-valuation[clipped],0,2)
    powers = np.array([1,5,0])
    f = units[row]*inverse[col]*inverse[clipped]*powers[order]%25
    return np.where(difference>=0,f,0)


def integral_lift_cut(coeff, U, width=4):
    """Choose bounded-degree lifts of the only incomplete low-digit block."""
    out = np.stack([field_values(coeff[j*U:(j+1)*U],U) for j in range(width)])
    tail = coeff[(width-1)*U:]
    out[-1] = low_pascal25(U,len(tail))@tail%25
    return out


def correct_first(T, rhs):
    U = T//5
    nc = rhs.shape[-1]
    kind = np.array([r*T%6 for r in range(T)])
    good = ~np.isin(kind,[0,1])
    on_BX = np.isin(kind,[0,1,2,5])
    A, B, C = (np.zeros((T,nc),dtype=np.int64) for _ in range(3))
    for r in np.flatnonzero(good):
        low, top = localmod(T,r)
        above = solve(np.column_stack((low,top[:,:2])),rhs[r])
        A[r],B[r] = above[-2:]
    ca,cb = fit(T,good,A),fit(T,good,B)
    A,B = field_values(ca,T),field_values(cb,T)
    for r in np.flatnonzero(~good):
        low,top = localmod(T,r)
        C[r] = solve(np.column_stack((low,top[:,2])),rhs[r]-top[:,:2]@np.array([A[r],B[r]]))[-1]
    cc = fit(T,on_BX,C)
    C = field_values(cc,T)
    lower = block_values(T,A,B,C,rhs)
    Afit,Bfit,Cfit = [integral_lift_cut(c,U) for c in (ca,cb,cc)]
    return Afit,Bfit,np.vstack((lower,Cfit))


def lambda_row(T, r):
    return lambda_phase(T%6,r%6)


@lru_cache(maxsize=4)
def lambda_phase(T,r):
    shift = int(r*T%6==1)
    return np.array([mod(NULL[z+shift],5,4) for z,d in rows_for(T,r)])


@lru_cache(maxsize=12)
def mu_phase(T,r):
    return np.array(THIRD["null1"](rows_for(T,r)))


def remove_first_bockstein(T, phases, fixed):
    U = T//5
    D = (13*(T+2)+2)//3
    a3 = 2*(D-4*T)-3*U
    nc = fixed.shape[-1]
    F_values = np.zeros((5,U,nc),dtype=np.int64)
    for u in range(U):
        bad = np.flatnonzero(phases[u]==0)
        wanted = np.array([-(lambda_row(T,u+U*w)@fixed[u+U*w]//25)%5 for w in bad])
        if (phases[u]==2).sum() == 1:
            assert not np.any(wanted)
            continue
        roots = np.flatnonzero(phases[u]!=2)
        p = np.array([np.prod([w-j for j in roots],dtype=np.int64) for w in range(5)])%5
        slope = np.array([np.prod([w-j for j in roots if j!=w],dtype=np.int64)%5 for w in bad])
        coefficient = wanted[0]*pow(int(slope[0]),-1,5)%5
        assert np.array_equal(wanted,slope[:,None]*coefficient%5)
        F_values[:,u] = p[:,None]*coefficient%5
    C = -F_values.reshape(T,nc)%5
    zeros = np.zeros((T,nc),dtype=np.int64)
    lower = block_values(T,zeros,zeros,C,np.zeros((T,10,nc),dtype=np.int64))
    top = pack_top(C)
    coeff = field_inverse(top[-2])
    # The top arrays run through w-degree four. C is cubic, so its degree-four
    # coefficient is zero, and only w-degree three has a global degree bound.
    assert not np.any(top[-1])
    assert not np.any(coeff[a3+1:])
    lifted_top = integral_lift_cut(np.vstack(
        [field_inverse(top[j]) for j in range(3)] + [coeff[:a3+1]]),U)
    tiny = np.zeros((1,U,nc),dtype=np.int64)
    return tiny,tiny,np.vstack((lower,lifted_top))


def odd_code(U, limit):
    return np.array([[(small_lucas(u,j)-small_lucas(-u,j))*3%5
                     for j in range(1,limit+1,2)] for u in range(U)])


def right_code(U, degree, zeros):
    V = U//5
    if degree>=2*V:
        code = odd_code(U,degree)
        return code@field_kernel(code[zeros])%5
    assert degree>=V
    is_zero = np.zeros(U,dtype=bool)
    is_zero[zeros] = True
    masks = is_zero.reshape(5,V)
    counts = masks.sum(axis=0)
    assert np.all((counts==1)|(counts==2))
    coarse_even = np.array([[(small_lucas(v,j)+small_lucas(-v,j))*3%5
                             for j in range(0,degree-V+1,2)] for v in range(V)])
    amplitudes = coarse_even@field_kernel(coarse_even[counts==2])%5
    roots = np.argmax(masks,axis=0)
    lift = ((np.arange(5)[:,None]-roots)[...,None]*amplitudes[None,...]).reshape(U,-1)%5
    reflection = (-np.arange(U))%U
    assert not np.any((lift+lift[reflection])%5)
    assert not np.any(lift[zeros])
    assert not np.any(field_inverse(lift)[degree+1:])
    return lift


def left_basis(U, degree, exceptional):
    """Direct periodic basis of B_degree(U)^- vanishing on exceptional."""
    V = U//5
    high, low = divmod(degree,V)
    reflection = (-np.arange(U))%U
    Eb = np.zeros(U,dtype=bool)
    Eb[exceptional] = True
    factors = np.array([[np.prod([y-r for r in np.flatnonzero(Eb[v::V])],dtype=np.int64)
                         for v in range(V)] for y in range(5)])
    counts = Eb.reshape(5,V).sum(axis=0)
    columns = []
    for v in range(1,1+(V-1)//2):
        for j in range(high-counts[v]):
            c = np.zeros(U,dtype=np.int64)
            c[v::V] = factors[:,v]*np.arange(5)**j
            columns.append((c-c[reflection])%5)
    for j in range(high-counts[0]):
        if j%2:
            c = np.zeros(U,dtype=np.int64)
            c[0::V] = factors[:,0]*np.arange(5)**j
            columns.append(c%5)
    parity = -1 if high%2==0 else 1
    for j in range(0 if parity==1 else 1,low+1,2):
        coarse = np.array([(small_lucas(v,j)+parity*small_lucas(-v,j))*3%5
                           for v in range(V)])
        lift = (factors*np.arange(5)[:,None]**(high-counts)*coarse).reshape(U)
        columns.append(3*(lift-lift[reflection])%5)
    answer = np.column_stack(columns)
    assert not np.any(answer[exceptional])
    assert not np.any((answer+answer[reflection])%5)
    assert not np.any(field_inverse(answer)[degree+1:])
    return answer


@lru_cache(maxsize=None)
def control_system(Umod, phase):
    B = [w for w in range(5) if classify(Umod,phase,w)==0]
    Y = [w for w in range(5) if classify(Umod,phase,w)==2]
    left = []
    for code in range(1,5**(len(B)+2)):
        L = [(code//5**j)%5 for j in range(len(B)+2)]
        h = THIRD["first_adjoint"](B,L[:-2])
        if any((h[w]-L[-2]-L[-1]*w)%5 for w in Y):
            continue
        if THIRD["rank"](left+[L])>len(left):
            left.append(L)
        if len(left)==len(B)+2-len(Y):
            break
    basis = np.array([[w**j*np.prod([w-y for y in Y],dtype=np.int64)%5
                       for j in range(4-len(Y))] for w in range(5)])
    G = np.array([np.prod([w-y for y in range(5) if y not in B],dtype=np.int64)%5
                  for w in range(5)]) if len(B)==2 else np.zeros(5,dtype=np.int64)
    pairing = np.array([[THIRD["dot_test"](Umod,phase,L[:-2],L[-2],L[-1],
                                          [int(x) for x in col])
                         for col in basis.T] for L in left])
    pairing_G = np.array([THIRD["dot_test"](Umod,phase,L[:-2],L[-2],L[-1],
                                           [int(x) for x in G],"G") for L in left])
    return basis, G, pairing, pairing_G, np.array([L[-1] for L in left])


def all_right_values(T, phases, skip_growth):
    U = T//5
    D = (13*(T+2)+2)//3
    a3 = 2*(D-4*T)-3*U
    support = np.flatnonzero((phases==0).sum(axis=1)==1)
    exceptional = np.flatnonzero((phases==2).sum(axis=1)==1)
    representatives = [] if skip_growth else [u for u in support if u<=(-u)%U]
    H = np.zeros((U,len(representatives)),dtype=np.int64)
    for i,u in enumerate(representatives):
        H[u,i] = H[-u,i] = 1
    C3 = right_code(U,a3,exceptional)
    G3 = right_code(U,a3,support)
    dims = (H.shape[-1],C3.shape[-1],G3.shape[-1])
    C3 = np.pad(C3,((0,0),(dims[0],dims[2])))
    G3 = np.pad(G3,((0,0),(dims[0]+dims[1],0)))
    values_C = []
    values_G = []
    for u in range(U):
        basis,g,M,gpair,omega1 = control_system(U%6,u%6)
        eta = LINES[(U*u)%6][-1]
        q = (pow(eta,-1,5)*C3[u]+G3[u])%5
        C = basis@solve(M,omega1[:,None]*q-gpair[:,None]*G3[u])%5
        if dims[0]:
            C[:,:dims[0]] += basis[:,0,None]*H[u]
        values_C.append(C%5)
        values_G.append(g[:,None]*G3[u]%5)
    C,G = [np.stack(x,axis=1).reshape(T,-1) for x in (values_C,values_G)]
    reflected = (-np.arange(T))%T
    C,G = [3*(x+x[reflected])%5 for x in (C,G)]
    Ctop,Gtop = [pack_top(x) for x in (C,G)]
    for x in (Ctop,Gtop):
        assert not np.any(x[4])
        assert not np.any(field_inverse(x[3])[a3+1:])
    lower = block_values(T,2*C+G,-C-G,C,np.zeros((T,10,C.shape[-1]),dtype=np.int64))
    Cfit,Gfit = [integral_lift_cut(
        np.vstack([field_inverse(x[j]) for j in range(3)]+[field_inverse(x[3])[:a3+1]]),U
    ) for x in (Ctop,Gtop)]
    return (2*Cfit+Gfit,-Cfit-Gfit,np.vstack((lower,Cfit))),dims


def test(T, skip_growth=False):
    U = T//5
    phases = np.array([[classify(U%6,u,w) for w in range(5)] for u in range(U)])
    X,dims = all_right_values(T,phases,skip_growth)
    initial = evaluate_packets(T,X,4)
    assert not np.any(initial%5)
    correction = correct_first(T,-initial//5%5)
    fixed = (initial + 5*evaluate_packets(T,correction,3))%625
    assert not np.any(fixed%25)
    gauge = remove_first_bockstein(T,phases,fixed)
    fixed = (fixed + 5*evaluate_packets(T,gauge,3))%625
    assert not np.any(fixed%25)
    for r in range(T):
        if r*T%6 in (0,1):
            assert not np.any(lambda_row(T,r)@fixed[r]%125)
    b = (2*U-(62 if U%6==1 else 58))//3
    exceptional = np.flatnonzero((phases==2).sum(axis=1)==1)
    vs = left_basis(U,b,exceptional)
    assert vs.shape[1] == (U-(61 if U%6==1 else 59))//6
    pair = np.zeros((vs.shape[1],sum(dims)),dtype=np.int64)
    for u in range(U):
        line = LINES[(U*u)%6]
        B = [int(w) for w in np.flatnonzero(phases[u]==0)]
        alphas = line[:-2]
        h = THIRD["first_adjoint"](B,alphas)
        for w in range(5):
            r = u+U*w
            if phases[u,w]==0:
                row = lambda_row(T,r)
                vr = vs[u]*alphas[B.index(w)]%5
                pair += vr[:,None]*(row@fixed[r])
            if phases[u,w]!=2:
                row = mu_phase(T%6,r%6)
                vr = vs[u]*(h[w]-line[-2]-w*line[-1])%5
                pair -= 5*vr[:,None]*(row@fixed[r])
    pair %= 625
    assert not np.any(pair%125)
    rank = len(field_reduce(pair//125,pair[:,:0])[2])
    ranks = []
    start = 0
    for length in dims:
        ranks.append(len(field_reduce(pair[:,start:start+length]//125,pair[:,:0])[2]))
        start += length
    expected = {625:[0,8,0],3125:[0,10,0],15625:[0,9,0]}
    if T in expected:
        assert ranks == expected[T]
        assert rank == sum(ranks)
    print(f"T={T}: pairing shape {pair.shape}, components {dims}, ranks {ranks}, joint rank {rank}",flush=True)


if __name__ == "__main__":
    test(int(argv[1]) if len(argv)>1 else 625,"--controls" in argv)
