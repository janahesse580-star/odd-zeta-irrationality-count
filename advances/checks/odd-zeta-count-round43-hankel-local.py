"""Test whether the H channel admits a wholly local fourth-layer certificate."""
from pathlib import Path
from runpy import run_path

import numpy as np

P = run_path(str(Path(__file__).with_name("odd-zeta-count-round43-hankel-check.py")))
THIRD = P["THIRD"]
classify, localmod, solve = P["classify"], P["localmod"], P["solve"]
packet, IP, PAS = P["packet_matrix"], P["INVPAS"], P["PAS"]


def evaluate(v, V, X, precision):
    n = X[0].shape[-1]
    out = np.zeros((250,n),dtype=np.int64)
    for axis, a in enumerate(X):
        coeff = np.einsum("ij,qjc->qic",IP,a).reshape(-1,n)%5**precision
        out += packet(v,V,axis,len(coeff),precision)@coeff
    return out.reshape(5,5,10,n)%5**precision


def one(v, V):
    T, U = 25*V, 5*V
    phases = np.array([[classify(U%6,(v+V*y)%6,w) for w in range(5)] for y in range(5)])
    sources = np.flatnonzero((phases==0).sum(axis=1)==1)
    n = len(sources)
    C = np.zeros((5,5,n),dtype=np.int64)
    for j,y in enumerate(sources):
        C[:,y,j] = [np.prod([w-z for z in np.flatnonzero(phases[y]==2)],dtype=np.int64)%5
                    for w in range(5)]
    values = np.zeros((5,5,8,n),dtype=np.int64)
    for y in range(5):
        for w in range(5):
            low,top = localmod(T,v+V*(y+5*w))
            c = C[w,y]
            values[w,y] = solve(low,-top@np.array([2*c,-c,c]))
    lower = np.einsum("ij,jybc->biyc",IP,values).reshape(40,5,n)%5
    cp = np.einsum("ij,jyc->iyc",IP,C)[:3]%5
    X = (2*cp,-cp,np.vstack((lower,cp)))
    initial = evaluate(v,V,X,4)
    assert not np.any(initial%5)
    ll = np.empty((5,5,8,n),dtype=np.int64)
    tt = np.empty((3,3,5,n),dtype=np.int64)
    for y in range(5):
        M = np.zeros((50,49),dtype=np.int64)
        for w in range(5):
            low,top = localmod(T,v+V*(y+5*w))
            sl = slice(10*w,10*(w+1))
            M[sl,8*w:8*(w+1)] = low
            M[sl,40:] = (top[:,:,None]*PAS[w,None,:3]).reshape(10,9)
        selected = solve(M,-initial[y].reshape(50,n)//5)
        ll[:,y] = selected[:40].reshape(5,8,n)
        tt[:,:,y] = selected[40:].reshape(3,3,n)
    lower = np.einsum("ij,jybc->biyc",IP,ll).reshape(40,5,n)%5
    fixed = (initial+5*evaluate(v,V,(tt[0],tt[1],np.vstack((lower,tt[2]))),3))%625
    assert not np.any(fixed%25)
    left = np.zeros((5,n),dtype=np.int64)
    lambda_residuals = []
    for y in range(5):
        u = v+V*y
        normalized = P["LINES"][(U*u)%6]
        B = [int(w) for w in np.flatnonzero(phases[y]==0)]
        h = THIRD["first_adjoint"](B,normalized[:-2])
        for w in range(5):
            r = u+U*w
            if w in B:
                coeff = P["lambda_row"](T,r)
                val = coeff@fixed[y,w]
                lambda_residuals.append(val//25%5)
                left[y] += normalized[B.index(w)]*val
            if phases[y,w]!=2:
                mu = np.array(THIRD["null1"](P["rows_for"](T,r)))
                left[y] -= 5*(h[w]-normalized[-2]-w*normalized[-1])*(mu@fixed[y,w])
    return np.array(lambda_residuals),left%625


if __name__ == "__main__":
    checked = 0
    for V in (1,5):
        for v in range(6):
            adj, left = one(v,V)
            phases = [(5*V*(v+V*y))%6 for y in range(5)]
            assert not np.any(adj)
            assert not np.any(left%125)
            assert not np.any(left[[y for y in range(5) if phases[y] not in (3,4)]])
            checked += left.shape[1]
            print(V,v, np.count_nonzero(adj), left.tolist())
    assert checked == 20
    print(f"Checked {checked} source columns across 12 packet phases.")
