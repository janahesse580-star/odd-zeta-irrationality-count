"""Parametric fourth-layer certificate for the fixed C3/G controls."""
from pathlib import Path
from runpy import run_path

import numpy as np

BASE = Path(__file__).resolve().parent
P = run_path(str(BASE / "odd-zeta-count-round43-hankel-check.py"))
LOCAL = run_path(str(BASE / "odd-zeta-count-round43-hankel-local.py"))
THIRD = P["THIRD"]
classify, localmod, solve = P["classify"], P["localmod"], P["solve"]
evaluate, IP, PAS = LOCAL["evaluate"], P["INVPAS"], P["PAS"]


def discs(v, V):
    T, U = 25*V, 5*V
    return np.array([[classify(U%6,(v+V*y)%6,w) for w in range(5)] for y in range(5)])


def initial_packet(v, V, control):
    T, U = 25*V, 5*V
    phases = discs(v,V)
    cuttype = 2 if control=="C" else 0
    banned = np.flatnonzero((phases==cuttype).sum(axis=1)==1)
    # C3 vanishes on E (one Y in its five w values), G3 on F (one B).
    if len(banned)!=1:
        return
    y0 = int(banned[0])
    C = np.zeros((5,5,1),dtype=np.int64)
    G = np.zeros((5,5,1),dtype=np.int64)
    values = np.zeros((5,5,8,1),dtype=np.int64)
    for y in range(5):
        u = v+V*y
        basis,g,M,gpair,omega1 = P["control_system"](U%6,u%6)
        eta = P["LINES"][(U*u)%6][-1]
        a = y-y0 if control=="C" else 0
        b = y-y0 if control=="G" else 0
        q = pow(eta,-1,5)*a+b
        left = solve(M[:,:-1],(omega1*q-gpair*b-M[:,-1]*a)[:,None])[:,0] if M.shape[1]>1 else np.zeros(0,dtype=np.int64)
        if M.shape[1]==1:
            assert not np.any((omega1*q-gpair*b-M[:,-1]*a)%5)
        Y = np.flatnonzero(phases[y]==2)
        B = np.flatnonzero(phases[y]==0)
        for w in range(5):
            factor = np.prod([w-j for j in Y],dtype=np.int64)
            c = int(factor*(a*(w**(len(left)))+sum(l*w**j for j,l in enumerate(left))))
            gg = int(b*np.prod([w-j for j in range(5) if j not in B],dtype=np.int64))
            C[w,y,0],G[w,y,0] = c,gg
            low,top = localmod(T,v+V*(y+5*w))
            values[w,y] = solve(low,-top@np.array([[2*c+gg],[-c-gg],[c]]))
    lower = np.einsum("ij,jybc->biyc",IP,values).reshape(40,5,1)%5
    cp,gp = [np.einsum("ij,jyc->iyc",IP,x) for x in (C,G)]
    for a in (cp,gp):
        assert not np.any(a[4:])
    cp,gp = cp[:4],gp[:4]
    assert np.array_equal(cp[3,:,0],6*(np.arange(5)-y0) if control=="C" else np.zeros(5))
    assert np.array_equal(gp[3,:,0],6*(np.arange(5)-y0) if control=="G" else np.zeros(5))
    X = (2*cp+gp,-cp-gp,np.vstack((lower,cp)))
    start = evaluate(v,V,X,4)
    assert not np.any(start%5)
    return phases, start


def correction_system(v, V):
    T = 25*V
    columns = []
    tops = []
    for y in range(5):
        local = np.zeros((50,50),dtype=np.int64)
        slope = np.zeros((50,3),dtype=np.int64)
        for w in range(5):
            low,top = localmod(T,v+V*(y+5*w))
            s = slice(10*w,10*(w+1))
            local[s,8*w:8*(w+1)] = low
            local[s,40:49] = (top[:,:,None]*PAS[w,None,:3]).reshape(10,9)
            # The remaining three columns will be attached as a shared constant.
            slope[s] = top*PAS[w,3]
        columns.append(local[:,:49])
        tops.append(slope)
    M = np.zeros((250,248),dtype=np.int64)
    for y in range(5):
        s = slice(50*y,50*(y+1))
        M[s,49*y:49*(y+1)] = columns[y]
        M[s,-3:] = tops[y]
    S = np.vstack([y*tops[y] for y in range(5)])
    return M,S


def first_correct(V, mode):
    packets = [(v,initial_packet(v,V,mode)) for v in range(6)]
    packets = [(v,h) for v,h in packets if h is not None]
    assert len(packets)==2
    M = np.zeros((500,499),dtype=np.int64)
    rhs = []
    for i,(v,(phases,start)) in enumerate(packets):
        back,slope = correction_system(v,V)
        sl = slice(250*i,250*(i+1))
        M[sl,248*i:248*(i+1)] = back
        M[sl,-3:] = slope
        rhs.append(-start.reshape(250,1)//5)
    ans = solve(M,np.vstack(rhs))[:,0]
    for i,(v,(phases,start)) in enumerate(packets):
        a = ans[248*i:248*(i+1)]
        free = np.stack([a[49*y:49*y+40].reshape(5,8) for y in range(5)],axis=1)
        low = np.einsum("ij,jyb->biy",IP,free).reshape(40,5,1)%5
        coeff = np.stack([a[49*y+40:49*y+49].reshape(3,3) for y in range(5)],axis=2)
        cubic = a[-3:,None]+ans[-3:,None]*np.arange(5)
        top = np.concatenate([coeff,cubic[:,None,:]],axis=1)[...,None]
        fixed = (start+5*evaluate(v,V,(top[0],top[1],np.vstack((low,top[2]))),3))%625
        assert not np.any(fixed%25)
        yield v,phases,fixed,cubic[0]+cubic[1]-cubic[2]


def gauge_correct(v,V,phases,fixed,mode,first_F):
    T, U = 25*V, 5*V
    amplitude = np.zeros(5,dtype=np.int64)
    for y in range(5):
        bad = np.flatnonzero(phases[y]==0)
        target = np.array([-(P["lambda_row"](T,v+V*y+U*w)@fixed[y,w])[0]//25%5 for w in bad])
        if (phases[y]==2).sum()==1:
            assert not np.any(target)
            continue
        roots = np.flatnonzero(phases[y]!=2)
        slope = np.array([np.prod([w-j for j in roots if j!=w],dtype=np.int64)%5 for w in bad])
        amplitude[y] = target[0]*pow(int(slope[0]),-1,5)%5
        assert np.array_equal(target,slope*amplitude[y]%5)
    diff = IP@amplitude%5
    assert not np.any(diff[2:])
    affine = diff[0] + diff[1]*np.arange(5)
    C = np.zeros((5,5,1),dtype=np.int64)
    free = np.zeros((5,5,8,1),dtype=np.int64)
    for y in range(5):
        roots = np.flatnonzero(phases[y]!=2)
        for w in range(5):
            C[w,y,0] = -affine[y]*np.prod([w-j for j in roots[:3]],dtype=np.int64)
            lo,hi = localmod(T,v+V*(y+5*w))
            free[w,y] = solve(lo,-hi[:,2,None]*C[w,y])
    lower = np.einsum("ij,jybc->biyc",IP,free).reshape(40,5,1)%5
    top = np.einsum("ij,jyc->iyc",IP,C)[:4]
    zero_phase = 2 if mode=="C" else 0
    y0, = np.flatnonzero((phases==zero_phase).sum(axis=1)==1)
    desired = 6*(4 if mode=="C" else 1)*(np.arange(5)-y0)
    assert not np.any((first_F-top[3,:,0]-desired)%5)
    # Retain exactly the target cubic F across the first and gauge additions.
    top[3,:,0] = first_F-desired
    zero = np.zeros((1,5,1),dtype=np.int64)
    out = (fixed+5*evaluate(v,V,(zero,zero,np.vstack((lower,top))),3))%625
    assert not np.any(out%25)
    for y in range(5):
        for w in np.flatnonzero(phases[y]==0):
            assert not np.any(P["lambda_row"](T,v+V*y+U*w)@out[y,w]%125)
    return out,int(diff[1])


def pairing(v,V,phases,fixed):
    T,U = 25*V,5*V
    left = np.zeros(5,dtype=np.int64)
    for y in range(5):
        u = v+V*y
        normalized = P["LINES"][(U*u)%6]
        B = [int(w) for w in np.flatnonzero(phases[y]==0)]
        h = THIRD["first_adjoint"](B,normalized[:-2])
        for w in range(5):
            r = u+U*w
            if w in B:
                left[y] += normalized[B.index(w)]*(P["lambda_row"](T,r)@fixed[y,w])[0]
            if phases[y,w]!=2:
                mu = P["mu_phase"](T%6,r%6)
                left[y] -= 5*(h[w]-normalized[-2]-w*normalized[-1])*(mu@fixed[y,w])[0]
    left %= 625
    assert not np.any(left%125)
    return left//125


if __name__ == "__main__":
    expected = {
        (1,"C",3):[2,0,3],(1,"C",4):[2,3,0],
        (5,"C",2):[2,3,0],(5,"C",3):[2,0,3],
        (1,"G",0):[0,3],(1,"G",1):[0,3],
        (5,"G",0):[0,3],(5,"G",5):[0,3],
    }
    seen = set()
    for V in (1,5):
        for mode in ("C","G"):
            for v,phases,fixed,f_cubic in first_correct(V,mode):
                fixed,slope = gauge_correct(v,V,phases,fixed,mode,f_cubic)
                vec = pairing(v,V,phases,fixed)
                E = np.flatnonzero((phases==2).sum(axis=1)==1)
                m = np.array([[y**j*np.prod([y-i for i in E],dtype=np.int64)%5
                               for j in range(4-len(E))] for y in range(5)])
                assert slope == (4 if mode=="C" else 0)
                value = (vec@m%5).tolist()
                assert value == expected[V,mode,v]
                seen.add((V,mode,v))
                print(V,mode,v,"gauge-slope",slope,"left-pair",value,flush=True)
    assert seen == set(expected)
