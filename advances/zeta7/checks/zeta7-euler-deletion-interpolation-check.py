"""Exact checks of the deletion interpolation formula for the Euler head."""

from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
from runpy import run_path


def check():
    h = run_path(str(Path(__file__).with_name('zeta7-euler-jet-two-boosters-check.py')))
    convolution, residue, rational_head = (h[k] for k in ('convolution','residue','rational_head'))

    def e(n):
        out = [F(1)]
        for j in range(1,n+1):
            out = convolution(out, [F(1), F(-1,j)])
        return out

    def product(d, deleted):
        out = [F(1)]
        for j in range(1,d+1):
            if j not in deleted:
                out = convolution(out, [F(1), F(-1,j)])
        return out

    def interpolation(a, deleted):
        value = F(1)
        for j in deleted:
            if j != a:
                value *= F(j,j-a)
        return value

    checked = cleared = obstructed = next_layer = 0
    for d in range(22,71,3):
        for p in h['primes'](max(11,d//5+1),d):
            if p*p <= d:
                continue
            q, b = divmod(d,p)
            cap = min(p-1,d//2)
            sets = [list(range(3,cap+1,2)),list(range(4,cap+1,2)),
                    list(range(3,cap+1,3)),[],[b+1] if b+1<p else []]
            for deleted in sets:
                poly = product(d,deleted)
                observed = residue(p**7*rational_head(poly),p)
                total = sum(((-1)**(a-1)*h['evaluate'](e(b),a)*interpolation(a,deleted)
                             for a in deleted),F(0))
                e_q = e(q)
                kappa = h['inverse_jet'](e_q)[6]
                expected = residue(rational_head(e_q)-kappa*F(1-F(1,2**q),q)*total,p)
                assert observed == expected, (d,p,deleted,observed,expected)
                checked += 1
                if deleted and len(deleted)>b and all(a%2 for a in deleted) and q==1:
                    assert observed == 0
                    cleared += 1
                if deleted and len(deleted)>b and all(a%2==0 for a in deleted) and q==1:
                    assert observed == 1
                    obstructed += 1
                if q==1 and deleted==[b+1]:
                    actual = residue(p**6*rational_head(poly),p)
                    expected = -sum(pow(i*2**i,-1,p) for i in range(b+1,p)) % p
                    assert actual == expected
                    if b==p-2:
                        assert actual == 1
                    next_layer += 1
    print(f'{checked} exact interpolation residues; {cleared} odd-deletion cancellations; '
          f'{obstructed} corresponding even-deletion units.')
    print(f'Mirror deletion sixth layer: {next_layer} exact harmonic-tail identities.')
    for n in range(1,11):
        q = [F(1)]
        for j in range(1,n+1):
            q = convolution(q,[F(1),F(0),F(-1,j*j)])
        normalizer = factorial(2*n+1)//factorial(n)**2
        f_over_u = [F(0)]*n + [F(normalizer*(-1)**k*comb(n,k),n+k+1) for k in range(n+1)]
        assert h['beta_transform'](f_over_u) == q
    print('Bilateral Beta kernels: 10 exact polynomial identities.')


if __name__ == '__main__':
    check()
