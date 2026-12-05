"""Check exterior-prime clearing for positive WZ moment filters."""

from math import comb, isqrt, log, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "work" / "zeta7-python-libs"))
from flint import arb, ctx, fmpq, fmpz


def primes_up_to(limit):
    marked = bytearray(b"\1")*(limit+1)
    marked[:2] = b"\0\0"
    for p in range(2,isqrt(limit)+1):
        if marked[p]:
            marked[p*p::p] = b"\0"*(((limit-p*p)//p)+1)
    return [p for p in range(2,limit+1) if marked[p]]


def residue(value, modulus):
    return int(value.numerator % modulus)*pow(int(value.denominator % modulus),-1,modulus)%modulus


class WZ:
    def __init__(self, n, max_m):
        self.n = n
        self.sign = (-1)**n
        self.central = fmpz.bin_uiui(2*n,n)
        self.primes = primes_up_to(2*n+max_m)
        harmonic = [fmpq(0)]
        for t in range(1,2*n+max_m+1):
            harmonic.append(harmonic[-1]+fmpq(1,t**4))
        self.harmonic = harmonic
        self.vertical = self.central*sum(
            fmpq(5*(-1)**(i+1),2*fmpz.bin_uiui(2*i,i)) *
            (fmpq(1,i**7)+5*harmonic[i-1]/i**3)
            for i in range(1,n+1)
        )

    def u(self, t):
        return (self.n+t)*fmpz.bin_uiui(self.n+t-1,self.n)

    def base(self, t):
        return fmpq(1,self.u(t)**4)

    def horizontal(self, t):
        h, n = self.harmonic, self.n
        return fmpq(n+2*t,2)*self.base(t)*(4*h[n]+h[n+t]-h[t-1])

    def clear_exterior(self, m):
        n = self.n
        head = self.vertical+self.sign*sum(self.horizontal(t) for t in range(1,m+1))
        early = [p for p in self.primes if n < p <= n+m]
        end = n+m+n//100
        for p in early:
            kernel = self.sign * self.horizontal(p)
            guard = prod(q**4 for q in early if q != p)
            guard *= prod(q**(8 if q <= end else 4)
                          for q in self.primes if n+m < q <= n+p)
            modulus = p**4
            unit = residue(p**8*guard*kernel,modulus)
            digit = -residue(p**8*head,modulus)*pow(unit,-1,modulus)%modulus
            head += digit*guard*kernel
        bridge = prod(q**4 for q in self.primes if n+m < q <= end)
        for q in reversed(self.primes):
            if not end < q <= 2*n+m:
                continue
            kernel = bridge*self.base(q-n)
            modulus = q**4
            unit = residue(modulus*kernel,modulus)
            digit = residue(modulus*head,modulus)*pow(unit,-1,modulus)%modulus
            head -= digit*kernel
        normalized = head*fmpz.bin_uiui(n+m,n)**4
        assert all(normalized.denominator % p != 0 for p in self.primes if p>n)
        return head, len(early)


def example(n, k):
    m = n//50
    wz = WZ(n,m+k)
    b = 51**4
    denominator = (b-1)**k
    weights = [(-1)**(k-i)*comb(k,i)*b**i for i in range(k+1)]
    assert sum(weights) == denominator
    corrected = []
    events = 0
    for i in range(k+1):
        head, primes = wz.clear_exterior(m+i)
        corrected.append(head)
        events += primes
    combined = sum(c*a for c,a in zip(weights,corrected))/denominator
    endpoint_factor = fmpz.bin_uiui(n+m+k,n)**4
    multiplier = denominator*endpoint_factor
    assert all((multiplier*combined).denominator % p != 0 for p in wz.primes if p>n)
    zeta = arb(wz.central)*arb(7).zeta()
    error = wz.sign*arb(multiplier)*(zeta-arb(combined))
    relative = (zeta-arb(combined))/(zeta-arb(corrected[0]))
    assert error > 0
    assert 0 < relative < 1
    print(f"n={n}, m={m}, order={k}: {events} original exterior-prime occurrences; "
          f"filtered/initial error {relative.str(8, radius=True)}")
    if n > 1301:  # Largest prime factor of 51**4 - 1.
        normalized_head = endpoint_factor*combined
        assert all(normalized_head.denominator % p != 0 for p in wz.primes if p>n)
        assert error/denominator < 1
        print(f"  exterior-integral normalized error {(error/denominator).str(8, radius=True)}")
        print(f"  log of remaining reduced denominator {log(int(normalized_head.denominator)):.6f}")


if __name__ == "__main__":
    ctx.prec = 12000
    for n,k in ((150,2),(240,4),(450,4),(1550,4)):
        example(n,k)
