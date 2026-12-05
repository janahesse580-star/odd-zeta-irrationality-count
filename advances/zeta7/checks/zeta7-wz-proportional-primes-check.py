"""Exact WZ repair above a proportional prime cutoff."""

from math import comb, log, prod
from pathlib import Path
from runpy import run_path


moment = run_path(str(Path(__file__).with_name("zeta7-wz-moment-filter-check.py")))
WZ, primes_up_to, residue = (moment[name] for name in ("WZ", "primes_up_to", "residue"))
arb, ctx, fmpq, fmpz = (moment[name] for name in ("arb", "ctx", "fmpq", "fmpz"))


def denominator_exponent(value, p):
    denominator, exponent = value.denominator, 0
    while denominator % p == 0:
        denominator //= p
        exponent += 1
    return exponent


def repair(wz, head, cutoff, rho, coefficient_denominator):
    n = wz.n
    primes = primes_up_to(6*n)
    outer = [p for p in primes if n < p <= n+cutoff]
    protected = [p for p in primes if rho*n < p <= n or n+cutoff < p <= 2*n]
    assert all(p*p > 6*n for p in protected+outer)
    prime_product = prod(p**4 for p in protected)

    for p in outer:
        exponent = denominator_exponent(head,p)
        if exponent <= 4:
            continue
        modulus = p**(exponent-4)
        kernel = wz.sign*wz.base(p)/modulus
        scale = p**exponent
        digit = residue(scale*head,modulus)*pow(residue(scale*kernel,modulus),-1,modulus)%modulus
        head -= digit*kernel

    for p in protected:
        exponent = max(4,denominator_exponent(head,p))
        modulus = p**exponent
        time = ((4*n+p-1)//p)*p-n
        kernel = wz.sign*(prime_product//p**4)*wz.base(time)/p**(exponent-4)
        digit = residue(modulus*head,modulus)*pow(residue(modulus*kernel,modulus),-1,modulus)%modulus
        head -= digit*kernel

    assert all(head.denominator % p != 0 for p in protected)
    far = 0
    for q in reversed(primes):
        if q <= 2*n or head.denominator % q != 0:
            continue
        time = q-n
        u = wz.u(time)
        guard = prod(p**4 for p in protected if u % p == 0)
        modulus = q**4
        kernel = fmpq(wz.sign*guard,u**4)
        digit = residue(modulus*head,modulus)*pow(residue(modulus*kernel,modulus),-1,modulus)%modulus
        head -= digit*kernel
        far += 1

    endpoint_factor = fmpz.bin_uiui(n+cutoff,n)**4
    normalized = endpoint_factor*head
    integerized = coefficient_denominator*normalized
    assert all(integerized.denominator % p != 0 for p in primes if p>rho*n)
    return normalized,len(protected),far


def filtered_head(wz, m, k, beta_denominator):
    b = (beta_denominator+1)**4
    denominator = (b-1)**k
    weights = [(-1)**(k-i)*comb(k,i)*b**i for i in range(k+1)]
    assert sum(weights) == denominator
    head = wz.vertical+wz.sign*sum(wz.horizontal(t) for t in range(1,m+1))
    acc = weights[0]*head
    for i in range(1,k+1):
        head += wz.sign*wz.horizontal(m+i)
        acc += weights[i]*head
    return acc/denominator, denominator


if __name__ == "__main__":
    ctx.prec = 12000
    for n,rho,k,beta_denominator in (
        (240,fmpq(1,2),2,20), (481,fmpq(1,4),2,40), (1000,fmpq(1,5),2,80)
    ):
        m = n//beta_denominator
        wz = WZ(n,m+k)
        raw, coefficient_denominator = filtered_head(wz,m,k,beta_denominator)
        normalized,guard_count,far_count = repair(wz,raw,m+k,rho,coefficient_denominator)
        assert all(normalized.denominator % p != 0 for p in primes_up_to(6*n) if p>rho*n)
        multiplier = fmpz.bin_uiui(n+m+k,n)**4
        error = wz.sign*(arb(multiplier*wz.central)*arb(7).zeta()-arb(normalized))
        print(f"n={n}, rho={rho}, filter order={k}; {guard_count} guarded primes, "
              f"{far_count} far repairs; error {error.str(8, radius=True)}; "
              f"log remaining denominator {log(int(normalized.denominator)):.6f}")
        assert 0 < error < 1
