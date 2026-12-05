"""Check the vertical Catalan filter and its large-prime repair."""

from math import comb, log
from pathlib import Path
from runpy import run_path


proportional = run_path(str(Path(__file__).with_name("zeta7-wz-proportional-primes-check.py")))
WZ, repair, primes_up_to = (proportional[key] for key in ("WZ","repair","primes_up_to"))
arb, ctx, fmpq, fmpz = (proportional[key] for key in ("arb","ctx","fmpq","fmpz"))


def catalan_filter(n,k):
    endpoint = n+k
    weights = []
    for i in range(k+1):
        index = n+i
        central = fmpz.bin_uiui(2*index,index)
        assert central % (index+1) == 0
        weights.append(comb(k,i)*(central//(index+1)))
    target = sum(weights)
    harmonic, head, weighted_head = fmpq(0), fmpq(0), fmpq(0)
    for i in range(1,endpoint+1):
        factor = fmpq(5*(-1)**(i+1),2*fmpz.bin_uiui(2*i,i))
        head += factor*(fmpq(1,i**7)+5*harmonic/i**3)
        if i >= n:
            weighted_head += weights[i-n]*head
        harmonic += fmpq(1,i**4)
    return target, weighted_head


if __name__ == "__main__":
    ctx.prec = 10000
    for n,k,rho in (
        (140,4,fmpq(1,3)), (241,8,fmpq(1,4)), (440,16,fmpq(1,5)),
        (1000,30,fmpq(148,1030))
    ):
        endpoint = n+k
        target, raw = catalan_filter(n,k)
        assert all(raw.denominator % p != 0 for p in primes_up_to(2*endpoint) if p>endpoint+1)
        zeta = arb(target)*arb(7).zeta()
        error = (-1)**n*(zeta-arb(raw))
        assert 0 < error < 1
        repaired, guard_count, far_count = repair(WZ(endpoint,0),raw,0,rho,1)
        actual = (-1)**n*(zeta-arb(repaired))
        assert 0 < actual < 1
        print(f"{n=}, {k=}, rho={rho}: raw {error.str(7,radius=True)}, "
              f"repaired {actual.str(7,radius=True)}, {guard_count} guarded primes, "
              f"{far_count} far primes; log remaining denominator "
              f"{log(int(repaired.denominator)):.6f}")
