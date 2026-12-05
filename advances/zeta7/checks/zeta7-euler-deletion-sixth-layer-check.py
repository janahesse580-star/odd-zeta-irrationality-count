"""Exact checks for the sixth layer of the single-block Euler construction."""

from fractions import Fraction as F
from math import comb
from pathlib import Path
from runpy import run_path


BASE = run_path(str(Path(__file__).with_name('zeta7-euler-jet-two-boosters-check.py')))
convolution, euler, rational_head = (BASE[name] for name in ('convolution', 'euler', 'rational_head'))
residue, primes = (BASE[name] for name in ('residue', 'primes'))


def root_polynomial(roots):
    polynomial = [F(1)]
    for root in roots:
        polynomial = convolution(polynomial, [F(1), F(-1, root)])
    return polynomial


def weights(deleted):
    result = {}
    for a in deleted:
        value = F(1)
        for j in deleted:
            if j != a:
                value *= F(j, j - a)
        result[a] = value
    return result


def sixth_residue(p, b, deleted):
    harmonic = [F(0)]
    for k in range(1, (p+1)//2):
        harmonic.append(harmonic[-1] + F(1, k))
    interpolation = sum((w * (-1)**b * comb(a-1, b) * harmonic[(a-1)//2]
                         for a, w in weights(deleted).items()), F(0))
    return residue((harmonic[-1] - interpolation) / 2, p)


def beta_endpoint(d, deleted):
    answer = F(0)
    for a, w in weights(deleted).items():
        tail = sum(comb(d, k) for k in range(a, d + 1))
        answer += w * F(tail, 2**d * comb(d, a))
    return answer


def consecutive_tail(p, low, omitted):
    m = (p - 1) // 2
    n = m - low
    tail = sum((F((-1)**(n-j-1) * comb(m, j), (n-j) * comb(m, low))
                for j in range(omitted + 1)), F(0))
    return residue(tail / 2, p)


def polynomial_harmonic_tail(p, b, low, omitted):
    m = (p - 1) // 2
    harmonic = sum((F(1, k) for k in range(1, low+1)), F(0))
    values = []
    for i in range(low, m+1):
        values.append((-1)**b * comb(2*i, b) * harmonic)
        harmonic += F(1, i+1)
    answer = F(0)
    n = m - low
    for k in range(n+1):
        if k >= n-omitted:
            answer += comb(n, k) * values[0]
        values = [right-left for left, right in zip(values, values[1:])]
    return residue(answer / 2, p)


def fifth_residue_b_zero(p, deleted):
    half_harmonic = sum((F(1, k) for k in range(1, (p+1)//2)), F(0))
    first = F(0)
    correction = F(0)
    for a, w in weights(deleted).items():
        odd_harmonic = sum((F(1, j) for j in range(1, (a+1)//2)), F(0))
        first += w * (half_harmonic - odd_harmonic) / 2
        running = F(0)
        for k in range(a+1, p):
            if k % 2 == 0:
                correction += w * running / k
            running += F(1, k)
    return residue(first / p - correction, p)


def check():
    general = swaps = replacements = families = tails = cleared = 0
    third_layer = []
    for p in primes(7, 47):
        for b in range(min((p - 1) // 2, 5)):
            odd = list(range(1, p, 2))
            sets = {tuple(odd[:b+1]), tuple(odd[-b-1:]), tuple(odd[1:]), tuple(odd[::2])}
            for deleted in sets:
                if len(deleted) <= b:
                    continue
                d = p + b
                roots = [j for j in range(1, d + 1) if j != p and j not in deleted]
                base = root_polynomial(roots)
                endpoint = euler(base)
                assert endpoint == beta_endpoint(d, (*deleted, p))
                actual = residue(endpoint / p, p)
                assert actual == sixth_residue(p, b, deleted), (p, b, deleted, actual)
                assert actual == residue(p**6 * rational_head(convolution(base, [1, F(-1, p)])), p)
                general += 1
                tail_replaced = [j if j < p else j-p for j in roots]
                assert actual == residue(euler(root_polynomial(tail_replaced)) / p, p)
                replacements += 1
                for a in (a for a in deleted if a <= b):
                    altered = [a if j == p + a else j for j in roots]
                    assert actual == residue(euler(root_polynomial(altered)) / p, p)
                    swaps += 1

    for p in primes(7, 97):
        m = (p - 1) // 2
        for omitted in (0, 1, 2):
            for low in {0, m//3, max(0, m-omitted-2)}:
                deleted = list(range(2*low+1, p - 2*omitted, 2))
                if not deleted:
                    continue
                assert consecutive_tail(p, low, omitted) == sixth_residue(p, 0, deleted), (p, low, omitted)
                families += 1
                for b in range(min(len(deleted), 5)):
                    assert polynomial_harmonic_tail(p, b, low, omitted) == sixth_residue(p, b, deleted)
                    tails += 1
        if p % 3 == 1:
            low = (p - 7) // 6
            deleted = list(range(2*low+1, p - 2, 2))
            retained = [j for j in range(1, p+1) if j not in deleted]
            head = rational_head(root_polynomial(retained))
            assert residue(p**6 * head, p) == 0
            assert consecutive_tail(p, low, 1) == 0
            fifth = residue(p**5 * head, p)
            assert fifth == fifth_residue_b_zero(p, deleted)
            third_layer.append((p, fifth))
            cleared += 1
        if p >= 13 and p % 5 in (1, 3):
            multiplier = 1 if p % 5 == 1 else 2
            low = m - (multiplier*p+4)//5
            deleted = list(range(2*low+1, p - 2, 2))
            retained = [j for j in range(1, p+2) if j not in deleted]
            assert residue(p**6 * rational_head(root_polynomial(retained)), p) == 0
            assert polynomial_harmonic_tail(p, 1, low, 1) == 0
            cleared += 1
    print(f'{general} exact endpoint/head checks, {swaps} swaps, {replacements} tail replacements.')
    print(f'{families} consecutive-tail residues and {tails} polynomial-harmonic interpolation tails.')
    print(f'{cleared} exact two-layer cancellations in the two prime families up to 97.')
    print(f'Third-layer residues for d=p: {third_layer}.')


if __name__ == '__main__':
    check()
