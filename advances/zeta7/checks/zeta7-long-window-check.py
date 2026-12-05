"""Check local ingredients of the long-window Padé argument using integers."""

from math import comb, isqrt


def primes_up_to(limit):
    prime = bytearray(b"\x01") * (limit + 1)
    prime[:2] = b"\x00\x00"
    for q in range(2, isqrt(limit) + 1):
        if prime[q]:
            prime[q * q:limit + 1:q] = b"\x00" * (1 + (limit - q * q) // q)
    return [q for q in range(2, limit + 1) if prime[q]]


def valuation(value, q):
    v = 0
    while value % q == 0:
        value //= q
        v += 1
    return v, value


def max_power(q, limit):
    a, power = 0, 1
    while power * q <= limit:
        a += 1
        power *= q
    return a, power


def normalized_inverse(k, q, a, modulus):
    v, unit = valuation(k, q)
    assert v <= a
    return q**(a - v) * pow(unit, -1, modulus) % modulus


def multiply(f, g, modulus):
    values = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            values[i + j] += x * y
    return [x % modulus for x in values]


def padé_pair(n, q, a, modulus):
    H = [0]
    for j in range(1, n + 1):
        H.append((H[-1] + normalized_inverse(j, q, a, modulus)) % modulus)
    A = [comb(n, j)**2 % modulus for j in range(n + 1)]
    B = [(2 * A[j] * (H[n - j] - H[j])) % modulus for j in range(n + 1)]
    return A, B


def raw_coefficients(A, B, modulus):
    AA = multiply(A, A, modulus)
    BB = multiply(B, B, modulus)
    return [multiply(AA, AA, modulus), multiply(AA, BB, modulus), multiply(BB, BB, modulus)]


def raw_residue(polynomials, m, q, a, modulus):
    reciprocals = [normalized_inverse(m + j + 1, q, a, modulus) for j in range(len(polynomials[0]))]
    return sum(multiplier * sum(x * pow(y, weight, modulus) for x, y in zip(row, reciprocals))
               for row, multiplier, weight in zip(polynomials, (720, -48, 2), (7, 5, 3))) % modulus


def first_crossing(n, q, a, Q):
    v720 = valuation(720, q)[0]
    modulus = q**(v720 + 1)
    A, B = padé_pair(n, q, a, modulus)
    residue = raw_residue(raw_coefficients(A, B, modulus), Q - 4*n - 1, q, a, modulus)
    assert residue % (q**v720) == 0 and residue != 0


def coarse_case(n, m0, m1, q, a, Q):
    k, low = divmod(n, Q)
    A, scaled_B = padé_pair(n, q, a, q)
    U, W = padé_pair(k, q, 0, q)
    low_A = [comb(low, j)**2 % q for j in range(low + 1)]
    for j in range(n + 1):
        hi, lo = divmod(j, Q)
        c = low_A[lo] if lo <= low else 0
        assert A[j] == c * U[hi] % q
        assert scaled_B[j] == c * W[hi] % q
    low_square = multiply(low_A, low_A, q)
    low_fourth = multiply(low_square, low_square, q)
    full = raw_coefficients(A, scaled_B, q)
    coarse = raw_coefficients(U, W, q)
    for l in range((m0 + Q) // Q, (m1 - 1) // Q + 1):
        predicted = sum(c * raw_residue(coarse, l + i - 1, q, 0, q)
                        for i, c in enumerate(low_fourth[::Q])) % q
        actual = raw_residue(full, l * Q - 1, q, a, q)
        assert actual == predicted
        if actual:
            return
    raise AssertionError("No coarse witness")


def top_jet(n, q):
    A, B = padé_pair(n, q, 0, q)
    A, B = list(reversed(A))[:5], list(reversed(B))[:5]
    columns = []
    for j in range(5):
        coeffs = [1]
        for factor in [A] * (4 - j) + [B] * j:
            coeffs = multiply(coeffs, factor, q)[:5]
        columns.append(coeffs)
    rows = list(map(list, zip(*columns)))
    determinant = 1
    for j in range(5):
        i = next(i for i in range(j, 5) if rows[i][j])
        if i != j:
            rows[j], rows[i] = rows[i], rows[j]
            determinant = -determinant
        pivot = rows[j][j]
        determinant = determinant * pivot % q
        for i in range(j + 1, 5):
            factor = rows[i][j] * pow(pivot, -1, q) % q
            rows[i] = [(a - factor * b) % q for a, b in zip(rows[i], rows[j])]
    assert determinant == pow(2*n*(n + 1), 10, q)


def main():
    crossing = coarse = outside = jets = 0
    for n in (2, 16, 40, 128):
        primes = primes_up_to(529*n + 100)
        p = max(q for q in primes if q <= 529*n)
        m0, m1 = n//2, p - 4*n
        for q in primes:
            if q >= p:
                continue
            a, Q = max_power(q, p - 1)
            if Q > 4*n + m0 + 1:
                if n == 2 or q in (2, 3, 5) or p - q < 20:
                    first_crossing(n, q, a, Q)
                    crossing += 1
            else:
                coarse_case(n, m0, m1, q, a, Q)
                coarse += 1
        for q in [q for q in primes if q >= p][:4]:
            A, B = padé_pair(n, q, 0, q)
            full = raw_coefficients(A, B, q)
            assert any(raw_residue(full, m, q, 0, q) for m in range(m0, m0 + 7*(4*n + 1)))
            outside += 1
        for q in [q for q in primes if 10*n < q < 260*n][:9]:
            top_jet(n, q)
            jets += 1
    print(f"{crossing} first crossings, {coarse} coarse witnesses, {outside} outside primes, {jets} top-jet determinants")


if __name__ == "__main__":
    main()
