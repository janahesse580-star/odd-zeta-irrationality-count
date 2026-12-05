from fractions import Fraction as F
from math import factorial, prod


def v2(x):
    return (abs(x) & -abs(x)).bit_length()-1


def order(q):
    assert q
    return v2(q.numerator)-v2(q.denominator)


def harmonic_values(count):
    out = [F(0)]
    for i in range(1,count+1):
        out.append(out[-1]+F(1,i))
    return out


def target_moments(n, maximum, true_numerator):
    N = 3*n
    h = harmonic_values(N)
    factorials = [factorial(i) for i in range(N+1)]
    moments = [F(0)]*(maximum+1)
    for k in range(N+1):
        x = k-N//2
        y = x*x
        denominator_weight = F(360*factorials[n]**6,(1<<(6*n))*(factorials[k]*factorials[N-k])**4)
        odd_factors = [(2*j+1)**2-4*y for j in range(n//2)] if true_numerator else []
        unit = prod(f**6 for f in odd_factors)
        logarithmic_derivative = -24*sum((F(1,f) for f in odd_factors),F(0))
        value_weight = denominator_weight*unit*(2-8*x*(h[k]-h[N-k])+4*y*logarithmic_derivative)
        derivative_weight = denominator_weight*unit*4*y
        for i in range(maximum+1):
            moments[i] += value_weight*y**i
            if i:
                moments[i] += derivative_weight*i*y**(i-1)
    return moments


def convolution(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,a_i in enumerate(a):
        for j,b_j in enumerate(b):
            c[i+j] += a_i*b_j
    return c


def check_base_entries(n):
    N = 3*n
    moments = target_moments(n,2*N,False)
    polynomials = [[1]]
    for i in range(N):
        polynomials.append(convolution(polynomials[-1],[-(N//2-i)**2,1]))
    count = 0
    f = [factorial(i) for i in range(2*N+1)]
    for i in range(N+1):
        for j in range(i,N+1):
            result = sum(a*b for a,b in zip(convolution(polynomials[i],polynomials[j]),moments))
            expected = F(0)
            if i+j <= N:
                expected = F(720*f[n]**6*(-1)**(i+j)*f[2*N-i-j],
                             (1<<(6*n))*f[N]*f[N-i-j]*f[N-i]**2*f[N-j]**2)
            assert result==expected,(n,i,j)
            count += 1
    return count


def order_determinant_mod_two(moments,dimension):
    precision = 240
    modulus = 1<<precision
    scale = max(-order(q) for q in moments if q)
    entries = []
    for q in moments:
        power = v2(q.denominator)
        entries.append(q.numerator*pow(2,scale-power,modulus)
                       *pow(q.denominator>>power,-1,modulus)%modulus)
    rows = [entries[i:i+dimension] for i in range(dimension)]
    answer = -scale*dimension
    for k in range(dimension):
        power,i,j = min((v2(rows[i][j]),i,j) if rows[i][j] else (precision,i,j)
                        for i in range(k,dimension) for j in range(k,dimension))
        assert power < precision
        answer += power
        rows[k],rows[i] = rows[i],rows[k]
        for row in rows:
            row[k],row[j] = row[j],row[k]
        factor = 1<<power
        inverse = pow(rows[k][k]>>power,-1,modulus//factor)
        for i in range(k+1,dimension):
            c = (rows[i][k]>>power)*inverse % (modulus//factor)
            if c:
                for j in range(k+1,dimension):
                    rows[i][j] = (rows[i][j]-c*rows[k][j])%modulus
    return answer


def theorem_order(n,K):
    N = 3*n
    vfac = lambda i: i-i.bit_count()
    return K*(4+6*vfac(n)-6*n) + sum(vfac(i)+vfac(2*N-2*K+2+i)
            -6*vfac(N-i)-2*vfac(2*i) for i in range(K))


def main():
    print('Exact base Gram entries checked:',sum(check_base_entries(n) for n in (2,4,6)))
    for n in (4,8,12,16,24,32):
        K = 3*n//2
        factorial_loss = 2*sum(i-i.bit_count() for i in range(0,2*K,2))
        calculated = order_determinant_mod_two(target_moments(n,2*K-2,True),K)-factorial_loss
        predicted = theorem_order(n,K)
        assert calculated==predicted,(n,calculated,predicted)
        print(f'n={n}, K={K}, true target coefficient v2={calculated}',flush=True)


if __name__ == '__main__':
    main()
