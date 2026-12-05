"""Check the Whipple and ordinary-Hankel reductions of the final Schur rank."""

def facts(p):
    factorial, inverse_factorial, harmonic = [1]*p, [1]*p, [0]*p
    for i in range(1,p):
        factorial[i] = i*factorial[i-1] % p
        harmonic[i] = (harmonic[i-1]+pow(i,-1,p)) % p
    inverse_factorial[-1] = p-1
    for i in range(p-1,0,-1):
        inverse_factorial[i-1] = i*inverse_factorial[i] % p
    return factorial,inverse_factorial,harmonic


def modular_rank(matrix,p):
    entries = [row.copy() for row in matrix]
    rank = 0
    for column in range(len(matrix[0])):
        pivot = next((j for j in range(rank,len(entries)) if entries[j][column]),None)
        if pivot is None:
            continue
        entries[pivot],entries[rank] = entries[rank],entries[pivot]
        scale = pow(entries[rank][column],-1,p)
        normalized = [x*scale % p for x in entries[rank]]
        for j in range(rank+1,len(entries)):
            coefficient = entries[j][column]
            if coefficient:
                entries[j] = [(x-coefficient*y) % p for x,y in zip(entries[j],normalized)]
        rank += 1
        if rank == len(entries):
            break
    return rank


def pochhammer(start, count, p):
    result = 1
    for step in range(count):
        result = result*(start+step) % p
    return result


def direct(m,d,i,j,p,data):
    factorial,inverse_fac,harmonic = data
    offsets = (m+i,m+j,m)
    out = 0
    for x in range(d+1):
        weight = inverse_fac[d+x]*inverse_fac[d-x] % p
        for k in offsets:
            weight = weight*factorial[k+x]*factorial[k-x] % p
        log_derivative = sum(harmonic[k+x]-harmonic[k-x] for k in offsets)
        log_derivative -= harmonic[d+x]-harmonic[d-x]
        out = (out+(1 if not x else 2)*weight*(1+x*log_derivative)) % p
    return out


def transformed(m,d,i,j,p,data):
    factorial,_,_ = data
    b, n = m-d+1, 2*d
    mass = pow(factorial[n],-1,p)
    for offset in (m+i,m+j,m):
        mass = mass*factorial[offset-d]*factorial[offset+d] % p
    prefactor = mass*factorial[n]*pochhammer(-2*m-j-1,n,p) % p
    denominators = pochhammer(-m-j-d,n,p)*pochhammer(-m-d,n,p) % p
    prefactor = prefactor*pow(denominators,-1,p) % p
    ri = m+d+1+i
    f, out = 1,0
    for k in range(n+1):
        out = (out+f*ri*pow(ri-k,-1,p)) % p
        f = f*(b+j+k)*(b+k)*pow((2*b+j+k)*(k+1),-1,p) % p
    return prefactor*out % p


def hankel(m,d,p):
    b, n = m-d+1, 2*d
    assert p == 3*b+4*d+1
    moments = [0]*(2*d-1)
    weight = 1
    for k in range(n+1):
        mass = weight*pochhammer(2*b+d-1+k,3,p) % p
        power = 1
        for i in range(len(moments)):
            moments[i] = (moments[i]+mass*power) % p
            power = power*k % p
        weight = weight*(b+k)**2*pow((k+1)*(1-b-2*d+k),-1,p) % p
    return [moments[i:i+d] for i in range(d)]


def check(n,p,expected_rank):
    m,d = n//2-1,p-3*n//2-1
    data = facts(p)
    rows = [[direct(m,d,i,j,p,data) for j in range(d)] for i in range(d)]
    expected = [[transformed(m,d,i,j,p,data) for j in range(d)] for i in range(d)]
    assert rows == expected, (n,p,rows,expected)
    direct_rank = modular_rank(rows,p)
    assert direct_rank == modular_rank(hankel(m,d,p),p)
    assert direct_rank == expected_rank
    print(f'n={n}, p={p}: all {d*d} Whipple values agree, Hankel rank {direct_rank}/{d}',flush=True)


if __name__ == '__main__':
    for n,p,rank in [(16,29,4),(32,53,4),(32,59,10),(32,61,12),(176,277,11)]:
        check(n,p,rank)
