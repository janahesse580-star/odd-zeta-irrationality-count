"""Check the four-block third compact digit and exact denominator depth."""

from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
DATA = run_path(str(ROOT / 'zeta7-euler-pure-six-four-block-hensel-check.py'))
SHAPES = run_path(str(ROOT / 'zeta7-euler-pure-six-seven-nine-next-check.py'))
TRIPLE, FIELD, BASE = (DATA[k] for k in ('triple','field','base'))
SECOND = DATA['second']


def check_shape_rank():
    def pair(roots,e,shift=0):
        directions = []
        for phase in (0,1):
            poly = SHAPES['integer_shape']((roots,phase,e,shift))+[(0,0)]*4
            directions.append(sum(poly[1:5],()))
        return directions

    v = pair((0,1,2),1)+pair((0,1,3),1)
    d = pair((0,1,2,3),1)
    determinant = SHAPES['determinant']
    for roots,expected in (((0,1,2),36),((0,1,3),52)):
        det = determinant(v+d+pair(roots,0,1))
        assert abs(det)==expected,det
        print('third digit shape determinant',roots,det)


def congruence_solve(rows, target, prime, power):
    if not rows:
        return []
    length = len(rows[0])
    if not length:
        assert all(b % prime**power==0 for b in target)
        return []
    modulus = prime**power
    pivot = next(((i,j) for i,row in enumerate(rows)
                  for j,a in enumerate(row) if a%prime),None)
    if pivot is None:
        assert all(b%prime==0 for b in target)
        if power==1:
            return [0]*length
        return congruence_solve([[a//prime for a in row] for row in rows],
                                [b//prime for b in target],prime,power-1)
    r,c = pivot
    inverse = pow(rows[r][c],-1,modulus)
    leading = [x*inverse%modulus for x in rows[r]]
    right = target[r]*inverse%modulus
    system, values = [], []
    for i,row in enumerate(rows):
        if i!=r:
            system.append([(a-row[c]*b)%modulus for j,(a,b) in enumerate(zip(row,leading)) if j!=c])
            values.append((target[i]-row[c]*right)%modulus)
    rest = congruence_solve(system,values,prime,power) if system else [0]*(length-1)
    result = rest[:c]+[0]+rest[c:]
    result[c] = (right-sum(a*b for a,b in zip(result,leading)))%modulus
    assert all((sum(a*b for a,b in zip(row,result))-value)%modulus==0
               for row,value in zip(rows,target))
    return result


def check_actual_head():
    d,p,q,r,L,H = 325,163,79,94,8,19
    R = r+L+H-1
    deleted,kept,*_ = DATA['four_block_data'](d,p,q,r,L,H)
    modulus = q**5
    u = TRIPLE['product_mod']((j//q if j%q==0 else j for j in kept),modulus)
    unit = pow(u,-1,modulus)
    columns = []
    for k in range(R+1):
        coeffs = [1,0,0,0,0]
        for j in kept:
            a=j-k
            coeffs=[a*coeffs[0]%modulus]+[
                (a*coeffs[i]-q*coeffs[i-1])%modulus for i in range(1,5)]
        phase=SHAPES['W'][k%6]
        columns.append([tuple(v*c*unit%modulus for v in phase) for c in coeffs[1:]])

    def compact(polynomial):
        shifts = TRIPLE['coeffs'](r,polynomial)
        folded = [[0,0] for _ in range(4)]
        for a,column in zip(shifts,columns):
            for j,pair in enumerate(column):
                for i,v in enumerate(pair):
                    folded[j][i]=(folded[j][i]+a*v)%modulus
        values=sum(folded,[])
        assert all(c%q**2==0 for c in values)
        return [c//q**2 for c in values]

    unit_mod = q*q
    base_unit = pow(SECOND['prod_unit_mod'](kept,q,unit_mod),-1,unit_mod)
    unit_values = []
    for k in range(q+R):
        terms = SECOND['numerator'](kept,k,q,unit_mod**2,4)
        assert all(x%unit_mod==0 for x in terms)
        unit_values.append([x//unit_mod*base_unit%unit_mod for x in terms])
    unit_columns=[]
    for k in range(R+1):
        moment=FIELD.zero
        for b in range(1,q):
            inverse=pow(b,-1,unit_mod)
            value=SECOND['mulpoly']([(x,0) for x in unit_values[b+k]],
                                   [(inverse,0),(-q*inverse**2,0)],unit_mod)
            term=SECOND['abel'](value,q,0,unit_mod)
            moment=SECOND['add'](moment,SECOND['multiply'](SHAPES['W'][(b+k)%6],term,unit_mod),unit_mod)
        unit_columns.append(moment)
    physical=[]
    for k in range(R+1):
        terms=SECOND['numerator'](kept,k,1,unit_mod,6)
        physical.append([SECOND['scale'](SHAPES['W'][k%6],base_unit*x,unit_mod)
                         for x in terms[4:6]])

    residues=[]
    for t in range(1,q):
        roots=tuple((j-t)//q for j in kept if j%q==t)
        if len(roots)==2:
            poly=SHAPES['integer_shape']((roots,0,0,0))
            moment=SECOND['abel'](poly,q,0,q)
            sigma=TRIPLE['product_mod']((j-t for j in kept if j%q!=t),q)*base_unit%q
            coeff=SECOND['scale'](SECOND['multiply'](SHAPES['W'][t%6],moment,q),-sigma,q)
            residues.append((t,coeff))

    def extra_rows(polynomial):
        result=compact(polynomial)
        shifts=TRIPLE['coeffs'](r,polynomial)
        m=tuple(sum(a*row[i] for a,row in zip(shifts,unit_columns))%unit_mod for i in range(2))
        assert all(c%q==0 for c in m)
        shorter=TRIPLE['coeffs'](r-q,polynomial)
        predicted=FIELD.zero
        for t,coeff in residues:
            derivative=-sum(a*pow(t-v,-2,q) for v,a in enumerate(shorter) if v!=t)%q
            predicted=SECOND['add'](predicted,SECOND['scale'](coeff,derivative,q),q)
        assert tuple(c//q for c in m)==predicted,(m,predicted)
        result.extend(q*c for c in m)
        result.extend(q*sum(a*entry[0][i] for a,entry in zip(shifts,physical))%modulus
                      for i in range(2))
        result.extend(q*q*sum(a*entry[1][i] for a,entry in zip(shifts,physical))%modulus
                      for i in range(2))
        return result

    seed=[1]+[0]*(L+H-1)
    axes=[[p*p*int(i==k) for i in range(L+H)] for k in range(L,L+H)]
    matrix=[list(row) for row in zip(*(compact(axis) for axis in axes))]
    values=compact(seed)
    heads=[]
    for power in (2,3):
        mod=q**power
        lift=congruence_solve([[a%mod for a in row] for row in matrix],
                              [-b%mod for b in values],q,power)
        repaired=[a+sum(v*axis[i] for v,axis in zip(lift,axes))
                  for i,a in enumerate(seed)]
        assert all(c%mod==0 for c in compact(repaired))
        head=BASE['exact_head'](d,r,FIELD,deleted,TRIPLE['coeffs'](r,repaired))
        heads.append(-TRIPLE['valuation'](head,q))
    assert heads[0]==7 and heads[1]<=5,heads
    print('exact d325 q79, compact square then cube, head depths:',heads)
    newer=[list(row) for row in zip(*(extra_rows(axis) for axis in axes))]
    extras=extra_rows(seed)
    lift=congruence_solve(newer,[-b%q**3 for b in extras],q,3)
    repaired=[a+sum(v*axis[i] for v,axis in zip(lift,axes))
              for i,a in enumerate(seed)]
    assert all(c%q**3==0 for c in extra_rows(repaired))
    head=BASE['exact_head'](d,r,FIELD,deleted,TRIPLE['coeffs'](r,repaired))
    depth=-TRIPLE['valuation'](head,q)
    assert depth<=4,depth
    print('exact additional physical and unit rows: depth',depth)


if __name__=='__main__':
    check_shape_rank()
    check_actual_head()
