"""Check the hierarchy's exact budget, windows, and mixed physical supports."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


LOW=run_path(str(Path(__file__).with_name('zeta7-euler-pure-six-five-six-check.py')))
TRIPLE=LOW['TRIPLE']


def verify_windows(shift, six_end):
    sigma=F(3,8)
    rho=sigma-shift
    six_start=F(157,1000)
    crossings=(six_start,six_end,(1-shift)/6,(F(1,2)-shift)/3,F(1,6))
    count=0
    for x in crossings:
        if six_start<=x<=six_end:
            lower=max(shift,1-6*x,F(1,2)-3*x)
            upper=sigma-2*x
            t=(lower+upper)/2
            assert lower<t<upper and 2*x<rho
            assert F(1,2)<t+3*x<F(3,4)<t+5*x<1
            count+=1
    for x in (F(145,1000),F(156,1000)):
        assert max(shift,F(1,2)-3*x)<sigma-2*x<1-6*x
        assert 2*x<rho and x<F(5,32)
        count+=1
    for x in (F(106,1000),F(110,1000),(1-shift)/9):
        if F(106,1000)<=x<=F(110,1000):
            assert max(shift,1-9*x,F(3,4)-7*x)<sigma-3*x
            assert 3*x<rho
            count+=1
    for x in (F(1745,10000),F(187,1000)):
        assert shift<F(157,1000) and sigma-x>x and sigma+2*x<F(3,4)
        count+=1
    return count


def classified_physical_nodes():
    cases=((157,79,29,57,1,{'low':{2}}),
           (397,199,79,147,1,{'low':{2},'high':{3}}),
           (193,97,29,71,2,{'high':{3}}),
           (225,113,37,83,2,{'low':{2},'high':{3}}))
    total_nodes=0
    mixed=0
    for d,p,q,R,e,expected in cases:
        deleted,_,nodes=LOW['geometry'](d,p,q,R,e)
        primes=set(LOW['BASE']['primes_through'](d))
        by_kind={}
        node_values=[]
        for kind,t,shape,weight in nodes:
            assert weight%q
            assigned=[j for j in range(t,d+1,q) if j in deleted]
            assert len(assigned)==(d-t)//q+1-len(shape[0])
            assert all(j in primes or (j%2==0 and j//2 in primes) for j in assigned)
            by_kind.setdefault(kind,set()).add(len(assigned))
            node_values.append(t)
        assert by_kind==expected and len(node_values)==len(set(node_values))
        if len(by_kind)>1:
            # A finite interpolation direction with pair modes active and triple modes zero.
            vandermonde=[[pow(t,j,q) for j in range(len(nodes))]+[int(kind=='low')]
                         for kind,t,_,_ in nodes]
            polynomial=TRIPLE['solve'](vandermonde,q,len(nodes))
            phase=sum(sum(coefficient*pow(t,j,q) for j,coefficient in enumerate(polynomial))*weight
                      for kind,t,_,weight in nodes if kind=='high')
            assert phase%q==0
            mixed+=1
        total_nodes+=len(nodes)
    return total_nodes,mixed


def four_block_deficit():
    cases=(('0.0432','0.09','0.2384','0.2417','0.238','0.0029'),
           ('0.0415','0.091','0.2388','0.24245','0.2385','0.003'))
    for numbers in cases:
        shift,rank,high_lo,high_hi,low_hi,saving = map(F,numbers)
        low_lo=F('0.225')

        def length(x):
            return F(3,8)-x-max(shift,1-4*x)

        assert min(length(high_lo),length(high_hi))>rank
        assert high_hi-high_lo>saving
        assert 1-4*low_hi>shift
        assert length(low_hi)<rank
        deficit=(low_hi-low_lo)*(1-(length(low_lo)+length(low_hi))/(2*rank))
        assert deficit>saving
    assert F('0.1163')-F('0.0029')==F('0.1134')
    assert F('0.1165')-F('0.003')==F('0.1135')


if __name__=='__main__':
    widths=(F(60,1000),F(24,1000),F(125,10000),F(11,1000))
    triple_only=F(32,1000)+2*F(11,1000)
    assert (sum(widths)+F(88,10000),triple_only+F(88,10000))==(F(1163,10000),F(628,10000))
    assert (sum(widths)+F(9,1000),triple_only+F(9,1000))==(F(1165,10000),F(63,1000))
    assert F(27,1000)<F(628,10000)<F(1163,10000)
    endpoints=verify_windows(F(432,10000),F(1658,10000))+verify_windows(F(415,10000),F(166,1000))
    nodes,mixed=classified_physical_nodes()
    four_block_deficit()
    print(f'{endpoints} rational endpoint checks, {nodes} actual physical support nodes, '
          f'{mixed} mixed-row phases and 2 rational four-block deficits.')
