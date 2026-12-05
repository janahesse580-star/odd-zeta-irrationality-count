"""Exact middle-rank derivative support costs on proposed three-block windows."""

from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
WIDE = run_path(str(ROOT / 'zeta7-euler-wide-block-profile-check.py'))
G3, PAIR = WIDE['G3'], WIDE['PAIR']
ZERO = (F(0),)*3
ADD, INCLUDE, SCALE = (PAIR[n] for n in ('add','include','scale'))


def fifth_lower_character_check():
    joint=G3['JOINT']
    shape=joint['LOCAL']['integer_shape']
    basis=joint['row_basis']
    def vector(mode):
        P=(shape(mode)+[(0,0)]*5)[1:5]
        return sum(P,())
    S=[vector(((0,)*(j+1)+(1,),rho,1,0)) for j in range(3) for rho in (0,1)]
    assert len(basis(S,8))==6
    derivative=[]
    for I,rho in (((0,1,2),4),((0,1,3),3)):
        assert len(basis(S+[vector((I,rho,1,0))],8))==6
        assert len(basis(S+[vector(((0,)+I,rho,1,0))],8))==6
        derivative.append(vector((I,(rho+1)%6,0,1)))
    assert len(basis(S+derivative,8))==8


def events_with_derivative(lag, lo, hi, *, exact_five=True, extra=()):
    events = G3['SMALL']['medium_events'](lag) if lag>F('.04') else PAIR['create_events'](lag,True)
    ordinary = [(F(3),F('-.75')),(F(-1),F(3,8)-lag),(F(2),-F(3,8)-lag)]
    for a,b in ((G3['LEFT'],G3['OLD_LEFT']),(G3['OLD_RIGHT'],G3['RIGHT'])):
        INCLUDE(events,a,b,ordinary)
    INCLUDE(events,G3['BASE']['LEFT'],G3['BASE']['RIGHT'],[(F(3),F('-.75'))])
    augmented = [(F(3*k-j),-F(3*k,4)+j*(F(3,8)-lag)) for k in range(3) for j in range(2)]
    for left,right in ((lo,hi),*extra):
        if left==right:
            continue
        replaced = defaultdict(lambda:ZERO)
        INCLUDE(replaced,left,right,ordinary)
        for cut,poly in replaced.items():
            events[cut] = ADD(events[cut],SCALE(poly,-1))
        INCLUDE(events,left,right,augmented)
    fl,fr=F('.1745'),F('.187')
    old_five=defaultdict(lambda:ZERO)
    INCLUDE(old_five,fl,fr,[(F(6*k),F(-k)) for k in (1,2,3)])
    for cut,poly in old_five.items():
        events[cut] = ADD(events[cut],SCALE(poly,-1))
    if exact_five:
        INCLUDE(events,fl,fr,[(F(6*k),F(-k)) for k in range(1,7)])
    else:
        for k,m in ((1,1),(2,-1),(5,5),(6,1)):
            PAIR['area_event'](events,fl,fr,(F(6*k),F(-k)),(F(6*m),F(-m)))
        widths=defaultdict(lambda:ZERO)
        for k,sign in ((2,1),(5,-1)):
            PAIR['area_event'](widths,fl,fr,(F(6*k),F(-k)),(F(0),F(sign)))
        for cut,(c0,c1,c2) in widths.items():
            assert c2==0
            events[cut] = ADD(events[cut],(F(0),c0,c1))
    return events


if __name__=='__main__':
    fifth_lower_character_check()
    parameters = (
        (F('.039'),F('.267'),F('.2912'),F('.09143'),F('.08465')),
        (F('.0414'),F('.2675'),F('.2918'),F('.09039'),F('.0833')),
    )
    for lag,early,late,full_bound,two_bound in parameters:
        maximum,where=WIDE['sample_max'](events_with_derivative(
            lag,G3['LEFT'],G3['RIGHT'],exact_five=False))
        print(lag,'old five, full three derivative',maximum,where,flush=True)
        full=events_with_derivative(lag,G3['LEFT'],G3['RIGHT'])
        outer=events_with_derivative(lag,G3['LEFT'],early,extra=((late,G3['RIGHT']),))
        for label,events,bound in (('full',full,full_bound),('two tails',outer,two_bound)):
            cells=WIDE['check_exact_bound'](events,bound)
            print(lag,label,'bound',float(bound),'cells',cells,flush=True)
    trimmed=events_with_derivative(F('.0414'),G3['LEFT'],F('.26708'),
                                   extra=((F('.2918'),G3['RIGHT']),))
    width=F('.26708')-G3['LEFT']+G3['RIGHT']-F('.2918')
    assert width==F('.03748')
    cells=WIDE['check_exact_bound'](trimmed,F('.08321'))
    print('trimmed depth-two two tails',width,'bound .08321','cells',cells,flush=True)
