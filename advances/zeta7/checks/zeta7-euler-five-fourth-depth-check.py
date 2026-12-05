"""Exact seventh-jet and one-step fourth-depth checks for the five-block kernel."""

from pathlib import Path
from runpy import run_path


FIVE=run_path(str(Path(__file__).with_name('zeta7-euler-five-third-digit-check.py')))
OLD, THREE, TRIPLE, FIELD, W, COEFFS, ADD, SCALE, NUMERATOR, SOLVE=(
    FIVE[n] for n in ('OLD','THREE','TRIPLE','FIELD','W','COEFFS','ADD','SCALE','NUMERATOR','SOLVE'))


def check_head(args):
    d,p,q,r,L,H=args
    R=r+L+H-1
    kept,_,_,seed,_,unit_scalar,deepest=OLD['locally'](*args)
    modulus=q**5
    inv_unit=pow(TRIPLE['unit_denominator'](kept,q),-1,modulus)
    numerators=[NUMERATOR(kept,k,1,modulus,8) for k in range(R+1)]
    axes=[[0]*j+[p*p]+[0]*(L+H-1-j) for j in range(L,L+H)]

    def physical(P):
        out=[FIELD.zero]*8
        for k,a in enumerate(COEFFS(r,P)):
            out=[ADD(v,SCALE(W[k%6],a*b*inv_unit,modulus),modulus)
                 for v,b in zip(out,numerators[k])]
        return out

    axis_images=[physical(a) for a in axes]

    def solve_jets(base,powers,scale):
        image=physical(base)
        rows=[]
        for degree,exp in enumerate(powers,1):
            assert all(a%q**min(exp,scale)==0 for a in image[degree])
            if exp<=scale:
                continue
            precision=q**(exp-scale)
            normalize=modulus//precision
            for j in range(2):
                target=(-image[degree][j]//q**scale)%precision
                rows.append([normalize*(v[degree][j]%precision) for v in axis_images]+
                            [normalize*target])
        if deepest and scale==0:
            def second_unit(P):
                coeffs=COEFFS(r-q,P)
                return sum(sigma*sum(a*pow(t-j,-3,q) for j,a in enumerate(coeffs))
                           for t,sigma in deepest)%q
            for unit_moment in (unit_scalar,second_unit):
                rows.append([q**4*unit_moment(a) for a in axes]+[q**4*(-unit_moment(base)%q)])
        solution=SOLVE(rows,H,q,modulus)
        result=THREE['combine'](base,axes,[q**scale*a for a in solution])
        assert all(c%q**e==0 for pair,e in zip(physical(result)[1:],powers) for c in pair)
        return result

    # First add G7 mod q while keeping the earlier compact and sixth-jet conditions.
    seventh_ready=solve_jets(seed,(5,4,3,2,1,1,1),0)
    # Add q times a third-digit direction. It keeps G7 and both unit gates.
    improved=solve_jets(seventh_ready,(5,4,4,3,2,2,1),1)
    if deepest:
        assert not unit_scalar(improved)
        assert FIVE['second_unit_moment'](kept,COEFFS(r,improved),q,2)==FIELD.zero
    depths=OLD['exact_head_depths'](kept,q,5,[COEFFS(r,a) for a in (seed,seventh_ready,improved)],
                                    cutoff=4)
    assert depths==[7,5,4],(args,depths)
    print('actual fifth-block head with seventh jet and one q-lift',args,'depths',depths,flush=True)


if __name__=='__main__':
    FIVE['check_dense'](71,75,14,60,jet7=True)
    FIVE['check_dense'](79,91,12,45,jet7=True)
    check_head((397,199,71,105,14,30))
    check_head((397,199,79,99,12,37))
