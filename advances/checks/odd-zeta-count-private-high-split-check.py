"""Conditional high and private costs with two ordered thresholds."""

from bisect import bisect_left,bisect_right
from fractions import Fraction as F
from functools import lru_cache
from math import ceil,floor,prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
OUTPUTS = HERE
LOW=run_path(str(OUTPUTS/"odd-zeta-count-low-threshold-check.py"))
WEIGHTED,BASE,OVERLAP,JOINT=(LOW[k] for k in ("WEIGHTED","BASE","OVERLAP","JOINT"))
CAP_PRIMES,TRIM=LOW["CAP_PRIMES"],LOW["TRIM_PRIMES"]


class HighTail:
    """The finite upper tail is evaluated through three partial moments."""

    def __init__(self,cap,primes):
        self.cap=cap
        self.primes=primes
        self.masks=LOW["shared_masks"](cap,primes)
        masks = list(WEIGHTED["masks"](TRIM))
        self.pair_mean=JOINT["tail_mean_lower"](TRIM)
        self.high_profile=self.profile(
            (f*LOW["endpoint"](active,cap,primes,2),rho/f)
            for active,rho,f in masks)
        self.raw_profile=self.profile(
            (f*LOW["endpoint"](active,cap,primes),rho/f)
            for active,rho,f in masks)
        self.shared_lower_profile=self.profile(
            (f*self.pair_mean*LOW["endpoint"](active,cap,primes,2),rho/(f*self.pair_mean))
            for active,rho,f in masks)
        tail=[p for p in BASE["BASE"]["odd_primes"](997) if p not in TRIM]
        mean=prod(1-F(1,p*p) for p in tail)
        second=prod(1-F(2,p*p)+F(1,p**3) for p in tail)
        scale=10**12
        self.mean_hi=F(ceil(scale*mean),scale)
        self.mean_lo=F(floor(scale*mean),scale)
        self.second_hi=F(ceil(scale*second),scale)
        self.conditional_mean=JOINT["tail_mean_lower"](primes)
        self.pair_density=prod(1-F(1,p) for p in TRIM)

    @staticmethod
    def profile(edges):
        values=sorted(edges)
        abscissae=tuple(a for a,_ in values)
        suffix=[(F(0),F(0),F(0)) for _ in range(len(values)+1)]
        for j in range(len(values)-1,-1,-1):
            a,rho=values[j]
            suffix[j]=tuple(acc+rho*a**degree for degree,acc in enumerate(suffix[j+1]))
        return abscissae,suffix

    @staticmethod
    def moments(profile,mu):
        abscissae,suffix=profile
        return suffix[bisect_right(abscissae,mu)]

    @lru_cache(None)
    def high_moments(self,mu):
        return self.moments(self.high_profile,mu)

    def envelope(self,moments,mu):
        s0,s1,s2=moments
        raw=(s2-2*mu*s1+mu**2*s0)/2
        derivative=(s2-mu**2*s0)/2
        rem=(s2+2*mu*s1+mu**2*s0)/8
        assert raw>=0 and derivative>=0 and rem>=0
        upper_linear=self.mean_hi*raw
        upper_quadratic=raw-(1-self.mean_hi)*derivative+rem*(1-2*self.mean_lo+self.second_hi)
        return min(upper_linear,upper_quadratic)

    @lru_cache(None)
    def excess(self,mu):
        return self.envelope(self.high_moments(mu),mu)

    @lru_cache(None)
    def private_excess(self,l):
        upper=self.envelope(self.moments(self.raw_profile,l),l)
        s0,s1,s2=self.moments(self.shared_lower_profile,l)
        lower=(s2-2*l*s1+l*l*s0)/2
        assert upper>=lower>=0
        return upper-lower

    @lru_cache(None)
    def support_rows(self,mesh):
        rows=[]
        for active,rho,f,upper in self.masks:
            endpoints=sorted((LOW["endpoint"](active,self.cap,self.primes,a)
                              for a in range(1,mesh+1)),reverse=True)
            rows.append((rho,f,upper,tuple(endpoints)))
        return tuple(rows)

    @lru_cache(None)
    def partial_ends(self,v,q,mesh):
        ends=[]
        for rho,f,upper,endpoints in self.support_rows(mesh):
            end=min(upper,v)
            if q is not None:
                end=min(end,endpoints[q])
            ends.append((rho,f,end))
        return tuple(ends)

    def excluded(self,mu,choice,mesh):
        s0,s1,s2=self.low_moments(mu,choice,mesh)
        return (s2-2*mu*s1+mu**2*s0)/2

    @lru_cache(None)
    def low_moments(self,mu,choice,mesh):
        if choice is None or choice[0]<=mu:
            return (F(0),F(0),F(0))
        terms=[]
        for rho,f,end in self.partial_ends(*choice,mesh):
            weight=f*self.conditional_mean
            a=weight*end
            if a>mu:
                terms.append((a,rho/weight))
        return tuple(sum(density*a**j for a,density in terms) for j in range(3))

    @lru_cache(None)
    def charge(self,r,mu,choice,mesh):
        s0,s1,_=self.high_moments(mu)
        l0,l1,_=self.low_moments(mu,choice,mesh)
        variance=1-2*self.mean_lo+self.second_hi
        linear=(self.mean_hi*s0-l0,self.mean_hi*s1-l1)
        quadratic=((2-self.mean_hi+variance/4)*s0-l0,(1-variance/4)*s1-l1)
        choices={mu}
        for curvature,minus_gradient in (linear,quadratic):
            if curvature>0:
                choices.add(min(self.cap,max(F(0),(minus_gradient-r)/curvature)))
        losses=[]
        for threshold in choices:
            loss=threshold*r+self.excess(threshold)-self.excluded(threshold,choice,mesh)
            losses.append((loss,threshold))
        return min(losses)

    @lru_cache(None)
    def paired_saving(self,l,mu):
        def saving(weight,threshold):
            left,right=F(1,3),min(self.cap,F(1,2))
            if left>=right:
                return F(0)
            integral=JOINT["hinge_integral"]
            if mu>threshold:
                return integral(weight*self.pair_mean,mu,left,right)
            return max(F(0),2*integral(weight*self.pair_mean,threshold,left,right)
                       -integral(weight,2*threshold-mu,left,right))
        return self.pair_density*(saving(F(1),l)+saving(F(1,2),l/2))

    @lru_cache(None)
    def split_pair_saving(self,l,mu):
        assert l>=mu
        left,right=F(1,3),min(F(1,2),self.cap)
        if left>=right:
            return F(0)
        integral=JOINT["hinge_integral"]

        def saving(weight,threshold):
            cutoff=max(mu,threshold)
            return max(F(0),integral(weight*self.pair_mean,cutoff,left,right)
                       -integral(weight,cutoff+l-mu,left,right))

        return self.pair_density*(saving(F(1),l)+saving(F(1,2),l/2))


def rank_certificate(cap,primes,gamma,z_lo,z_all_hi,mesh,joint=True,one_penalty=True,split=True,
                     interpolate=True,refinement_floor=F(9,50),half_slope_support=False,
                     *,extra_refinement_floor=None,extra_refinement_depth=18,depth_limit=42):
    tail=HighTail(cap,primes)
    geometry=LOW["geometry"](cap,primes,gamma)
    ratio=z_all_hi/z_lo
    shared=ratio*geometry["shared_shape"]
    lines=OVERLAP["tail_zero_envelope"](cap,primes,gamma,z_lo)
    private_lines=LOW["private_envelope"](cap,primes,gamma,z_lo)
    assert all(slope>0 for _,slope in private_lines)
    seam = None
    if half_slope_support:
        intercept = max(constant for constant,slope in private_lines if slope == F(1,2))
        seam = 2*(shared-intercept)
    pieces=list(geometry["high_profile"](gamma,shared))
    assert pieces[0][0]==0 and pieces[-1][1]==shared
    support=LOW["support_costs"](cap,primes,mesh)
    moments=LOW["support_low_moments"](cap,primes,mesh)
    spacing=WEIGHTED["spacing"](gamma)
    small_gain=1-gamma*cap/z_lo
    reserve=F(1,10**8)
    assert small_gain>0

    @lru_cache(None)
    def offset(x,private=False):
        return max(intercept+slope*x for intercept,slope in (private_lines if private else lines))

    @lru_cache(None)
    def threshold(y):
        for left,right,loss,_ in pieces:
            if left<=y<=right:
                mu=(loss[1]+2*loss[2]*y)/gamma
                assert 0<=mu<=cap
                return mu
        raise AssertionError(y)

    low_mass=geometry["low_mass"]
    direct_radius=geometry["cardinality_cutoff"]

    @lru_cache(None)
    def cutoff(x,y,refine_from=refinement_floor):
        budget=gamma*(1-x)-reserve
        assert budget>0
        r=gamma*y
        v=y/BASE["EVALUATE"](spacing,x)
        best=(low_mass(v),(v,None))
        paired=best if v<=F(1,3) else None
        for index,((v,excess),row) in enumerate(zip(support,moments)):
            for q in reversed(range(len(row))):
                use_refinement=interpolate and refine_from<=v<=F(9,20) and index>0
                lower=moments[index-1][q] if use_refinement else row[q]
                is_paired=joint and (q>=2 or v<=F(1,3))
                if lower>=best[0] and (not is_paired or (paired is not None and lower>=paired[0])):
                    continue
                cost=excess[q] if q<len(excess) else F(0)
                slack=budget-q*r-cost
                if seam is not None:
                    # Points not yet covered by the full-shared estimate
                    # satisfy x + 2*y <= seam, even in a straddling box.
                    if q >= 2:
                        slack = max(slack, gamma*(1-seam-(q-2)*y)-reserve-cost)
                    elif q == 1:
                        slack = max(slack, gamma*(1-(x+seam)/2)-reserve-cost)
                if slack<0:
                    continue
                if use_refinement:
                    radius=refined_radius(v-F(1,mesh),v,q,slack)
                    weight=variable_low(radius,q)
                else:
                    radius,weight=v,row[q]
                if weight<best[0]:
                    best=(weight,(radius,q))
                if is_paired and (paired is None or weight<paired[0]):
                    paired=(weight,(radius,q))
        return best,paired

    @lru_cache(None)
    def raw_tail(q):
        counts={F(0):F(0),F(1,2):F(0)}
        for rho,_,_,endpoints in tail.support_rows(mesh):
            for endpoint in endpoints[q:]:
                endpoint=min(F(1,2),endpoint)
                counts[endpoint]=counts.get(endpoint,F(0))+rho
        edges=sorted(counts)
        mass=first=F(0)
        tails=[]
        for a in reversed(edges):
            tails.append((mass,first))
            mass+=counts[a]
            first+=a*counts[a]
        tails.reverse()
        negative=[a*mass-first for a,(mass,first) in zip(edges,tails)]
        assert all(a<=b for a,b in zip(negative,negative[1:]))
        return edges,tails,negative

    @lru_cache(None)
    def refined_radius(v0,v1,q,slack):
        edges,tails,negative=raw_tail(q)

        def cost(v):
            mass,first=tails[bisect_right(edges,v)-1]
            return first-mass*v

        target=cost(v1)+slack
        if cost(v0)<=target:
            return v0
        idx=bisect_left(negative,-target)-1
        mass,first=tails[idx]
        v=(first-target)/mass
        assert v0<=v<=v1 and cost(v)==target
        return v

    @lru_cache(None)
    def low_profile(q):
        adjustment=prod(1-F(1,p*p) for p in primes)
        counts={F(0):F(0)}
        for density,weight,shared,endpoints in tail.support_rows(mesh):
            endpoint=min(shared,max(endpoints[q],F(1,mesh+1)))
            counts[endpoint]=counts.get(endpoint,F(0))+density*weight/adjustment
        knots=sorted(counts)
        mass=sum(counts.values())
        saturated=F(0)
        profiles=[]
        for endpoint in knots:
            mass-=counts[endpoint]
            saturated+=counts[endpoint]*endpoint**2
            profiles.append((mass,saturated))
        return knots,profiles

    @lru_cache(None)
    def variable_low(v,q):
        knots,profiles=low_profile(q)
        mass,saturated=profiles[bisect_right(knots,v)-1]
        return saturated+mass*v**2

    @lru_cache(None)
    def paired_offset(x,mu):
        return max(intercept+slope*x+tail.paired_saving(cap*i/90,mu)/z_lo
                   for i,(intercept,slope) in enumerate(lines))

    @lru_cache(None)
    def split_offset(x,mu,paired=False):
        candidates=[cap*i/90 for i in range(91) if cap*i/90>=mu]
        candidates.append(mu)
        return max(x-(l*gamma*x+tail.private_excess(l)
                      -(tail.split_pair_saving(l,mu) if paired else 0))/z_lo
                   for l in candidates)

    def pairs_are_high(choice):
        v,q=choice
        return v<=F(1,3) or (q is not None and q>=2)

    right=next(F(i,1000) for i in range(1,1000) if offset(F(i,1000),True)>shared)
    spacing_lower=BASE["EVALUATE"](spacing,right)
    bottom=min(F(1,100),small_gain*spacing_lower**2/(2*ratio))
    assert 0<bottom<shared and gamma*(1-right)>reserve
    pending=[(F(0),right,bottom,shared,0)]
    accepted=skipped=paired_boxes=conditional_boxes=one_boxes=split_boxes=depth_max=0
    extra_boxes=0
    minimum=F(1)
    while pending:
        x0,x1,y0,y1,depth=pending.pop()
        private=offset(x0,True)
        if private+y0>=shared or x0+y0>=1:
            skipped+=1
            continue
        y1=min(y1,shared-private,1-x0)
        (low,choice),paired=cutoff(x1,y1)
        v=direct_radius(y0)
        if low_mass(v)<low:
            low,choice=low_mass(v),(v,None)
        mu=threshold(y0)
        harm,selected_mu=tail.charge(gamma*y0,mu,choice,mesh)
        gain=offset(x0)+y0-harm/z_lo-ratio*low
        if gain>0:
            conditional_boxes+=int(tail.excluded(selected_mu,choice,mesh)>0)
        if gain<=0 and one_penalty:
            gain=max(gain,offset(x0+y0)-ratio*low)
            one_boxes+=int(gain>0)
        if gain<=0 and split:
            gain=max(gain,split_offset(x0,selected_mu,pairs_are_high(choice))+y0-harm/z_lo-ratio*low)
            split_boxes+=int(gain>0)
        if gain<=0 and joint and paired is not None:
            amount,paired_choice=paired
            charged,selected_mu=tail.charge(gamma*y0,mu,paired_choice,mesh)
            gain=max(gain,paired_offset(x0,selected_mu)+y0-charged/z_lo-ratio*amount)
            if split:
                gain=max(gain,split_offset(x0,selected_mu,True)+y0-charged/z_lo-ratio*amount)
            paired_boxes+=int(gain>0)
        if gain<=0 and extra_refinement_floor is not None and depth>=extra_refinement_depth:
            extra_best,extra_paired=cutoff(x1,y1,extra_refinement_floor)
            extra_choices=(extra_best,) if extra_paired is None else (extra_best,extra_paired)
            for amount,alternative in extra_choices:
                charged,price=tail.charge(gamma*y0,mu,alternative,mesh)
                high_pairs=pairs_are_high(alternative)
                shared_gain=y0-charged/z_lo-ratio*amount
                gain=max(gain,offset(x0)+shared_gain)
                if one_penalty:
                    gain=max(gain,offset(x0+y0)-ratio*amount)
                if split:
                    gain=max(gain,split_offset(x0,price,high_pairs)+shared_gain)
                if joint and high_pairs:
                    gain=max(gain,paired_offset(x0,price)+shared_gain)
                if gain>0:
                    extra_boxes+=1
                    break
        if gain>0:
            accepted+=1
            depth_max=max(depth_max,depth)
            minimum=min(minimum,gain)
            continue
        assert depth<depth_limit,(float(x0),float(x1),float(y0),float(y1),float(gain))
        if (x1-x0)*shared>=y1-y0:
            center=(x0+x1)/2
            pending.extend(((x0,center,y0,y1,depth+1),(center,x1,y0,y1,depth+1)))
        else:
            center=(y0+y1)/2
            pending.extend(((x0,x1,y0,center,depth+1),(x0,x1,center,y1,depth+1)))
    print("Boxes",accepted,skipped,"paired",paired_boxes,"conditional",conditional_boxes,
          "one penalty",one_boxes,"split penalties",split_boxes,"depth",depth_max,
          "margin",float(minimum),flush=True)
    if extra_refinement_floor is not None:
        print("Boxes closed by the additional support cutoffs",extra_boxes,flush=True)


def counting_constants(cap,primes):
    count,z_factor,w_factor=WEIGHTED["moment_factors"](cap,primes)
    arctan=BASE["LIMIT"]["arctan_bounds"]
    a5,a239=arctan(F(1,5)),arctan(F(1,239))
    pi_lo,pi_hi=16*a5[0]-4*a239[1],16*a5[1]-4*a239[0]
    return count,z_factor,w_factor,pi_lo,pi_hi


def coefficient_bounds(gamma,constants):
    count,z_factor,w_factor,pi_lo,pi_hi=constants
    z_all_lo,z_all_hi=3/pi_hi**2,3/pi_lo**2
    _,(psi_lo,psi_hi)=BASE["BASE"]["euler_intervals"](10_000_000)
    w_lo,w_hi=F(5,24)*w_factor*psi_lo,F(5,24)*w_factor*psi_hi
    v_lo,v_hi=(z_factor*z_all_lo)**2/gamma-w_hi,(z_factor*z_all_hi)**2/gamma-w_lo
    assert 0<v_lo<=v_hi
    return (count-gamma)**3*3*pi_lo**2/(16*v_hi),(count-gamma)**3*3*pi_hi**2/(16*v_lo)


def certify(cap,gamma,lower,upper,mesh=80,primes=CAP_PRIMES,joint=True,one_penalty=True,split=True,
            interpolate=True,refinement_floor=F(9,50),half_slope_support=False,
            *,extra_refinement_floor=None,extra_refinement_depth=18,depth_limit=42):
    constants=counting_constants(cap,primes)
    _,z_factor,_,pi_lo,pi_hi=constants
    z_all_lo,z_all_hi=3/pi_hi**2,3/pi_lo**2
    scale=10**12
    rank_certificate(cap,primes,gamma,F(floor(scale*z_factor*z_all_lo),scale),
                     F(ceil(scale*z_all_hi),scale),mesh,joint,one_penalty,split,interpolate,
                     refinement_floor,half_slope_support,
                     extra_refinement_floor=extra_refinement_floor,
                     extra_refinement_depth=extra_refinement_depth,depth_limit=depth_limit)
    c_lo,c_hi=coefficient_bounds(gamma,constants)
    assert lower**3<c_lo<c_hi<upper**3
    print("Coefficient interval",float(c_lo)**(1/3),float(c_hi)**(1/3),flush=True)


if __name__=="__main__":
    certify(F(431,1000),F(16661,50000),F(17250327,10000000),F(17250330,10000000),
            primes=(2,3,5,7,11,13),refinement_floor=F(1,10))
