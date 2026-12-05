"""Exact joint budget certificate for all three upper square bands."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
BASE = run_path(str(ROOT / 'zeta7-euler-pure-six-eight-band-joint-check.py'))
REAL = run_path(str(ROOT / 'zeta7-euler-pure-six-high-shift-check.py'))
PROFILE = run_path(str(ROOT / 'zeta7-euler-seven-pair-height-profile-check.py'))


def verify():
    rmax, lag, shift = F(3,8),F('.0323'),F('.3427')
    assert lag+shift==rmax and shift>F(1,3)
    BASE['window_margins'](lag,shift,F('.166'),F('.1110'),eight_start=shift/3)

    seven = (F('.126'),F('.142'))
    eight_top = (F('.1147'),F('.124'))
    nine_top = (F('.1043'),F('.1110'))
    for x in seven:
        u = rmax-2*x
        assert max(lag,1-7*x,F(1,2)-3*x,F(3,4)-5*x)<u<x
        assert max(u,1-7*x,F(3,4)-5*x)<x and 2*x<shift<3*x
    for x in eight_top:
        u = rmax-2*x
        assert max(lag,1-8*x,F(3,4)-6*x,rmax-3*x,F(1,2)-4*x)<x<u
        assert u-lag<x and 2*x<shift<3*x
    for x in nine_top:
        u = rmax-3*x
        assert max(lag,1-9*x,F(3,4)-7*x)<u<x and 3*x<shift<4*x

    eight_low = (F('.1114'),F('.1141'))
    nine_low = (F('.1005'),F('.1041'))
    for nu,band in ((8,eight_low),(9,nine_low)):
        assert F(1,nu+1)<band[0]<band[1]<F(1,nu)
        for x in band:
            u = rmax-3*x
            assert lag<u<1-nu*x and 3*x<shift<4*x
            assert max(u,1-nu*x,F(3,4)-(nu-2)*x)<x
    lower_eight_width = eight_low[1]-eight_low[0]
    assert lower_eight_width==F('.0027')
    square_width = sum(b-a for a,b in (seven,eight_top,nine_top))
    assert square_width==F('.032')
    assert nine_top[1]-nine_top[0]-(F('.110')-F('.106'))==F('.0027')
    crt_width = F('.011')+F('.011')+F('.009')+F('.016')+(F('.124')-F(1,9))
    crt_width += F('.004')+F('.024')+F('.0036')+lower_eight_width+square_width
    assert crt_width<F('.127')

    profile = F('.07622')
    rank_intervals = PROFILE['verify_bound'](lag,profile,True)
    medium = profile+F('.0521')
    assert medium==F('.12832')

    fleft,fright = F('.225'),F('.249')
    corner = (1-lag)/4
    ell = lambda x: (rmax-x-max(lag,1-4*x))/2
    assert fleft<corner<fright
    assert (ell(fleft),ell(fright),ell(corner))==(F('.025'),F('.04685'),F('.0503875'))
    phase_start = 3*shift-1
    assert phase_start==F('.0281')
    auto_left,auto_right = F('.334'),F('.3425')
    assert F(1,3)<auto_left<auto_right<shift
    auto_width = auto_right-auto_left
    assert auto_width==F('.0085')
    common_first = lag+fright-fleft
    max_cost = common_first+auto_width-(ell(corner)-phase_start)**2/(6*ell(corner))
    assert phase_start<ell(corner)<3*rmax-1
    assert max_cost<F('.0632')
    extra_upper = F('.3578')-F('.349')
    assert shift<F('.349')<F('.3578')<rmax
    assert F('.0632')+common_first+extra_upper==F('.1283')<medium
    assert F('.1745')<F('.1820')<F('.1824')<F('.187')
    five_extra = F('.1824')-F('.1820')
    final_height = medium+five_extra
    assert F('.1283')+five_extra<F('.12872')==final_height

    a = 1-rmax
    z = lag/a
    assert PROFILE['exp_upper'](F('3.012'))<(a+lag)/lag
    assert F('3.012')*lag+a*(z-z*z/2)>F('.12875')>final_height
    REAL['envelope_bounds'](a,shift,F('.61119961'),F('.61119963'),200000,144316)
    assert BASE['exp_upper'](F('.69314'))<2
    assert F('.72158')*F('.69314')-final_height>F('.3714')

    savings = 7*(square_width-F('.0008')+F('.0027'))
    savings += common_first-F('.0552')+extra_upper-F('.0057')
    savings -= 3*(F('.0096')-auto_width)+7*(F('.003')-lower_eight_width)
    savings -= 7*(F('.3438')-shift)/2
    assert savings==F('.23225')
    savings += 3*five_extra
    assert savings==F('.23345')
    assert F(296575,90000)-savings==F(551129,180000)
    assert savings-(F('.3756')-F('.3714'))==F('.22925')

    mangoldt = phase_start/2-4*F(11,8)/(840*22)
    assert mangoldt-F(24,110000)>F('.0135')
    print(f'{rank_intervals} rank intervals verified; height .12872, decay .3714, cap 551129/180000')


if __name__=='__main__':
    verify()
