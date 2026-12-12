'use strict';
// Node.js. Independent audit of the final 8-prime coefficient.
// All endpoints printed below are integers in units of 10^-60.
const assert = require('node:assert/strict');
const digits = 60, D = 10n ** BigInt(digits);
const up = (n, d) => (n + d - 1n) / d; // nonnegative numerator
const dec = n => (n < 0n ? '-' + dec(-n) :
    String(n / D) + '.' + String(n % D).padStart(digits, '0'));
const report = (s, a, b) => console.log(s, dec(a), ...(b == null ? [] : [dec(b)]));
const primes = [2n,3n,5n,7n,11n,13n,17n,19n];
const gamma = 330480387709n * D / 10n**12n, cap = 396157n*D/1000000n;
const prod = f => primes.reduce((a, p) => a * f(p), 1n);

function atan(q, n) {
    assert.equal(n % 2, 0);
    let a = 0n, b = 0n;
    for (let i = 0; i <= n; ++i) {
        const k = BigInt(2*i+1), den = k * q**k;
        if (i === n) b += up(D, den);
        else if (i % 2 === 0) { a += D/den; b += up(D, den); }
        else { a -= up(D, den); b -= D/den; }
    }
    return [a,b];
}
function pi(n) {
    const [a,b] = atan(5n,n), [c,d] = atan(239n,n);
    return [16n*a-4n*d, 16n*b-4n*c];
}

// eta(3) = sum_{k>=0} Delta^k(1/n^3)|_{n=1}/2^(k+1).
// For each j the coefficient of 1/(j+1)^3 is evaluated exactly.
function zeta3(n = 180) {
    const t = 2n ** BigInt(n);
    let lo = 0n, hi = 0n, choose = [1n], sums = Array(n).fill(0n);
    for (let k=0; k<n; ++k) {
        const scale = t >> BigInt(k+1);
        for (let j=0; j<=k; ++j) sums[j] += choose[j]*scale;
        choose = Array.from({length:k+2}, (_,j) => (choose[j-1]||0n) + (choose[j]||0n));
    }
    for (let j=0; j<n; ++j) {
        const den = t*BigInt(j+1)**3n, num = D*sums[j];
        if (j%2===0) { lo += num/den; hi += up(num,den); }
        else { lo -= up(num,den); hi -= num/den; }
    }
    hi += up(D,t);
    return [4n*lo/3n, up(4n*hi,3n)];
}
const [piLo, piHi] = pi(48);
const [oldPiLo, oldPiHi] = pi(14);
const [z3Lo,z3Hi] = zeta3();
assert(oldPiLo <= piLo && piHi <= oldPiHi);
report('pi',piLo,piHi);
report('zeta(3)',z3Lo,z3Hi);

// psi = 5376 zeta(3)/pi^8 * product_{p odd}(1+(2p+1)/((p^4-1)(p+1)^2)).
function psi(N) {
    const marked = new Uint8Array(N+1);
    let lo = D, hi = D, simple = D;
    for (let i=3; i<=N; i+=2) if (!marked[i]) {
        for (let j=i*i; j<=N; j+=2*i) marked[j] = 1;
        const p = BigInt(i), den = (p**4n-1n)*(p+1n)**2n, num = 2n*p+1n;
        assert(num*p**5n < 2n*den);
        lo += lo*num/den;
        hi += up(hi*num,den);
        simple += simple/((p-1n)*(p+1n)**2n);
    }
    const tailDen = 2n*BigInt(N)**4n;
    hi += up(hi,tailDen-1n);
    lo = 5376n*z3Lo*lo*D**7n/piHi**8n;
    hi = up(5376n*z3Hi*hi*D**7n,piLo**8n);
    // Independent enclosure from the slower zeta(2)-only product.
    const td = 2n*BigInt(N-1)**2n;
    const slowLo = 64n*simple*D**4n/piHi**4n;
    // All discarded rounding errors are < N/D times the final product.
    const slowHi = up(64n*simple*D**5n*td, (D-BigInt(N))*(td-1n)*piLo**4n);
    assert(slowLo <= lo && lo <= hi && hi <= slowHi);
    return [lo,hi];
}
const [psiLo,psiHi] = psi(1_000_000);
report('psi',psiLo,psiHi);

function moments() {
    const R = prod(p=>p), U = prod(p=>p-1n);
    const denZ = prod(p=>p*p-1n), denW = prod(p=>p**3n-2n*p+1n);
    let K = 0n, z = 0n, w = 0n, shared = 0n, masks = 0n;
    // f=F/G, rho=(U/F)/R.  l=min(1,c/f); l2=l(mask union {2})/2.
    function walk(i,F,G) {
        if (i < primes.length) {
            const p = primes[i];
            walk(i+1,F,G); walk(i+1,F*(p-1n),G*p);
            return;
        }
        masks++;
        const a = 396157n*G, b = 1000000n*F;
        const A = a<b ? a : b;
        const a2 = G%2n===0n ? a : 2n*a, A2 = a2<b ? a2 : b;
        const base = (U/F)*D;
        K += base*A/(R*b);
        z += base*F*A*A/(R*G*b*b);
        w += base*F*F*A**3n/(R*G*G*b**3n);
        shared += base*F*A2*A2/(4n*R*G*b*b);
    }
    walk(0,1n,1n);
    assert.equal(masks,256n);
    return {
        KL:K, KH:K+masks,
        zL:z*R*R/denZ, zH:up((z+masks)*R*R,denZ),
        sL:shared*R*R/denZ, sH:up((shared+masks)*R*R,denZ),
        wL:w*R**3n/denW, wH:up((w+masks)*R**3n,denW)
    };
}
const {KL,KH,zL,zH,sL,sH,wL,wH} = moments();
const ZL = 3n*zL*D**2n/piHi**2n, ZH = up(3n*zH*D**2n,piLo**2n);
const WL = 5n*psiLo*wL/(24n*D), WH = up(5n*psiHi*wH,24n*D);
const Z0H = up(3n*D**3n,piLo**2n);
report('K',KL,KH); report('Z',ZL,ZH); report('W',WL,WH); report('shared shape',sL,sH);

function cbrt(x) {
    const target=x*D*D;
    let y=2n*D;
    assert(y**3n >= target);
    while (y**3n > target) y = (2n*y+target/(y*y))/3n;
    assert(y**3n<=target && (y+1n)**3n>target);
    return y;
}
function coefficient(g) {
    const vLo = ZL*ZL/g-WH, vHi = up(ZH*ZH,g)-WL;
    assert(0n<vLo && vLo<=vHi && g<KL);
    const lower = (KL-g)**3n*3n*piLo**2n/(16n*vHi*D**3n);
    const upper = up((KH-g)**3n*3n*piHi**2n,16n*vLo*D**3n);
    report('gamma',g);
    const l=cbrt(lower), h=cbrt(upper)+1n;
    report('C',l,h);
    return [l,h];
}
assert(gamma*cap<ZL*D);
const [low,high] = coefficient(gamma);
assert(low>1730833924012n*D/10n**12n && high<1730833924013n*D/10n**12n);
console.log('PASS: independent Euler factorization and moments.');
