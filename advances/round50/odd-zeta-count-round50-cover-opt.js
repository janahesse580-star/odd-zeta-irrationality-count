'use strict';
// Rigorous lower certificate by CRT classes and an exact piecewise linear sweep.
const assert = require('node:assert/strict');
const D = 10n**36n;
const Q = 100n;
const b = 2000000n*Q;
const pool = [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n,53n];
const pc = Number(process.argv[2] || '8');
assert(Number.isInteger(pc) && 8 <= pc && pc <= pool.length);
const P = pool.slice(0,pc);
const prod = f => P.reduce((a,p) => a*f(p),1n);
const L = prod(p=>p)*2n**4n*3n**4n;
const asText = a => String(a/D)+'.'+String(a%D).padStart(36,'0');
const lt = (a,b) => a[0]*b[1]<a[1]*b[0];
const min = (a,b) => lt(a,b) ? a : b;
const powers = [[0,0,0],[1,0,0],[0,1,0],[0,0,1]];
function graph(v2,v3,small,cap,extra) {
    const nodes = new Map(), ceiling = priceInput*L*(Q+extra);
    function point(i,j,k) {
        const N = 2n**BigInt(Math.max(i,0))*3n**BigInt(Math.max(j,0))*5n**BigInt(k);
        const M = 2n**BigInt(Math.max(-i,0))*3n**BigInt(Math.max(-j,0));
        if (N>=6n*M) return null;
        assert(N>=M && i>=-4 && j>=-4 && i+v2>=0 && j+v3>=0);
        let num=b*L*N, den=M;
        for (const p of P) if (p===2n?i+v2>0:p===3n?j+v3>0:
                small.has(p)||(p===5n&&k>0)) {
            num *= p-1n; den *= p;
        }
        assert.equal(num%den,0n);
        const slope=num/den;
        return {slope, end:min([M,N],[2n*cap*L*Q,slope])};
    }
    function build(i,j,k) {
        const id = [i,j,k].join(',');
        if (nodes.has(id)) return nodes.get(id);
        const rows=[];
        for (let t=0;t<4;t++) {
            const [di,dj,dk]=powers[t];
            const u=i+di, v=j+dj, w=k+dk;
            const target=point(u,v,w);
            if (!target) continue;
            const deps=[];
            for (let h=0;h<t;h++) {
                const [ri,rj,rk]=powers[h];
                if (u+v2>=ri && v+v3>=rj) deps.push(build(u-ri,v-rj,w-rk));
            }
            rows.push({...target,deps});
        }
        const node={rows,last:-1};
        nodes.set(id,node);
        return node;
    }
    const root=build(0,0,0);
    const top=root.rows[0].end;
    let x=[1n,6n], total=0n, parts=0;
    while (lt(x,top)) {
        ++parts;
        assert(parts<10000);
        let next=top;
        const at = e => e.m*x[0]+e.h*x[1];
        function line(node) {
            if (node.last===parts) return node.value;
            const options=[{m:0n,h:ceiling}];
            for (const row of node.rows) if (lt(x,row.end)) {
                next=min(next,row.end);
                let m=row.slope, h=0n;
                for (const d of row.deps) {
                    const f=line(d);
                    m-=f.m; h-=f.h;
                }
                options.push({m,h});
            }
            assert(options.length>=2);
            let f=options[0];
            for (const g of options) {
                if (at(g)<at(f) || (at(g)===at(f)&&g.m<f.m)) f=g;
            }
            assert(at(f)>=0n);
            for (const g of options) if (f.m>g.m) {
                const crossing=[g.h-f.h,f.m-g.m];
                assert(lt(x,crossing));
                next=min(next,crossing);
            }
            node.last=parts;
            node.value=f;
            return f;
        }
        const f=line(root);
        const [r,s]=next, [p,q]=x;
        assert(lt(x,next));
        assert(f.m*r+f.h*s>=0n);
        const num=(r*q-p*s)*(f.m*(r*q+p*s)+2n*f.h*q*s);
        const den=2n*b*L*(q*s)**2n;
        total+=num*D/den;
        x=next;
    }
    const [p,q]=top;
    const Zraw=root.rows[0].slope*p*p*D/(b*L*q*q);
    return {total,parts,Zraw};
}
function counts(p,v) {
    return v===5 ? 1n : (p-1n)*p**BigInt(4-v);
}
function check(a,extra) {
    let A=0n, z=0n, weight=0n, cells=0n, maximum=0, n=0;
    assert(a>0n && a<=1000000n);
    for(let mask=0;mask<2**(P.length-2);mask++) {
        const small=new Set();
        let base=1n;
        for(let i=0;i<P.length-2;i++) {
            const p=P[i+2];
            if (mask & (1<<i)) small.add(p);
            else base*=p-1n;
        }
        for(let i=0;i<=5;i++) for(let j=0;j<=5;j++) {
            const mult=base*counts(2n,i)*counts(3n,j);
            const {total,parts,Zraw}=graph(i,j,small,a,extra);
            A += mult*total;
            z += mult*Zraw;
            weight += mult;
            cells += BigInt(parts);
            maximum=Math.max(maximum,parts);
            n++;
        }
    }
    assert.equal(weight,L);
    const Aleast=A/L, Zmost=z/L+2n;
    const ratio=2n*Aleast*D/Zmost;
    console.log('price numerator '+String(Q+extra)+'/'+String(Q)+'; primes='+P.length+'; c='+String(a)+'/1000000; types='+n+'; cells='+String(cells)+'; max='+maximum);
    console.log('truncated A lower',asText(Aleast));
    console.log('twice truncated Z upper',asText(Zmost));
    console.log('A/Z lower',asText(ratio));
    return ratio;
}


// For delta = 1/V - 1, certify a cubic minorant of the ratios at
// the interpolated price cap (priceInput/2000000)*(1+delta).
const capInput=BigInt(process.argv[3] || 396157);
const priceInput=BigInt(process.argv[4] || capInput);
assert(priceInput>=capInput && priceInput<=1000000n && P.length===8);
const knots=[0n,1n,2n,3n,5n,8n,12n,20n,30n,40n];
const a=13765n, b2=8500n, b3=18000n, base=100000n;
function certifyChords(f) {
    // On delta >= i/100 replace the cubic cost by the smaller
    // quadratic cost (b2+b3*i/100)*delta^2. Test vertex or endpoints.
    for (let n=0; n<knots.length; n++) {
        const i=knots[n], end=knots[n+1], gap=(end||i+1n)-i;
        const change=end ? f[n+1]-f[n] : 0n;
        const A=(100n*b2+i*b3)*D*gap;
        const B=10000n*base*change-100n*a*D*gap;
        const C=100n*base*((f[n]-f[0])*gap-i*change);
        const evalAt=k=>A*k*k+100n*B*k+10000n*C;
        assert(A>0n);
        if (-100n*B<=2n*A*i) assert(evalAt(i)>=0n);
        else if (end && -100n*B>=2n*A*end) assert(evalAt(end)>=0n);
        else assert(4n*A*C>=B*B);
    }
}
function tailGain(limit) {
    // Moments of V, 1/V, 1/V^2, for 19 < p <= limit.
    const marks=new Uint8Array(limit+1);
    const lo=[D,D,D], hi=[D,D,D];
    for (let p=2; p<=limit; p++) if (!marks[p]) {
        for(let t=p*p;t<=limit;t+=p) marks[t]=1;
        if(p<=19) continue;
        const q=BigInt(p), h=q-1n;
        const den=[q*q,q*h,q*h*h];
        const plus=[-1n,1n,2n*q-1n];
        for(let k=0;k<3;k++) {
            const u=den[k]+plus[k];
            lo[k]=lo[k]*u/den[k];
            hi[k]=(hi[k]*u+den[k]-1n)/den[k];
        }
    }
    const lin=D-hi[0];
    const sq=hi[1]-2n*D+hi[0];
    const cub=hi[2]-3n*lo[1]+3n*D-lo[0];
    const delta=a*lin-b2*sq-b3*cub;
    assert(delta>0n && lin>0n && sq>0n && cub>0n);
    console.log('E[V] upper',asText(hi[0]));
    console.log('E[V delta] lower',asText(lin));
    console.log('E[V delta^2] upper',asText(sq));
    console.log('E[V delta^3] upper',asText(cub));
    return delta*D/(base*hi[0]);
}
console.log('c='+capInput+'/1000000, D0='+priceInput+'/1000000');
const f=knots.map(k=>check(capInput,k));
certifyChords(f);
const gain=tailGain(100000), ratio=f[0]+gain;
console.log('cubic contribution lower',asText(gain));
console.log('combined A/Z lower',asText(ratio));
assert(ratio>D/2n);
if(process.argv.length===2) assert(ratio>50000028047375852579n*D/10n**20n);
console.log('PASS: exact coverage > 1/2.');
