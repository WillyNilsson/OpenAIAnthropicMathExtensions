// Independent check of the integer box and both codes in Section 21.9.
// Run with node verify-label.mjs. Uses no packages or network access.
// This verifier does not call the Python generator or its inverse formula.
import { readFileSync } from 'node:fs';
import { strict as assert } from 'node:assert';

const file = new URL('./label-certificate.json', import.meta.url);
const raw = readFileSync(file, 'utf8');
// Parse unquoted integer fields as strings before the JSON parser can round
// them. All certificate integers are in decimal with no exponent.
const a = JSON.parse(raw.replace(/([:,\[]\s*)(-?\d+)(?=\s*[,}\]])/g, '$1"$2"'));
const c = a.majority_centers.map(BigInt);
const base = a.minority_weights.map(BigInt);
const weights = a.multiplicities.map(BigInt);
const t = BigInt(a.majority_extra_weight);
const N = BigInt(a.majority_extra_count);
const radius = BigInt(a.radius);
const m = c.length;
const abs = x => x < 0n ? -x : x;
const sum = xs => xs.reduce((u,v) => u+v, 0n);

assert(m === 31 && base.length === m && weights.length === m);
assert(a.order === '32' && a.terminal_dimension === '256');
assert(BigInt(a.scale) === 2n**320n && radius === 2n**96n);
assert(N === 2n**63n && t === 2n**290n);
assert(BigInt(a.label_count) === N+2n*sum(weights));
for (let i=0; i<m; i++) {
    const j = BigInt(i+1), w = weights[i];
    assert(w>0n && (w-1n)**2n*j**7n < 32n**6n && 32n**6n <= w**2n*j**7n);
    assert(base[i] === (2n*j-1n)**2n*2n**318n);
    assert(c[i]>t+radius && (i===0 || c[i]-c[i-1]>2n*radius));
}

// Use variables z/U, divide equation j by U^j and clear the COMMON
// denominator S. The scaled radius in these variables is radius/U.
const U = 2n**330n, P = 2n**1536n, S = U**33n;
const residual = (j,offset=0n) => N*t**j +
    sum(c.map((v,i) => weights[i]*((v+offset)**j-base[i]**j)));
const f = c.map((_,j) => residual(BigInt(j+2))*U**BigInt(31-j));
const jac = c.map((_,j) => c.map((v,i) =>
    BigInt(j+2)*weights[i]*v**BigInt(j+1)*U**BigInt(32-j)));
const dev = c.map((_,j) => sum(c.map((v,i) =>
    BigInt(j+2)*weights[i]*((v+radius)**BigInt(j+1)-v**BigInt(j+1))*U**BigInt(32-j))));

// Find a candidate inverse B/P by fixed-point Gauss-Jordan elimination.
// Truncation does not have to be trusted. Verify the resulting matrix below.
const table = jac.map((row,j) =>
    row.map(x => x*P/S).concat(c.map((_,i) => j===i ? P : 0n)));
for (let i=0; i<m; i++) {
    let pivot = i;
    for (let j=i+1; j<m; j++) if (abs(table[j][i])>abs(table[pivot][i])) pivot=j;
    [table[pivot],table[i]] = [table[i],table[pivot]];
    const d = table[i][i];
    assert(d!==0n);
    for (let k=i; k<2*m; k++) table[i][k] = table[i][k]*P/d;
    for (let j=0; j<m; j++) if (j!==i) {
        const factor = table[j][i];
        for (let k=i; k<2*m; k++) table[j][k] -= table[i][k]*factor/P;
    }
}
// Each row includes the inverse defect AND variation on the entire box.
// A defect below one makes B invertible, so the fixed point is an exact root.
for (let i=0; i<m; i++) {
    const row = table[i].slice(m);
    const correction = abs(sum(row.map((v,j) => v*f[j])));
    const defect = sum(c.map((_,l) =>
        abs(sum(row.map((v,j) => v*jac[j][l]))-(i===l ? P*S : 0n))));
    const variation = sum(row.map((v,j) => abs(v)*dev[j]));
    assert(correction*U*2n**97n < P*S*radius, 'center residual');
    assert((defect+variation)*2n**140n < P*S, 'box derivative');
}
assert(residual(33n,radius)<0n && a.first_unmatched_sign==='-1');
console.log('Independent box check passed. Relative residual below 2^-97, contraction below 2^-140.');

// Evaluate the binary code spectra without assuming either greedy optimality
// or exact arithmetic from the generating script.
function numerator(columns) {
    assert(columns.length===32 && columns.every(x => /^\d+$/.test(x) && BigInt(x)<256n));
    let total = 0n;
    for (let u=0n; u<256n; u++) {
        let w = 0n;
        for (const x of columns) {
            let y = u & BigInt(x), parity = 0n;
            while (y!==0n) {
                parity ^= 1n;
                y &= y-1n;
            }
            w += parity;
        }
        total += 2n**(32n-w);
    }
    assert(total<2n**33n, 'nontrivial contribution less than one implies full rank');
    return total;
}
const code = numerator(a.code_columns), normal = 2n**40n;
assert(code*4294967296n === 16961553n*normal);
assert(numerator(a.assisted_columns) === 4347920385n);
assert(a.assisted_columns.every(x => (BigInt(x) & 1n)===1n));
const b = sum(base.map((v,i) => v*weights[i]));
const D = N*t+b+sum(c.map((v,i) => (v-radius)*weights[i]));
const high = BigInt(a.high_fidelity_lower_trillionths);
const low = BigInt(a.low_fidelity_upper_trillionths);
assert(high===999994757993n && low===3954411309n);
assert((D*normal-b*(normal-code))*10n**12n >= high*D*normal);
assert((D*code+b*(normal-code))*10n**12n <= low*D*normal);
assert(b*10n**12n <= 5262791n*D && (256n*low)**500n < 2n**9n*10n**6000n);

// e^(1/2) < 1.649 by the first six terms plus a geometric tail.
// e^(21/20) > 1000/351 using the first seven terms.
assert((6331n*12n*13n+14n)*1000n < 1649n*3840n*12n*13n);
let lower = 0n, fact = 1n;
for (let i=0n; i<=6n; i++) {
    if (i) fact *= i;
    lower += 21n**i*20n**(6n-i)*(720n/fact);
}
assert(351n*lower > 1000n*720n*20n**6n);
// Thus -log(2-sqrt(e)) < 21/20. Use the fixed-count upper bound.
const V = 2n*sum(base.map((v,i) => v*v*weights[i]));
const M = BigInt(a.sample_count);
const largest = base.concat(c.map(v => v+radius),[t]).reduce((u,v) => u>v ? u : v);
assert(M===2097152n && 2n*M*largest<=D);
const X = 21n*M*M*V*(2n*M*largest)**31n;
const Y = 5n*D**33n;
const bound = BigInt(a.distance_upper_quadrillionths);
assert(bound===41555n && X<Y && 10n**15n*X<=2n*bound*(Y-X));
console.log('Independent code and distance checks passed for 2097152 copies.');
