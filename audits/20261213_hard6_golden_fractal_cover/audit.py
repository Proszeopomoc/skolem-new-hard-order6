"""Golden ratio as comparison, exact transcendence of phase ratios, and shrinking p-adic covers.
No change to the original recurrence. Conditional measures are not probabilities for a fixed root.
"""
from pathlib import Path
from hashlib import sha256
from time import perf_counter
from flint import arb,ctx
import json,sys
sys.set_int_max_str_digits(100000)
ctx.prec=512
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_geometry_padic_equivalence'/'report.json'
old=json.loads(src.read_text())
r=int(old['least_candidate']);M=int(old['combined_period']);N=2**34062
assert N<=r<M and r%48==4 and M%48==0 and M%13**4096==0
# Gaussian prime valuations of normalized A^48 and B^48: (24,24),(24,-24).
assert 24*(-24)-24*24==-1152
pi=arb.pi()
a=2*pi-48*(arb(1)/8).atan()
b=8*pi-48*(arb(4)/7).atan()
phi=(1+arb(5).sqrt())/2
assert 0<b<a<1
def cf(x,count):
    coeff=[];rows=[];p0,p1=0,1;q0,q1=1,0
    orig=x
    for j in range(count):
        v=x.floor().unique_fmpz()
        assert v is not None
        k=int(v);assert k<=x<k+1 or (x==k)
        coeff.append(k)
        p0,p1=p1,k*p1+p0;q0,q1=q1,k*q1+q0
        assert abs(p1*q0-q1*p0)==1
        err=abs(orig*q1-p1)
        if q1>0:
            rows.append(dict(j=j,a=k,numerator=str(p1),denominator=str(q1),scaled_error=float((q1*err).mid())))
        x=1/(x-k)
    return coeff,rows
t0=perf_counter();data={}
for name,x in [('omega_ratio',a/b),('omega1_turns',a/(2*pi)),('omega2_turns',b/(2*pi)),('crossing_spacing',pi/a),('golden_ratio',phi)]:
    coeff,rows=cf(x,24)
    data[name]=dict(value=float(x.mid()),coefficients=coeff,convergents=rows,max_partial_quotient=max(coeff[1:]))
assert data['golden_ratio']['coefficients']==[1]*24
# A concrete inhomogeneous counterexample, even for the golden rotation:
# choose odd k >= 4*N_j, N_{j+1}=N_j+F_k. All increments modulo one are +phi^-k.
def fib(k):
    x,y=0,1
    for _ in range(k):x,y=y,x+y
    return x,y
n=2;example=[]
for j in range(2):
    k=4*n+1;F,Fnext=fib(k)
    e=F*phi-Fnext
    assert e>0 and (e-phi**(-k)).contains(0)
    assert e<arb(2)**(-2*n)
    example.append(dict(n=str(n),fib_index=k,next_index=str(n+F),increment_log2=float((e.log()/arb(2).log()).mid())))
    n+=F
assert phi**2>2
# The tail of these positive increments from j is < 2*2^(-2*N_j)<2^(-N_j).
# This construction proves a fixed target can have exponentially close returns
# for a badly approximable rotation; no claim it is the target of hard6.
# Fractal-style cover for unknown/variable root x in Z_13.
# k(n)=ceil(5n/6)+2; each residue ball has Haar measure 13^-k.
# On the latest CRT progression n=r+j*M, k increases by at least floor(5M/6).
# Given x=alpha13 modulo 13^4096, conditional mass <= 13^4096*sum 13^-k.
assert 13**5>2**18
assert 13<16
assert (5*M)//6>=1
assert 1+4*4096<N
# Therefore upper bound <2^(1+16384-3*r)<2^(-2*N).
# Even the full limsup over all positive n has Hausdorff dimension zero:
# sum diam(B_n)^s = sum 13^(-s*k(n)) converges for every s>0.
# One contact (the original problem) is not excluded by this theorem.
# Check cover digit lengths for representative small gate indices.
checks=0
for n0 in range(52,4097,48):
    k=(5*n0+5)//6+2
    assert k<=n0 and 13**k>77*65**(n0//2)
    assert 13**k>2**(3*n0)
    checks+=3
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256(src.read_bytes()).hexdigest(),
    continued_fractions=data,cf_coefficients_checked=120,
    transcendental_phase_ratios=["omega1/omega2","omega1/(2*pi)","omega2/(2*pi)","pi/omega1"],
    golden_rotation_inhomogeneous_counterexample=example,
    variable_root_cover_bound="Conditional Haar measure < 2^(-2*N), N=2^34062, on the cylinder fixed by 4096 base-13 digits",
    infinite_contact_limsup_hausdorff_dimension=0,
    cover_controls=checks,previous_lower_bound_exponent=34062,
    upper_bound_found=False,lean_verified=False,elapsed_seconds=perf_counter()-t0,
    proof=[
    "On the n=4 mod48 gate, the chosen interpolation has phase advances -omega1 and -omega2 with omega1=2*pi-48*atan(1/8), omega2=8*pi-48*atan(4/7). Their complex exponentials are algebraic normalized Gaussian powers, up to inversion. At the Gaussian primes U and V the two valuation vectors are independent, with determinant of absolute value 1152, so no nontrivial multiplicative relation up to a root of unity exists. In particular omega1/omega2 is irrational. If it were algebraic irrational, the Gelfond-Schneider theorem applied to exp(i*omega2) with the logarithm branch i*omega2 would imply exp(i*omega1) transcendental, contradiction. Both omega_j/(2*pi) are irrational by the same prime valuations. If algebraic irrational, applying Gelfond-Schneider to -1 with logarithm i*pi and exponent omega_j/pi gives the same contradiction. Thus these ratios and pi/omega1 are transcendental. By the classical continued fraction characterization of quadratic irrationals they cannot have eventually periodic simple continued fractions. This does not exclude bounded partial quotients, which are not proved here.",
    "To distinguish homogeneous from inhomogeneous separation, use phi=(1+sqrt5)/2. For odd k, F_k*phi-F_(k+1)=phi^(-k)>0. Start N_0=2 and recursively take k_j=4*N_j+1, N_(j+1)=N_j+F_(k_j). Then modulo one each increment is phi^(-k_j)<2^(-2*N_j), because phi^2>2. Define a fixed target theta as the limit of N_j*phi modulo one, using the convergent sum of positive increments in R then reducing modulo one. Since N_(j+1)>=N_j+1, the tail is less than (4/3)*2^(-2*N_j)<2^(-N_j). Hence ||N_j*phi-theta||<2^(-N_j) for infinitely many j. The golden rotation has strong homogeneous separation but not such a bound to all fixed targets. The example is not a counterexample to a specific bound for the actual hard6 target.",
    "The earlier exact 13-adic criterion states that an original zero at n on the gate, n>=52, requires alpha13 in the ball B_n=n+13^k(n) Z_13, k(n)=ceil(5n/6)+2. Consider a VARIABLE point x of Z_13 rather than the fixed original root. On the CRT progression n=r+j*M, every B_n is inside the known root cylinder modulo 13^4096. Normalized Haar measure inside that cylinder is 13^4096*13^(-k(n)). By the union bound and k(r+jM)>=k(r)+j*floor(5M/6), the measure of the union is at most 13^4096*13^(-k(r))/(1-13^(-floor(5M/6))) < 2^(1+4*4096-3r) < 2^(-2*N), using 13^5>2^18. This exact symbolic bound is for the covering family, not a probability that the fixed root is in it. The set of variable roots with infinitely many such contacts has Hausdorff dimension zero: for every s>0 the sum of diameters to the power s converges even over all positive n, and the tail gives arbitrarily fine covers. A single contact may still occur; the union itself contains balls and is not claimed to have dimension zero.",
    "All continued fractions use Arb interval certification of the first 24 integer parts, not a claim about all future coefficients. The exact geometric bound has been transferred to a sparse covering problem, but a deterministic proof that the actual alpha13 lies outside the union is still missing."
    ],
    source="Gelfond-Schneider theorem, Ivan Niven, Irrational Numbers, Theorem 10.1, DOI 10.5948/9781614440116.011",
    limitations="No new lower index bound or effective global upper bound. Fractal measure/dimension results concern variable targets, not the fixed root, and cannot exclude one exceptional index. The golden ratio model is comparison only; no substitution in the recurrence. No Lean verification.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','continued_fractions')},ensure_ascii=False),flush=True)
for name,row in data.items():print(name,row['value'],row['coefficients'],flush=True)

