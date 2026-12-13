"""Combine the certified lower index with unshifted optical crossings and growth theorem.
Exact integer comparisons avoid expanding any exponential at a 15562-bit index.
"""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from time import perf_counter
from flint import arb,ctx,fmpz
import sys,json
sys.set_int_max_str_digits(100000)
ctx.prec=256
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_reflection_contact'/'report.json'
old=json.loads(src.read_text())
r=int(old['least_candidate']);M=int(old['combined_period'])
N=2**15561
assert N<=r<M and r%48==4
assert M%(5**1024*13**1024)==0
# Polynomial separation budget for S_n/R:
# C=2^15548; (C+1)*log2(n)<3n, for n>=N,
# since n/log2(n) increases there. R>2^(3n).
C=2**15548
assert (C+1)*15561<3*N
# N itself has 4685 decimal digits; verify exact without any real exponent.
assert len(str(N))==4685
# n/R < 2^(-2n) for n>=4 (n<2^n and 65>64).
# At a hypothetical zero, unshifted squared optical difference is
# -4D*n/R. For D=100, abs<2^(-2n+9).
assert 400<512
def mul(a,b,m=None):
    x,y=a;z,w=b;t=(x*z-y*w,x*w+y*z)
    return t if m is None else (t[0]%m,t[1]%m)
def pw(a,n,m=None):
    q=(1,0)
    while n:
        if n&1:q=mul(q,a,m)
        a=mul(a,a,m);n//=2
    return q
t0=perf_counter()
# Independently verify the prior combined representative modulo each prime power.
# This checks existence of the stated residue, not the proof of uniqueness.
moduli=[2**4096,3**2048,7**732,5**1024,13**1024]
for m in moduli:
    assert M%m==0
    mm=fmpz(m)
    a,b=pw((fmpz(8),fmpz(1)),r,mm)
    z,w=pw((fmpz(-4),fmpz(7)),r,mm)
    assert (68*a+8*z-2*w+fmpz(r))%mm==0
def conj(a):return a[0],-a[1]
U=(2,-1);V=(3,2);A=(8,1);B=(-4,7)
assert mul(U,V)==A and mul(U,conj(V))==(-B[0],-B[1])
# distinct support vectors under Gaussian primes U,barU,V,barV.
vectors=[(1,0,1,0),(0,1,0,1),(1,0,0,1),(0,1,1,0)]
assert len(set(vectors))==4
# Thus the order-four dominant S_n is nondegenerate. Fuchs-Heintze
# A.1 at epsilon=1/2 implies |S_n|>=65^(n/4) eventually, ineffective.
# The strict inequality 65^(n/4)>n for n>=4 follows by induction:
assert 65>4 and 65*4**4>5**4
# (4+1)/4 is a maximum step ratio n->n+1 for n>=4.
assert 65*4**4>5**4
# Optical difference of squared lengths, shifted and unshifted.
# D=100; choose original Y-coordinate, identical for both readouts.
# Time squared difference is the same expression divided by c^2.
D=100;c=299792458;controls=0;prev=None
for n in range(4,4097,48):
    a,b=pw(A,n);z,w=pw(B,n);R=65**(n//2)
    s=Q(68*a+8*z-2*w,R);lam=Q(n,R);y=Q(68*b+2*z+8*w,R)
    X=s+lam
    H0=(D+s)**2+y*y-((D-s)**2+y*y)
    H1=(D+X)**2+y*y-((D-X)**2+y*y)
    assert H0==4*D*s and H1==4*D*X
    assert H1-H0==4*D*lam
    if prev is not None:
        p0,p1,pl=prev
        assert (H1-p1)-(H0-p0)==4*D*(lam-pl)
        assert pl>lam and (H1-p1)-(H0-p0)<0
        controls+=2
    prev=(H0,H1,lam);controls+=3
# Crossing displacement caused solely by the radial shift lambda(t).
# Use the same interpolation as prior certified crossing audit.
pi=arb.pi()
alpha=2*pi-48*(arb(1)/8).atan()
beta=8*pi-48*(arb(4)/7).atan()
a0=4*(arb(1)/8).atan();b0=4*(pi-(arb(7)/4).atan())
T=pi/alpha;C0=(a0+pi/2)/alpha
log65=arb(65).log()
assert arb(314)/1000<alpha<arb(315)/1000
assert arb(213)/1000<beta<arb(214)/1000
assert 1<log65<5
assert arb(49)/5<T<arb(51)/5 and C0-arb(2)/5>6
# Each shifted/unshifted root belongs to C_j+[-.4,.4], independently of j.
# First projection dominates at endpoints; derivative 19<|f0'|<24.
x=Q(314,1000)*Q(2,5)
assert 68*(x-x**3/6)>Q(33,4)+Q(1,1000)
assert Q(33,4)**2>68
x=Q(315,1000)*Q(2,5)
assert 68*Q(314,1000)*(1-x*x/2)-9*Q(214,1000)-Q(1,8)>19
assert 68*Q(315,1000)+9*Q(214,1000)+Q(1,8)<24
assert Q(48+120*4,65**2)<Q(1,8)
assert Q(4,65**2)<Q(1,1000)
assert 10*(9*Q(214,1000)+Q(1,8))<68*Q(314,1000)*(1-Q(9,68)**2)
def lam(t):
    n=4+48*t
    return n*(-n*log65/2).exp()
def fixed(C,j,shift):
    s=arb(0)
    for it in range(12):
        ph=b0-beta*(C+s)
        s=(((-1)**j)*(8*ph.cos()-2*ph.sin()+(lam(C+s) if shift else 0))/68).asin()/alpha
    return C+s
eps=arb(2)/(5*10**12)
rows=[];last=None
for j in range(64):
    Cj=C0+j*T
    t=fixed(Cj,j,True);t0j=fixed(Cj,j,False)
    assert abs(t-Cj)<arb(2)/5 and abs(t0j-Cj)<arb(2)/5
    # Avoid subtracting the two roots numerically (shift can be much smaller
    # than working precision). Derivative inequality + monotonicity of lambda.
    lo=lam(t+eps)/24;hi=lam(t-eps)/19
    assert 0<lo<hi
    if last is not None:
        assert hi/last<arb(2)**(-1294)
    last=lo
    if j in (0,1,2,63):
        rows.append(dict(crossing=j,log2_displacement_lower=float((lo.log()/arb(2).log()).mid()),
            log2_displacement_upper=float((hi.log()/arb(2).log()).mid())))
# Universal ratio: t_{j+1}-t_j>9 and <11 (T in (9.8,10.2), width .8).
# n>=292 and delta n<528 => nnext/n<3.
assert 3*292>292+528
assert Q(72,19)<4
# Therefore (24/19)*3*65^-216 < 2^-1294.
# Direct published theorem is ineffective, announced new Lean statement
# is conditional and its tower-height-six scale exceeds N, no use as proof.
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256(src.read_bytes()).hexdigest(),
    previous_lower_bound_bits=15561,lower_bound_decimal_digits=len(str(N)),
    representative_bits=r.bit_length(),representative_modular_rechecks=5,
    sufficient_polynomial_separation_exponent="2^15548",
    required_unproved_inequality="|S_n|/65^(n/2) >= n^(-2^15548) for every gated n>=2^15561",
    qualitative_growth_theorem_applies=True,effective_threshold_available=False,
    optical_squared_length_exact_checks=controls,
    optical_difference_at_zero="unshifted squared-length difference = -400*n/65^(n/2)",
    crossing_displacement_bounds="lambda(t_j)/24 <= |t_j-t_j^0| <= lambda(t_j)/19",
    crossing_displacement_ratio_upper="2^-1294",
    crossing_displacement_alternates_sign=True,
    sampled_crossings=64,samples=rows,elapsed_seconds=perf_counter()-t0,
    upper_bound_found=False,lean_verified=False,
    proof=[
    "The archived lower-index certificate excludes all indices below 2^15561; the combined representative and its five modular residues are independently checked here. Uniqueness of the representative for hypothetical zeros uses the previous p-adic isometry and lifting proof. To close the proof it would suffice to prove the stated polynomial separation of the unshifted S_n/R on the gate for n>=N. Since 65>64, R>2^(3n); (C+1)*15561<3N exactly, and n/log2(n) is increasing for n>=N. Thus R*n^-C>n throughout that tail. At a hypothetical zero |S_n|=n, contradiction. The separation is a sufficient condition, not established here.",
    "Fuchs-Heintze (2021), Theorem A.1, applies to S_n, a nonzero nondegenerate integer LRS with four distinct algebraic-integer characteristic roots A,conj(A),B,conj(B). Their distinct Gaussian prime supports imply that no quotient is a root of unity. All roots have modulus sqrt65>1. At epsilon=1/2 the theorem gives |S_n|>=65^(n/4) for all sufficiently large n, which is >n for n>=4. It does not give the starting index. Noubissie (2026) bounds the count of small terms, not their last index. The December 7 Alpoge Lean statements remain statements only, so no unconditional effective upper bound can be imported from them.",
    "For both optical readouts the squared-length difference is 4D times the horizontal coordinate. With the radial shift lambda=n/R, their difference is exactly 4D lambda. Minus between successive differences yields only 4D*(lambda_next-lambda); it does not supply independent constraints. At a hypothetical zero the unshifted difference is -400 lambda and its magnitude is <2^(9-2n) for n>=4.",
    "Let t_j^0 and t_j be unshifted and shifted real crossings, respectively, in the same window of width .8. The earlier uniform derivative bounds 19<|f0'|<24 and fixed sign hold in that window. Since f0(t_j)=-lambda(t_j) and f0(t_j^0)=0, the mean value theorem gives the displacement bounds. The derivative signs alternate, hence so do displacement signs. The next shifted crossing lies between 9 and 11 gate steps later. Thus its n parameter grows by >432 and <528, and n>292 implies the ratio of successive n values is <3. By monotonicity of lambda, successive displacement magnitudes have ratio <(24/19)*3*65^-216<2^-1294. Certified interval computations check bounds for 64 crossings without subtracting nearly equal floating point numbers. This does not bound the distance of unshifted crossings to the integer grid."
    ],
    sources=["https://doi.org/10.1017/S0004972720001094","https://doi.org/10.1017/S1446788725101171","https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#skolem-s-problem-skolemproblem-lean"],
    limitations="No effective global upper bound. The polynomial separation required for closure is explicitly unproved, and the classical growth theorem gives only existence of a tail. Optical time shifts are mathematically equivalent readouts; no physical measurement or extra constraints. No Lean verification; no novelty claim.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','sources')},ensure_ascii=False),flush=True)

