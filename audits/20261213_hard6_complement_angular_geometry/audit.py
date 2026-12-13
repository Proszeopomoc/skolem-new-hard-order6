"""Complement CRT representative, reflected recurrence, angular-speed geometry.
Audit only: no new lower index bound and no global upper-bound claim.
"""
from pathlib import Path
from math import gcd
from hashlib import sha256
from time import perf_counter
from flint import arb,ctx,fmpz
import sys,json
sys.set_int_max_str_digits(100000)
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_mixed_newton_tail_word'/'report.json'
old=json.loads(src.read_text())
r=int(old['extended_crt_residue']);M=int(old['extended_crt_modulus']);d=M-r
N=2**37759
assert N<=r<M and 0<d<M and d%48==44 and M%48==0
assert d.bit_length()<r.bit_length()
def mul(a,b,q=None):
    x,y=a;z,w=b;t=(x*z-y*w,x*w+y*z)
    return t if q is None else tuple(v%q for v in t)
def pw(a,n,q=None):
    if n<0:
        assert q is not None
        a=(a[0]*pow(a[0]**2+a[1]**2,-1,q)%q,-a[1]*pow(a[0]**2+a[1]**2,-1,q)%q);n=-n
    x=(1,0) if q is None else (fmpz(1),fmpz(0))
    if q is not None:a=tuple(fmpz(v)%q for v in a)
    while n:
        if n&1:x=mul(x,a,q)
        a=mul(a,a,q);n//=2
    return x
def val(x,p):
    k=0
    while x%p==0:x//=p;k+=1
    return k
def iroot(p,k):
    x=fmpz({5:2,13:5}[p]);j=1
    while j<k:
        e=min(2*j,k);q=fmpz(p)**e
        x=(x-(x*x+1)*pow(2*x,-1,q))%q;j=e
    assert (x*x+1)%fmpz(p)**k==0
    return x
t0=perf_counter();modular=[]
# Reflect the exact congruence representative, not the original recurrence.
# For p coprime to 65, F(-d) is the original rational negative extension.
for p,k in [(2,4096),(3,2048),(7,2048)]:
    q=fmpz(p)**k
    a,b=pw((8,-1),d,q);z,w=pw((-4,-7),d,q)
    numerator=(68*a+8*z-2*w-d*pow(fmpz(65),d,q))%q
    assert numerator==0
    modular.append(dict(p=p,precision=k,reflected_numerator_zero=True))
# At 5 and 13 only unit branch is analytic, including negative indices.
for p,k in [(5,4096),(13,4096)]:
    q=fmpz(p)**k;i=iroot(p,k)
    a=8-i;b=-4-7*i if p==5 else -4+7*i;c=4-i if p==5 else 4+i
    assert gcd(int(a),p)==gcd(int(b),p)==1
    # Multiply the equation for G_p(-d) by (ab)^d to avoid fractions.
    assert (-d*pow(a*b,d,q)+34*pow(b,d,q)+c*pow(a,d,q))%q==0
    modular.append(dict(p=p,precision=k,reflected_unit_numerator_zero=True))
    print("REFLECTION",p,"PASS",flush=True)
# Elementary lower bound on distance from the end of any CRT period:
# negative numerator is nonzero and its size is < (d+1)*65^d for d>=4,
# because 77/65^(d/2)<1. No bound on positive candidate n follows.
Q=2**4096*3**2048*7**2048
# For a hypothetical complement D<=2000, (D+1)*65^D <= RHS < Q.
assert 2001*65**2000<Q
assert d>2000
# Factor only by small primes: not full factorization of 11000-digit integer.
def smallprimes(limit):
    sieve=bytearray(b'\x01')*(limit+1);sieve[:2]=b'\x00\x00'
    for p in range(2,int(limit**.5)+1):
        if sieve[p]:sieve[p*p:limit+1:p]=b'\x00'*(((limit-p*p)//p)+1)
    return [p for p in range(2,limit+1) if sieve[p]]
rem=d;small=[]
for p in smallprimes(10000):
    if rem%p==0:
        v=val(rem,p);rem//=p**v;small.append([p,v])
assert d==rem*__import__('math').prod(p**v for p,v in small)
assert all(rem%p for p in smallprimes(10000))
assert gcd(d,M)==gcd(r,M)
# Certified phase at -d and period M. Original normalized exponential part
# extends to negative n by dividing by 65^(n/2), not by 65^(abs(n)/2).
ctx.prec=M.bit_length()+512
pi=arb.pi();tau=2*pi
a=(arb(1)/8).atan()/tau;b=(pi-(arb(7)/4).atan())/tau
def centered(x):
    k=(x+arb(1)/2).floor().unique_fmpz()
    assert k is not None
    y=x-k
    assert -arb(1)/2<y<arb(1)/2
    return y
a0=centered(-d*a);b0=centered(-d*b)
da=centered(M*a);db=centered(M*b)
ar=centered(r*a);br=centered(r*b)
assert (centered(a0+da)-ar).contains(0) and (centered(b0+db)-br).contains(0)
ctx.prec=256
tau=2*arb.pi()
S0=68*(tau*a0).cos()+8*(tau*b0).cos()-2*(tau*b0).sin()
Sr=68*(tau*ar).cos()+8*(tau*br).cos()-2*(tau*br).sin()
assert abs(S0)>arb(1)/1000
# For any actual positive zero n=kM-d,
# |S(-d)| <= 136|sin(pi*k*da)|+2sqrt68|sin(pi*k*db)|+n/R.
# The linear correction n/R < 2^-160 on the current CRT progression.
eps=arb(2)**(-160)
delta=(abs(S0)-eps)/(tau*(68+arb(68).sqrt()))
assert delta>0 and delta<arb(1)/2
# Bound for the torus distance to the reflected starting phase.
# At a zero max(||k da||,||k db||) >= delta.
# Check the chord inequality at existing small offsets ONLY as a geometric
# identity, not to rule out more indices or increase the lower bound.
checks=0
for k in range(1,33):
    a1=centered(a0+k*da);b1=centered(b0+k*db)
    S=68*(tau*a1).cos()+8*(tau*b1).cos()-2*(tau*b1).sin()
    chord=136*(arb.pi()*centered(k*da)).sin().__abs__()+2*arb(68).sqrt()*(arb.pi()*centered(k*db)).sin().__abs__()
    assert abs(S-S0)<chord
    checks+=1
# Exact interval bound for the crossing displacement from known unshifted
# crossing, derived in earlier audit, repeated here symbolically:
# |f'| in [19,24] within crossings, so distance is between n/(24R), n/(19R).
# Do not assume the crossing occurs at integer t.
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256(src.read_bytes()).hexdigest(),
    complement_bits=d.bit_length(),representative_bits=r.bit_length(),period_bits=M.bit_length(),
    complement_fraction=d/M,complement_small_factors=small,remaining_cofactor_bits=rem.bit_length(),small_factor_search_limit=10000,
    reflected_modular_checks=modular,negative_numerator_nonzero_global=True,
    minimum_complement_proved=2001,
    reflected_phase_turns=[float(a0.mid()),float(b0.mid())],period_phase_turns=[float(da.mid()),float(db.mid())],
    reflected_normalized_exponential_part=str(S0),representative_normalized_exponential_part=str(Sr),
    necessary_joint_phase_distance_from_reflection=str(delta),chord_controls=checks,
    lower_bound_increased=False,upper_bound_found=False,lean_verified=False,
    proof=[
    "The CRT progression is n=r+jM=(j+1)M-d, d=M-r. The normalized negative representative -d is not itself a zero. For p=2,3,7, the rational extension F(-d) has denominator dividing 65^d and numerator N_d=68 Re(A^d)+8 Re(B^d)+2 Im(B^d)-d*65^d. This follows by A^(-d)=conj(A)^d/65^d and B analogously. Since -d and r agree modulo the full precisions and both are on the gate, the full analytic isometries imply the numerator vanishes modulo each prime power. At 5 and 13 the full recurrence is not analytic; only the split unit G_p is, and multiplying G_p(-d) by the unit (ab)^d gives the checked modular numerator. These are reflection identities for the known certificate, not a transfer of nonvanishing from negative to positive indices.",
    "For any even D>=4, |68 Re(A^D)+8 Re(B^D)+2 Im(B^D)| <77*65^(D/2)<65^D. Thus N_D is strictly negative and |N_D|<(D+1)*65^D. If the complement D of a CRT representative is at most 2000, the same full-prime constraints imply Q=2^4096*3^2048*7^2048 divides N_D, yet 0<|N_D|<Q. This is impossible. The bound D>2000 is far weaker than the known explicit complement and is NOT an upper bound on the positive zero index.",
    "For normalized real exponential part S(theta,psi)=68 cos(theta)+8 cos(psi)-2 sin(psi), the displacement under phase changes u,v is at most 136|sin(u/2)|+2 sqrt(68)|sin(v/2)|, by the chord identity. Starting from the reflected phase at -d and moving k periods M, the phase displacements in turns are k*da,k*db modulo integers. At a positive zero n=kM-d, |S_n|=n/65^(n/2)<2^-160 by the existing lower bound. The triangle inequality and |sin(pi*x)|<=pi*||x|| imply max(||k*da||,||k*db||)>=(|S(-d)|-2^-160)/(2*pi*(68+sqrt68)). This gives a necessary separation in phase from the negative representative for all k, not an upper bound on k. The normalized orbit phase at -d is evaluated from negative angles; the original negative linear term is not normalized and used as a bounded quantity.",
    "The phase increments of one CRT period are multiplicatively independent up to roots of unity: at U,V the normalized A^M and B^M have valuation vectors (M/2,M/2),(M/2,-M/2). Thus their k-multiples are equidistributed on the two-torus. A fixed neighborhood around the reflected start is repeatedly entered and repeatedly left; its exclusion cannot rule out every k. Angular speed is useful for exact phase access at very large n and for certified transverse crossings, but no global lower bound on distance of an integer from a moving crossing follows from speed alone. The target remaining is a quantitative inhomogeneous separation theorem or another independent arithmetic obstruction.",
    "Partial factorization checks all primes <=10000, not primality or factorization of the remaining cofactor. No candidate index is newly certified absent and the prior lower bound is unchanged."
    ],elapsed_seconds=perf_counter()-t0)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','prior_report_sha256')},indent=2),flush=True)

