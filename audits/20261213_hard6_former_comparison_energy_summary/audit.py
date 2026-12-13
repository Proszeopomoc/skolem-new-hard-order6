"""Reproduce the solved former order-six case; contrast hard6.
Energy/turning-point test, no new lower-bound search."""
from pathlib import Path
from math import gcd
from hashlib import sha256
from time import perf_counter
from fractions import Fraction as F
import json
P=Path(__file__).resolve().parents[1]
names=['20261212_hard6_discrete_orbit_axis','20261212_sol_hard6_comparison','20261212_phase_global_certificate','20261213_hard6_kepler_normal_rotation','20261213_hard6_lower_bound_dependence','20261213_hard6_joint_full_root_contact','20261213_hard6_upper_only_subspace_triangle','20261213_hard6_three_upper_routes','20261213_hard6_circular_propagator_two_observations']
paths=[P/x/'report.json' for x in names]
for f in paths:assert f.exists(),f
arch=json.loads(paths[0].read_text())
assert [r['global_complete'] for r in arch['rows']]==[True,False]
assert arch['rows'][0]['exact_zeros']==[]
A=(8,1);B=(-4,7)
def mul(a,b,m=None):
    x,y=a;z,w=b;t=x*z-y*w,x*w+y*z
    return t if m is None else tuple(v%m for v in t)
def pw(a,n,m=None):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a,m)
        a=mul(a,a,m);n//=2
    return r
def norm(a):return sum(x*x for x in a)
def S(n,old=False,m=None):
    a,b=pw(A,n,m);c,d=pw(B,n,m)
    x=8*a+4*c if old else 68*a+8*c-2*d
    return x if m is None else x%m
def vp(n,p):
    k=0
    while n%p==0:n//=p;k+=1
    return k
start=perf_counter()
assert pw(A,48,48)==pw(B,48,48)==(1,0)
gates=[[n for n in range(48) if (S(n,old)+n)%48==0] for old in (True,False)]
assert gates==[[36],[4]]
assert pw(A,12,23)==pw(B,12,23)==(0,21)
assert pw(A,24,23)==pw(B,24,23)==(19,0)
assert pw(A,528,23)==pw(B,528,23)==(1,0)
old_axis=0;new_axis=0;rows=[]
for n in range(36,528,48):
    assert pw(A,n,23)[0]==pw(B,n,23)[0]==0
    old_axis+=1
for n in range(4,528,48):
    a,b=pw(A,n,23);c,d=pw(B,n,23)
    assert a!=0 and c==0 and d!=0 and S(n,False,23)!=0
    rows.append([n,a,b,c,d,S(n,False,23)])
    new_axis+=1
# Exact adversarial valuation controls: m=12 mod24 and n=36 mod48.
old_lifts=0
for k in (0,1,2,4,8,16,32,64):
    m0=36*pow(pow(23,k,48),-1,48)%48
    for j in (0,1,2,23,47):
        m=m0+48*j
        if not m or m%23==0:continue
        n=23**k*m
        assert n%48==36 and m%24==12 and vp(n,23)==k
        modulus=23**(k+1)
        assert pw(A,n,modulus)[0]==pw(B,n,modulus)[0]==0
        assert (S(n,True,modulus)+n)%modulus==n%modulus!=0
        old_lifts+=1
# Recheck both exact energies and shared characteristic recurrence on old range.
coeff=[10,-19,532,-5267,8970,-4225]
for old in (True,False):
    seq=[S(n,old)+n for n in range(87)]
    for n in range(6,len(seq)):
        assert seq[n]==sum(c*seq[n-j-1] for j,c in enumerate(coeff))
energy=0
for n in range(4,4097,48):
    a,b=pw(A,n);c,d=pw(B,n);Q=65**n
    assert a*a+b*b==c*c+d*d==Q
    # Raw normalized oscillator position and quadrature pairs.
    for x,y,z,w,M,N in [(8*a,8*b,4*c,4*d,64,16),(68*a,68*b,8*c-2*d,2*c+8*d,4624,68)]:
        assert x*x+y*y==M*Q and z*z+w*w==N*Q
        assert (x+z)**2+(x-z)**2==2*(x*x+z*z)
        energy+=1
# On the zero curve of normalized S, both examples admit a transverse
# crossing at theta=psi=pi/2 (phase of second oscillator absorbed).
# At a fixed F=0, F''=(beta²-alpha²)*X varies with X; choose X=0 or X=1
# within both amplitudes. Thus no autonomous single-valued force -V'(F).
al,au,bl,bu=F(314,1000),F(315,1000),F(213,1000),F(214,1000)
assert al>bu
# Old near-zero band |F|<=1 implies |X|<=5, |X'|>=alpha*sqrt(39).
# sqrt(39)>6, |Y'|<=4 beta. New bound from prior curvature audit.
assert 6*al-4*bu>1
assert 68*al*F(98,100)-F(33,4)*bu>19
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    input_hashes={p.parent.name:sha256(p.read_bytes()).hexdigest() for p in paths},
    former=dict(formula="8Re(A^n)+4Re(B^n)+n",order=6,gate=36,global_complete=True,zeros=[],axis_prime=23,valuation_identity="v23(F_old(n))=v23(n) for n=36 mod48",axis_checks=old_axis,valuation_controls=old_lifts),
    current=dict(formula="68Re(A^n)+8Re(B^n)-2Im(B^n)+n",order=6,gate=4,global_complete=False,axis_table_columns=["n mod528","Re A^n","Im A^n","Re B^n","Im B^n","S mod23"],axis_table=rows,axis_checks=new_axis,consequence="23 does not divide n at a zero; the old adaptive valuation contradiction does not transfer."),
    energy=dict(normalized_amplitudes_old=[8,4],normalized_amplitudes_current=["68","sqrt(68)"],invariants="X'^2+alpha^2 X^2=alpha^2 A1^2; Y'^2+beta^2 Y^2=beta^2 A2^2",force="F''=-beta^2 F-(alpha^2-beta^2)X",single_variable_potential_exists=False,zero_curve_accessible=True,old_near_zero_speed_abs_lower=1,current_near_zero_speed_abs_lower=19,exact_energy_controls=energy),
    comparison="Former solved by synchronized finite-field axis and adaptive prime valuation, not merely by orbital geometry. Current has same characteristic roots but different coefficients, imaginary projection and incompatible gate.",
    priorities=["Find an adaptive prime-valuation obstruction covering every surviving index, rather than a fixed finite sieve.","Seek effective separation for the existing 13-adic contact or an independent low-height observation.","Do not treat new geometric observables derived from the same phases as independent constraints."],
    lower_bound_increased=False,upper_bound_found_current=False,lean_verified=False,
    proof=[
    "The archived global certificate for former_Sol is 20261212_hard6_discrete_orbit_axis, not the earlier incomplete finite comparison. Exact mod48 cycles give gates 36 and4 respectively. Both A^12 and B^12 equal 21i modulo23, and their squares are real and nonzero. If n=36 mod48 and n=23^k*m with 23 not dividing m, then m=12 mod24 since 23=-1 mod24. Therefore the two real parts vanish mod23 at m. For any odd prime p, if p^s divides the real part of a Gaussian integer, s>=1, the binomial expansion of its p-th power shows p^(s+1) divides its real part: the pure real term has exponent p and all other real terms contain an odd positive power of that real coordinate and a binomial coefficient divisible by p. Iterating gives both real parts divisible by23^(k+1) at n. Hence v23(F_old(n))=k exactly, contradicting a zero. The only possible gate excludes n=0. This proves the former case globally.",
    "For the current gate 4 mod48 the exact complete period modulo23 is covered by eleven rows modulo528. A^n has nonzero real part in every row, while B^n is pure imaginary; the coefficient -2 of its imaginary part also changes the measured projection. S(n) is nonzero modulo23 throughout the gate. If 23 divides n then F_new(n)=S(n)+n is nonzero modulo23, so a hypothetical zero is a 23-adic unit. This excludes only one index prime, not all indices. No new lower bound is computed.",
    "For normalized real interpolation write X=A1 cos(theta), Y=A2 cos(phi), theta'=-alpha, phi'=-beta. A1,A2 are 8,4 for former and68,sqrt68 for current, absorbing the second coefficient phase. Each independent oscillator has constant energy (X'^2+alpha^2 X^2)/2, respectively for Y. Their sum projection F=X+Y satisfies F''=-beta^2 F-(alpha^2-beta^2)X. Since alpha!=beta, on the full phase torus F=0 occurs with X=Y=0 and also X=1,Y=-1; both values lie within both amplitude ranges. At these states F'' differs. Thus no single-valued autonomous potential of F alone reproduces this two-oscillator dynamics on the whole phase torus. By density of the two phases the same obstruction applies to a continuous force law on the actual orbit. The conserved two-dimensional energy permits the zero curve and is not an energy barrier. On |F|<=1 in the former case, |X|<=5 so |X'|>=alpha sqrt39>6 alpha and |Y'|<=4 beta, giving |F'|>1. In current case the earlier bound |F'|>19 applies. Both have transverse crossings, so this geometric distinction does not explain the earlier arithmetic solution.",
    "The same characteristic recurrence is verified in both cases. The energy test and old proof reconstruction use exact arithmetic and rational certified bounds from prior audits. No current zero is found or excluded beyond the earlier lower bound by this work. The previous report's at-most-one-root and lower bound remain separate from any effective upper bound. No Lean formalization is claimed."
    ],elapsed_seconds=perf_counter()-start)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','input_hashes')},indent=2),flush=True)

