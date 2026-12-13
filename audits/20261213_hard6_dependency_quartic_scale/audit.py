"""Dependency audit and inverse recovery of orbital scale from one quartic.
No new lower bound, no search for zero indices."""
from pathlib import Path
from math import isqrt,gcd
from hashlib import sha256
from time import perf_counter
import json
P=Path(__file__).resolve().parents[1]
names=['20261213_hard6_inverse_minimum_readout','20261213_hard6_triangle_inverse','20261213_hard6_joint_full_root_contact','20261213_hard6_upper_only_subspace_triangle','20261213_hard6_mixed_newton_tail_word','20261213_hard6_lower_bound_dependence']
paths=[P/x/'report.json' for x in names]
for f in paths:assert f.exists()
def mul(a,b,m=None):
    x,y=a;z,w=b;t=(x*z-y*w,x*w+y*z)
    return t if m is None else tuple(v%m for v in t)
def pw(a,n,m=None):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a,m)
        a=mul(a,a,m);n//=2
    return r
def orbit(n,m=None):
    x,y=mul((34,0),pw((8,1),n,m),m)
    v,w=mul((4,1),pw((-4,7),n,m),m)
    return x,y,v,w
def poly(a,t,z):
    d=z-t;Q=a*a+t*t;J=a*a+z*z
    return [(d*d-Q-J)**2-4*Q*J,-4*d**3+4*d*(Q+J),6*d*d-2*(Q+J),-4*d,1]
start=perf_counter()
modular=[]
for p in (17,67):
    period=(p*p-1)//gcd(p*p-1,48)
    assert pw((8,1),48*period,p)==pw((-4,7),48*period,p)==(1,0)
    residues=set()
    for j in range(period):
        x,y,v,w=orbit(4+48*j,p)
        residues.add((x+v)%p)
    assert 0 not in residues
    modular.append(dict(p=p,period=period,nonzero_residues=sorted(residues)))
# Read back the integer scale from coefficients alone. At a hypothetical zero
# the signs of y-w and y+w agree, |y|>|w|, so the same inverse applies.
def recover(f):
    b0,b1,b2,b3,b4=f
    assert b4==1 and b3%4==0
    d=-b3//4
    assert d>0 and b0<0
    a2,rem=divmod(-b0,4*d*d);assert rem==0
    a=isqrt(a2);assert a*a==a2
    H,rem=divmod(6*d*d-b2,2);assert rem==0
    C2=2*(H-2*a*a)-d*d;C=isqrt(C2);assert C*C==C2
    assert C>d and C%2==d%2==0
    t,z=(C-d)//2,(C+d)//2
    assert poly(a,t,z)==f
    # S=44 mod48 uniquely fixes sign since -44!=44 mod48.
    poss=[s for s in (-a,a) if 2*s%48==44];assert len(poss)==1
    s=poss[0];assert gcd(s,1139)==1
    Y,W=C//2,d//2
    K=68*s*s+67*Y*Y-4556*W*W
    assert K>=0
    k=isqrt(K);assert k*k==K
    candidates=set()
    for q in (68*s+k,68*s-k):
        if q%67==0:candidates.add(q//67)
    assert len(candidates)==1
    x=candidates.pop();v=s-x
    assert x%34==Y%34==0
    R2,rem=divmod(x*x+Y*Y,1156);assert rem==0
    assert v*v+W*W==17*R2
    return a,s,t,z,x,Y,v,W,R2
count=0;bad=0;roundtrip=0
for n in range(4,4097,48):
    R2=65**n;x,y,v,w=orbit(n);s=x+v
    assert s%17!=0 and s%67!=0
    assert 2*s%48==44
    t,z=sorted([abs(y-w),abs(y+w)])
    if abs(y)<=abs(w):bad+=1;continue
    f=poly(abs(s),t,z)
    a,ss,tt,zz,xx,Y,vv,W,q=recover(f)
    assert (ss,xx,Y,vv,W,q)==(s,x,abs(y),v,abs(w),R2)
    assert a==abs(s) and (tt,zz)==(t,z)
    # Exact power check, no real logarithm needed.
    r=q;index=0
    while r%65==0:r//=65;index+=1
    assert r==1 and index==n
    roundtrip+=1;count+=1
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    input_hashes={p.parent.name:sha256(p.read_bytes()).hexdigest() for p in paths},
    new_gate_consequence="gcd(S/2,1139)=1, hence gcd(n,1139)=1 at a zero",
    modular_certificates=modular,
    exact_inverse_from_quartic=["a^2=-c0/(4*d^2), d=-c3/4","H=(6*d^2-c2)/2","C=sqrt(2*(H-2*a^2)-d^2)","t=(C-d)/2,z=(C+d)/2","s=sign-fixed a via 2*s=44 mod48","Y=C/2,W=d/2","K=68*s^2+67*Y^2-4556*W^2","x=(68*s +/- sqrt(K))/67, unique integer","R^2=(x^2+Y^2)/1156"],
    at_zero_quartic_necessary_condition="s=-n/2 and R^2=65^n",
    actual_inverse_checks=count,other_sign_branch_skipped=bad,exact_scale_roundtrips=roundtrip,
    dependency_groups=[
      dict(name="Geometry/readout",depends_on="same four integer coordinates and chosen auxiliary motion",includes="chord, cap, tangents, inradius, rolling, Dmin, angular speed, acceleration, trace, norm, quartic",independent_upper_bound=False),
      dict(name="Local arithmetic",depends_on="full and split prime interpolations",includes="Strassmann, Hensel/Newton, CRT, exact contacts, tail word",independent_upper_bound=False),
      dict(name="Homogeneous relation height",depends_on="Gaussian coprimality at 5 and 13",includes="triangle inverse, relation height lower bound",independent_upper_bound=False),
      dict(name="Global separation",depends_on="classical subspace theorem",includes="eventual exponential lower bound on |S|",independent_upper_bound=False)],
    remaining_target="Effective upper bound on exceptional relation height valid on n>=2^37759, or direct proof of nonintegrality of any full p-adic root.",
    lower_bound_increased=False,upper_bound_found=False,lean_verified=False,
    proof=[
    "On n=4 mod48, exact enumeration of a complete gate period modulo each of 17 and67 proves s=Re(34 A^n+(4+i)B^n) is never zero modulo either prime. The periods (p^2-1)/gcd(p^2-1,48) are justified by the checked periodic powers of A,B. Thus gcd(s,17*67)=1. At a zero 2s=-n, hence gcd(n,1139)=1. This is a necessary arithmetic restriction, not a global index exclusion or a new numerical lower bound.",
    "Use the previous quartic minimal polynomial of D0: f(X)=(X-d)^4-2H(X-d)^2+(Q-J)^2, with d=z-t>0, H=Q+J, Q=a^2+t^2,J=a^2+z^2. The constant term is -4a^2d^2; the cubic coefficient is -4d; the quadratic coefficient is 6d^2-2H. Therefore these coefficients recover a,d,H, then C=t+z from C^2=2(H-2a^2)-d^2. They recover the two heights exactly. At a hypothetical zero the prior bound |y|>33R>|w| ensures Y=|y|=C/2,W=|w|=d/2. This also applies to every actual tested index where |y|>|w|. The sign of s=x+v is determined by 2s=44 mod48, because the two signs give different residues.",
    "Writing x+iy=34 A^n and v+iw=(4+i)B^n, the exact norm relations x^2+y^2=1156 R^2 and v^2+w^2=17 R^2 imply x^2+Y^2=68*((s-x)^2+W^2). Rearranging gives 67x^2-136s x+68s^2+68W^2-Y^2=0, so its discriminant divided by four is K=68s^2+67Y^2-4556W^2=(67x-68s)^2. The two real candidate roots sum to 136s/67. If both were integers, 67 would divide s, impossible by the first certificate. Thus precisely one integer root exists for the actual orbital data; it recovers x, v=s-x and R^2. The quartic contains enough information to read both the chord and scale, not just |S|. For a hypothetical zero, the recovered s must be -n/2 and R^2 must be 65^n.",
    "These inverse formulas do not generate the unknown quartic independently: its coefficients depend on the unknown orbital coordinates and their size grows with n. The repeated division test merely verifies the known scale on the controls. Thus the inversion is a compression/dependency result, not a faster algorithm for locating unknown zeros. The geometry, rolling observables, and algebraic minimum are dependent descriptions. The modular restrictions and homogeneous Gaussian height inequality add arithmetic content; the classical subspace theorem gives eventual separation but no usable explicit threshold here. No new index scan, no increase of the lower bound, no effective upper bound."
    ],elapsed_seconds=perf_counter()-start)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','input_hashes')},indent=2),flush=True)

