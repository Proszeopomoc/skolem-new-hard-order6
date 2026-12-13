"""Minus on orbital velocities and accelerations: exact centered shift operators.
No change to the original hard6 recurrence. All tests are exact rational/integer.
"""
from pathlib import Path
from fractions import Fraction as Q
from time import perf_counter
import json
A=(8,1);B=(-4,7)
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(a,r)
        a=mul(a,a);n//=2
    return r
def conj(a):return a[0],-a[1]
h=48;q=65**24
aa,ab=pw(A,h),pw(B,h)
assert all(x*x+y*y==q*q for x,y in (aa,ab))
ca,sa=map(lambda x:Q(x,q),aa)
cb,sb=map(lambda x:Q(x,q),ab)
assert ca!=cb and sa!=0 and sb!=0
assert Q(309,1000)<abs(sa)<Q(310,1000)
assert abs(sb)<Q(213,1000)
assert abs(ca-cb)<Q(3,100)
assert abs(ca)<=1
# n>=4 even: lambda=n/65^(n/2)<1/1000, since step +2
# multiplies n by at most 3/2 and denominator by 65.
assert 4*1000<65**2 and Q(3,2)<65
# At a near-null |S|<1/1000, |P|<=sqrt68+1/1000<9,
# hence |J|>67.4, while |Q_B|,|K|<=sqrt68<9.
assert 68<(Q(9)-Q(1,1000))**2
assert 68**2-9**2>Q(337,5)**2
mean_upper=9*abs(ca-cb)+Q(1,1000)
velocity_lower=Q(337,5)*abs(sa)-9*abs(sb)
assert mean_upper<Q(271,1000)
assert velocity_lower>Q(188,10)
assert velocity_lower-mean_upper-Q(1,1000)>Q(185,10)
# For an actual zero at n>=52, the neighboring gate indices n+-48
# are nonnegative and lambda at either is <1/1000.
# S(n+48)=mean-velocity, S(n-48)=mean+velocity.
# Thus normalized full values are opposite sign and both abs>18.5.
def parts(n):
    x,y=pw(A,n);z,w=pw(B,n);R=65**(n//2)
    return (Q(68*x,R),Q(8*z-2*w,R),Q(68*y,R),Q(2*z+8*w,R))
def S(n):
    p,b,j,k=parts(n);return p+b
def F(n):return S(n)+Q(n,65**(n//2))
def L(fun,n,c):
    return fun(n+h)+fun(n-h)-2*c*fun(n)
t0=perf_counter();checks=0;near=0
for n in range(100,4097,48):
    p,b,j,k=parts(n)
    assert p*p+j*j==68**2 and b*b+k*k==68
    plus,minus=S(n+h),S(n-h)
    assert (plus+minus)/2==ca*p+cb*b
    assert (minus-plus)/2==sa*j+sb*k
    assert L(S,n,cb)==2*(ca-cb)*p
    assert L(S,n,ca)==2*(cb-ca)*b
    assert L(lambda t:L(S,t,cb),n,ca)==0
    lam=lambda t:Q(t,65**(t//2))
    assert L(F,n,cb)==2*(ca-cb)*p+L(lam,n,cb)
    assert L(F,n,ca)==2*(cb-ca)*b+L(lam,n,ca)
    assert L(lambda t:L(F,t,cb),n,ca)==L(lambda t:L(lam,t,cb),n,ca)
    checks+=8
    if abs(S(n))<Q(1,1000):
        near+=1
        assert F(n+h)*F(n-h)<0 and min(abs(F(n+h)),abs(F(n-h)))>Q(185,10)
# Exact synthetic real-phase witness: choose B=(1,0) normalized;
# P=-8-lambda, Q_B=8; J=sqrt(68^2-P^2), K=2.
# For every lambda in (0,1/1000), this satisfies both circles
# and F=0. Centered B-eliminator on S is nevertheless nonzero:
# 2(ca-cb)*P != 0. No actual orbit membership is asserted.
for lam in (Q(1,10000),Q(1,1000000),Q(4,65**2)):
    p=-8-lam;b=Q(8);k=Q(2)
    assert p+b+lam==0 and 68**2-p*p>0 and b*b+k*k==68
    assert 2*(ca-cb)*p!=0
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    step=h,cos_A=float(ca),cos_B=float(cb),sin_A=float(sa),sin_B=float(sb),
    centered_elimination_exact=True,centered_composition_eliminates_both=True,
    mean_upper=float(mean_upper),velocity_lower=float(velocity_lower),
    necessary_neighbor_signs_opposite=True,necessary_neighbor_normalized_abs_gt=18.5,
    exact_identity_checks=checks,actual_near_null_samples=near,
    elapsed_seconds=perf_counter()-t0,upper_bound_found=False,lean_verified=False,
    proof=[
    "On the gate set S(n)=(u_n-n)/65^(n/2), f(n)=u_n/65^(n/2), lambda(n)=n/65^(n/2). Define P=68 Re(A^n)/R, J=68 Im(A^n)/R, Q_B=(8 Re(B^n)-2 Im(B^n))/R, K=(2 Re(B^n)+8 Im(B^n))/R. P^2+J^2=68^2 and Q_B^2+K^2=68. Let E shift n by 48. With c_A=Re(A^48)/65^24 and c_B similarly, L_B=E+E^-1-2c_B eliminates B exactly, giving L_B S=2(c_A-c_B)P. L_A eliminates A, and L_A L_B S=0. Applying to f adds the explicit known lambda terms. This is a linear change of readout, not an implication from f(n)=0 to L_B f(n)=0.",
    "At |S(n)|<1/1000 the circle constraints give |P|<9, |J|>67.4, |Q_B|,|K|<9. The centered mean is c_A*S+(c_B-c_A)*Q_B, bounded by 0.271, while the central velocity (S(n-48)-S(n+48))/2=sin_A*J+sin_B*K has abs greater than 18.8, using exact rational constants. After adding lambda at neighbors, their signs are opposite and each absolute normalized value exceeds 18.5. Every possible zero lies in the near-null region. n=4 is excluded directly by the original value 228720, so the two neighbors are valid.",
    "The relaxed real-phase witness with B=(1,0) and P=-8-lambda realizes f=0 while L_B S is nonzero, for all sufficiently small positive lambda. Thus the elimination identities plus real circle geometry alone do not contradict the zero condition. Arithmetic membership in the specific Gaussian powers remains essential."
    ],limitations="The neighboring-value conclusion is conditional on a zero or near-null, not detection of any zero. No actual near-null sample is required for the exact universal inequality; the finite checks verify identities, not the general Skolem claim. No new upper bound. No claim that all uses of difference operators fail; only the direct elimination transfer is invalid. No Lean verification.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='proof'},ensure_ascii=False),flush=True)

