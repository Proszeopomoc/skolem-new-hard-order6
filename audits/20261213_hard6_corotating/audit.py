"""Co-rotating gate geometry and exact separation; original sequence unchanged."""
from fractions import Fraction as Q
from pathlib import Path
import json, math
def atan_bounds(x, N=100):
    s=sum(((-1)**j*x**(2*j+1)/ (2*j+1) for j in range(N)), Q(0))
    t=s+(-1)**N*x**(2*N+1)/(2*N+1)
    return min(s,t),max(s,t)
a,b=atan_bounds(Q(1,5)); c,d=atan_bounds(Q(1,239))
pl,ph=16*a-4*d,16*b-4*c
assert Q(314159,100000)<pl<ph<Q(314160,100000)
a,b=atan_bounds(Q(1,2))
xl,xh=96*a-14*ph,96*b-14*pl
a,b=atan_bounds(Q(2,3))
yl,yh=18*pl-96*b,18*ph-96*a
assert Q(52787,100000)<xl<xh<Q(52788,100000)
assert Q(10041,100000)<yl<yh<Q(10042,100000)
# x,y are negative principal angle steps; T is circle map of degree -1.
# tau'(phi) = -1139/|34 e^(i phi)+(4+i)|^2.
# g'= -x_abs - y_abs*1139/|D|^2.
r=Q(33,8)
assert r*r>17
lo=xl+yl*(34-r)/(34+r)
hi=xh+yh*(34+r)/(34-r)
assert Q(606,1000)<lo<hi<Q(657,1000)
# |g''| <= y_abs^2 * 1139*2*34*sqrt(17)/(34-sqrt(17))^4
curv=yh*yh*1139*68*r/(34-r)**4
assert curv<Q(5,1000)
assert 2*pl/Q(657,1000)>Q(956,100)
assert 2*ph/Q(606,1000)<Q(1037,100)
# At an integer zero, chord distance = n/(rho^n |D|).
# Shortest angular distance <= pi/2*chord; g is strictly monotone onto R.
# Hence a continuous coincidence t* is within 0.1*n/rho^n in gate steps.
assert ph/(2*Q(606,1000)*(34-r))<Q(1,10)
# Exact integer separation for ALL possible zeros, independent of phase estimates.
# For even n>=4, R=65^(n/2), n/R<=4/65^2<1/4 (induction).
# At a zero 68*|Re A^n| <= sqrt(68)*R+n < (33/4+1/4)*R.
# Thus |Re A^n|<R/8. If n and n+h both zeros, determinant identity
# Im(A^(n+h)*conj(A^n))=65^n*Im(A^h) forces |Im(A^h)|<65^(h/2)/4.
def mul(a,b):
    x,y=a;z,w=b
    return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(a,r)
        n//=2
        if n:a=mul(a,a)
    return r
assert 4*4<65**2
assert Q(33,4)**2>68
rows=[]
for j in range(1,11):
    h=48*j
    re,im=pw((8,1),h)
    R=65**(h//2)
    assert re*re+im*im==R*R
    excluded=16*im*im>R*R
    rows.append(dict(gate_step=j,index_gap=h,excluded=excluded,normalized_abs_im=float(Q(abs(im),R))))
assert all(x["excluded"] for x in rows[:9])
assert not rows[9]["excluded"]
# Independent numeric check of circle-map derivative, NOT part of the proof.
x=-(float(xl)+float(xh))/2;y=-(float(yl)+float(yh))/2
speeds=[]
for k in range(10001):
    phi=8*math.atan(2/3)+y*k
    d2=1156+17+68*(4*math.cos(phi)+math.sin(phi))
    speeds.append(-x-y*1139/d2)
assert min(speeds)>0.606 and max(speeds)<0.657
out=dict(exact_rational_certificate=True,gate="n=48k+4",x_speed=float(x),y_speed=float(y),
    relative_speed_lower=0.606,relative_speed_upper=0.657,absolute_curvature_upper=0.005,
    crossing_spacing_gate_steps=[9.56,10.37],zero_near_crossing_bound="0.1*n/65^(n/2) gate steps",
    integer_pair_separation="Any two distinct nonnegative zeros would differ by at least 480 indices (not a global upper bound; prior at-most-one results may be stronger).",
    gap_certificate=rows,numeric_controls=len(speeds),numeric_speed_min=min(speeds),numeric_speed_max=max(speeds),
    upper_bound_found=False,lean_verified=False,
    limitations="Monotonicity and curvature refer to a real interpolation of sampled gate phases, not the original continuous-time interpolation. They give no effective lower bound on distance of crossing times to integers. Need an additional Diophantine separation result. No novelty claim.")
Path(__file__).with_name("report.json").write_text(json.dumps(out,indent=2))
print(json.dumps(out),flush=True)

