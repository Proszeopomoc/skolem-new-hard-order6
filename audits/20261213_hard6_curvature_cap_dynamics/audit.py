"""Curvature and circular-cap area dynamics, unchanged hard6.
Global elementary bounds; no new candidate exclusions."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from time import perf_counter
from flint import arb,ctx
import json
ctx.prec=256
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_descartes_inversion_wedge'/'report.json'
alpha=2*arb.pi()-48*(arb(1)/8).atan()
beta=8*arb.pi()-48*(arb(4)/7).atan()
A0=4*(arb(1)/8).atan(); B0=4*(arb.pi()-(arb(7)/4).atan())
assert arb('0.314')<alpha<arb('0.315')
assert arb('0.213')<beta<arb('0.214')
# Rational bound certificate, independent of phase and of finite samples.
al,au,bu=Q(314,1000),Q(315,1000),Q(214,1000)
vmin,vmax=Q(19,2),Q(12)
assert 34*al-5*bu>vmin and 34*au+5*bu<vmax
assert 34*au**2+5*bu**2<Q(37,10)
assert 34*au**3+5*bu**3<Q(6,5)
crossmax=34*5*au*bu*(au+bu)
assert 34**2*al**3-17*bu**3-crossmax>29
assert 34**2*au**3+17*bu**3+crossmax<43
assert Q(29,12**3)>Q(1,60) and Q(43,1)/vmin**3<Q(1,19)
assert Q(12)*Q(6,5)/vmin**3+3*43*Q(37,10)/vmin**4<Q(2,25)
assert al-(au+bu)/7>Q(23,100) and au+(au+bu)/7<Q(2,5)
# Near |S| <=1: |cos theta| < 10/68 and |sin theta| > 98/100.
assert 1+Q(33,4)<10 and 1-Q(10,68)**2>Q(98,100)**2
assert 68*al*Q(98,100)-Q(33,4)*bu>19
assert 68*au+Q(33,4)*bu<24
# Cap area derivative with a=|S|/2 <= 1/2, r in (29,39).
radial=Q(2,3)*39*12/28**3*Q(1,2)
assert Q(19,39)-radial>Q(47,100)
assert Q(24,28)+radial<Q(9,10)
assert 29**2-Q(1,4)>28**2
def add(u,v):return u[0]+v[0],u[1]+v[1]
def sc(u,c):return u[0]*c,u[1]*c
def rot(u):return -u[1],u[0]
def dot(u,v):return u[0]*v[0]+u[1]*v[1]
def det(u,v):return u[0]*v[1]-u[1]*v[0]
def mag(u):return dot(u,u).sqrt()
def vec(theta,psi,sigma):
    p=(34*theta.cos(),34*theta.sin())
    b=(4*psi.cos()-psi.sin(),psi.cos()+4*psi.sin())
    q=(b[0],sigma*b[1])
    w=add(p,q)
    v=add(sc(rot(p),-alpha),sc(rot(q),-sigma*beta))
    acc=add(sc(p,-alpha**2),sc(q,-beta**2))
    jerk=add(sc(rot(p),alpha**3),sc(rot(q),sigma*beta**3))
    return w,v,acc,jerk
def checks(theta,psi,sigma,near=False):
    w,v,acc,jerk=vec(theta,psi,sigma)
    r=mag(w);speed=mag(v);K=det(v,acc)
    kap=K/speed**3
    kp=det(v,jerk)/speed**3-3*K*dot(v,acc)/speed**5
    omega=det(w,v)/r**2
    assert 29<r<39 and arb('9.5')<speed<12
    assert -43<K<-29 and -arb(1)/19<kap<-arb(1)/60
    assert abs(kp)<arb('0.08')
    assert -arb('0.4')<omega<-arb('0.23')
    if near:
        a=abs(w[0]);S=2*w[0];ds=2*v[0]
        assert 0<abs(S)<1 and 19<abs(ds)<24
        root=(r*r-a*a).sqrt()
        area=r*r*(a/r).asin()-a*root
        assert abs(S)**3/468<area<abs(S)**3/336
        da=v[0] if w[0]>0 else -v[0]
        dr=dot(w,v)/r
        dP=2*a*a/root*da+2*r*((a/r).asin()-a/root)*dr
        assert arb('0.47')*a*a<abs(dP)<arb('0.9')*a*a
        assert dP*da>0
    return float(kap.mid()),float(omega.mid())
start=perf_counter();count=0;nearcount=0;rr=[]
for j in range(86):
    theta=A0-alpha*j;psi=B0-beta*j
    for sigma in (-1,1):
        rr.append(checks(theta,psi,sigma));count+=1
# Synthetic phase controls validate the uniform near-crossing estimates;
# they are not claimed to be actual indices or zeros.
for j in range(64):
    psi=2*arb.pi()*j/64
    for S in (arb('0.5'),arb('-0.5'),arb('0.01'),arb('-0.01')):
        theta=((S-8*psi.cos()+2*psi.sin())/68).acos()
        for sign in (-1,1):
            for sigma in (-1,1):
                checks(sign*theta,psi,sigma,True);nearcount+=1
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256(src.read_bytes()).hexdigest(),
    angular_frequencies_per_gate=[float(alpha.mid()),float(beta.mid())],
    both_normalized_reflected_curves=dict(speed=["9.5","12"],signed_curvature=["-1/19","-1/60"],curvature_derivative_abs_upper="2/25",angular_velocity=["-2/5","-23/100"]),
    normalized_cap_area_bounds="|S_normalized|^3/468 < P < |S_normalized|^3/336 for 0<|S_normalized|<=1",
    cap_derivative_bounds="0.47*a^2<|dP/dt|<0.9*a^2, sign same as d|S_normalized|/dt, a=|S_normalized|/2",
    raw_cap_area_at_hypothetical_zero="n^3/(468*65^(n/2)) < P_raw < n^3/(336*65^(n/2))",
    cubic_crossing_order="P(t)/|t-t0|^3 tends to |S_normalized'(t0)|^3/(12*r(t0)) at unshifted real crossings",
    actual_curve_controls=count,synthetic_near_crossing_controls=nearcount,
    observed_signed_curvature_range=[min(x[0] for x in rr),max(x[0] for x in rr)],
    observed_angular_velocity_range=[min(x[1] for x in rr),max(x[1] for x in rr)],
    lower_bound_increased=False,upper_bound_found=False,lean_verified=False,
    proof=[
    "On the gate interpolate theta=A0-alpha*t, psi=B0-beta*t, where t=(n-4)/48. Set p=34 exp(i theta), b=(4+i)exp(i psi), w_sigma=p+b for sigma=1 and p+conj(b) for sigma=-1. Both real parts equal S(n)/(2R) at integral t, R=65^(n/2). The derivative vectors are v=-i alpha p-i sigma beta q, acceleration=-alpha^2 p-beta^2 q, jerk=i alpha^3 p+i sigma beta^3 q. The normalized radius is between 29 and39. By triangle inequality and rational angle bounds, 9.5<|v|<12. The signed cross product of velocity and acceleration is -(34^2 alpha^3+17 sigma beta^3+34 sqrt17 alpha sigma beta (alpha+sigma beta) cos(relative phase)); its magnitude lies between29 and43 with negative sign. Thus signed curvature K/|v|^3 is between -1/19 and -1/60. Differentiating gives det(v,jerk)/|v|^3-3K dot(v,acc)/|v|^5, bounded in absolute value by 2/25. These hold for all real t and both branches.",
    "Factor w_sigma=p(1+z) with |z|=sqrt17/34<1/8; |z'|<=|alpha-sigma beta|/8. Its argument derivative differs from -alpha by at most |alpha-sigma beta|/7. This bounds angular velocity between -2/5 and -23/100. The signed area swept per unit t is det(w,v)/2=r^2 omega/2, strictly negative and bounded away from zero. These are geometric bounds on normalized interpolated orbits, not the original expanding curve.",
    "For both branches define a=|Re w|=|S_normalized|/2, r=|w|, cap P=r^2 asin(a/r)-a sqrt(r^2-a^2). Its partial derivative in a is 2a^2/sqrt(r^2-a^2), so P=integral_0^a 2u^2/sqrt(r^2-u^2) du. If a<=1/2 then r>29 and sqrt(r^2-a^2)>28, r<39, giving |S_normalized|^3/468<P<|S_normalized|^3/336. The raw cap scales by R^2. At a hypothetical zero S_normalized=-n/R, so n^3/(468R)<P_raw<n^3/(336R). This sharpens the previous rectangle bound by a constant factor but is not a new exclusion.",
    "When 0<|S_normalized|<=1, |cos theta|<10/68 and |sin theta|>0.98, so 19<|S_normalized'|<24. Then 9.5<|a'|<12 and |r'|<=12. Differentiating the integral in r bounds |P_r| by (2/3)*a^3*39/28^3. Consequently the term P_a*a' dominates P_r*r'; 0.47*a^2<|P'|<0.9*a^2 and sign P'=sign a'. The local area minimum is exactly the unshifted real crossing. At a crossing t0, P(t) is asymptotic to |S_normalized'(t0)|^3 |t-t0|^3/(12*r(t0)). This proves that using area or its derivative alone changes the order of smallness but cannot supply an independent restriction on the distance from a crossing to an integral gate index.",
    "No discrete lattice quantization of curved segment area or of curvature is justified. The real interpolations have transverse crossings; strict nonzero curvature and angular velocity coexist with them. A new arithmetic estimate on proximity of integer t to those crossings is still necessary. All numerical checks validate bounds, not a global index exclusion."
    ],elapsed_seconds=perf_counter()-start)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='proof'},indent=2),flush=True)

