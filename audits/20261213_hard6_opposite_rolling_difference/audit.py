"""Opposite equal rolling wheels: differential spin and fixed-frame bounds.
No new index search. Exact rational bounds with independent Arb controls."""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from time import perf_counter
from flint import arb,ctx
import json
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_rolling_auxiliary_spin'/'report.json'
assert src.exists()
ctx.prec=256
start=perf_counter()
# At a hypothetical zero: R=65^(n/2), a=n/2<R/2,
# 28R<t<z<39R, both guide radii <39R, z-t<10R.
# r=2a^2/(t+z+sqrt(t^2+a^2)+sqrt(z^2+a^2)).
# Hence a^2/(78R)<r<a^2/(56R).
# Use sqrt(1+(a/T)^2)<101/100, verified exactly.
assert 1+F(1,56**2)<F(101,100)**2
# Ratio dL/dphi lies between a^2/(3T sqrt(1+(a/T)^2))
# and a^2 sqrt(1+(a/T)^2)/(3T).
low=F(56,3*39)/F(101,100)
high=F(78,3*28)*F(101,100)
assert low>F(2,5) and high<F(19,20)
assert 2*F(1,2)*10/(28**2)==F(5,392)
assert 2*F(5,392)==F(5,196)
# Algebraic checks on actual orbit data and synthetic short chords.
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,a)
        a=mul(a,a);n//=2
    return r
actual=0;symbolic=0
for n in range(4,4097,48):
    R=65**(n//2);a,b=pw((8,1),n);c,d=pw((-4,7),n)
    x,y=34*a,34*b
    z,w=mul((4,1),(c,d))
    s=x+z;t=y-w;v=y+w
    assert 2*s==68*a+8*c-2*d
    assert 29**2*R*R<s*s+t*t<39**2*R*R
    assert 29**2*R*R<s*s+v*v<39**2*R*R
    assert t!=v and abs(t-v)<10*R
    actual+=1
    assert n<R
    aa=n//2;tt=29*R;zz=37*R
    assert 28*R<tt<zz<39*R and zz-tt<10*R
    assert aa*aa+zz*zz<39**2*R*R
    symbolic+=1
# Independent numerical checks on normalized synthetic short-chord data.
# They are not claimed to be actual zeros. Exact inequalities above cover
# all n, even when the real differences are too small to evaluate directly.
numeric=0;ratios=[];outside=[];inside=[]
for i in range(1,17):
    a=arb(i)/40
    for j in range(1,17):
        t=28+arb(j)/16
        z=t+arb(j)/2
        Q=(t*t+a*a).sqrt();J=(z*z+a*a).sqrt()
        assert 28<t<z<39 and J<39 and z-t<10
        r=2*a*a/(t+z+Q+J)
        assert a*a/78<r<a*a/56
        p=2*(a/t).atan();q=2*(a/z).atan()
        L=Q*p;K=J*q
        dphi=p-q;dspin=(L-K)/r
        ratio=dspin/dphi
        assert dphi>0 and dspin>0
        assert arb(2)/5<ratio<arb(19)/20
        ext=dphi+dspin;inner=dphi-dspin
        assert dphi/20<inner<3*dphi/5
        assert 7*dphi/5<ext<39*dphi/20
        assert ext<5*(2*a)/196 and ext<2*arb.pi()
        assert 2*a*(z-t)/39**2<dphi<2*a*(z-t)/28**2
        numeric+=1;ratios.append(float(ratio.mid()))
        outside.append(float(ext.mid()));inside.append(float(inner.mid()))
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256(src.read_bytes()).hexdigest(),
    relative_spin_ratio_bounds="2/5 < ((L(t)-L(z))/r)/(phi(t)-phi(z)) < 19/20",
    fixed_frame_external_difference="Delta_phi+Delta_L/r",
    fixed_frame_internal_difference="Delta_phi-Delta_L/r",
    zero_necessary_external_difference="0<Delta_ext<5*n/(196*65^(n/2)) radians",
    zero_necessary_internal_difference="Delta_phi/20<Delta_int<3*Delta_phi/5",
    zero_necessary_lower_bound="Delta_int > a*(z-t)/(10*39^2*R^2)",
    integer_turn_closure_excluded_for_this_auxiliary_traversal=True,
    closure_forced_by_original_zero=False,
    actual_orbit_identity_controls=actual,synthetic_exact_controls=symbolic,
    synthetic_arb_controls=numeric,observed_synthetic_ratio_range=[min(ratios),max(ratios)],
    lower_bound_increased=False,upper_bound_found=False,lean_verified=False,
    proof=[
    "For an unchanged original gate index n=4 mod48, write 34 A^n=x+iy and (4+i) B^n=c+iw. At a hypothetical zero a=|x+c|=n/2, the two heights t,z=|y-w|,|y+w| after sorting satisfy 28R<t<z<39R, z-t<10R, with R=65^(n/2); both guide radii lie between 29R and39R. The inequality t!=z follows from the earlier nonsquare radius-product certificate (Q=9,J=8 mod11). Also a<R/2. For the incircle from the tangent triangle, r=2a^2/(t+z+sqrt(t^2+a^2)+sqrt(z^2+a^2)), giving a^2/(78R)<r<a^2/(56R).",
    "For intermediate height T in [t,z], set phi(T)=2 atan(a/T), L(T)=sqrt(T^2+a^2)*phi(T). Both are strictly decreasing: phi'=-2a/(T^2+a^2), L'=-2(a-T atan(a/T))/sqrt(T^2+a^2). Their derivative ratio is sqrt(T^2+a^2)*(a-T atan(a/T))/a. Since x-atan(x)=integral_0^x u^2/(1+u^2) du, it lies between x^3/(3(1+x^2)) and x^3/3 for x>0. Thus a^2/(3T sqrt(1+(a/T)^2)) <= L'/phi' <= a^2 sqrt(1+(a/T)^2)/(3T). Here sqrt(1+(a/T)^2)<101/100. Dividing by r, the exact rational bounds in the code give 2/5 < L'/(r*phi') < 19/20. Integration against the positive measure -phi' dT proves the same bounds for Delta_L/(r Delta_phi), where Delta_L=L(t)-L(z)>0 and Delta_phi=phi(t)-phi(z)>0.",
    "Equal wheels moving in opposite directions, with the same radius r, accumulate net relative spin Delta_L/r. If both roll externally, their fixed-frame signed phase difference is Delta_ext=Delta_phi+Delta_L/r; if both roll internally, it is Delta_int=Delta_phi-Delta_L/r, using the same oriented guide conventions. The two bounds imply 7 Delta_phi/5<Delta_ext<39 Delta_phi/20 and Delta_phi/20<Delta_int<3 Delta_phi/5. Since Delta_phi=integral_t^z 2a/(T^2+a^2) dT and 28R<sqrt(T^2+a^2)<39R, it is between 2a(z-t)/(39R)^2 and 2a(z-t)/(28R)^2. In particular 0<Delta_ext<5n/(196R), which is less than one radian, and Delta_int>a(z-t)/(10*39^2*R^2). Both net phases are nonzero and less than 2pi, so neither is an integer full revolution.",
    "These conclusions apply to prescribed opposite traversals of two separate circular guides, with no arbitrary connecting path. The original zero condition forces the small chord and the resulting differential spin bounds, but does NOT require the wheel phases to close. Hence the nonzero phase is not a contradiction. Both wheel radii and lengths are determined by the same orbit variables; there is no new independent arithmetic discreteness. No candidate index was excluded, and no new upper or lower index bound is claimed.",
    "Actual orbit identities and synthetic short-chord rational inequalities are independently checked. Arb interval controls on 256 synthetic normalized configurations verify the analytic phase-difference bounds without mistaking synthetic geometry for actual zeros."
    ],elapsed_seconds=perf_counter()-start)
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k!='proof'},indent=2),flush=True)

