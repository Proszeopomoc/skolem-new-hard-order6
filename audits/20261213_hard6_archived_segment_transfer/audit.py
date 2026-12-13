"""Revisit archived angular-speed and segment-length certificates on hard6.
Exact integer 2-wave geometry, with unchanged input.
"""
from pathlib import Path
from hashlib import sha256
from time import perf_counter
import json
P=Path(__file__).resolve().parents[1]
src=['20261212_phase_global_certificate','20261212_wave_distance_extrema','20261212_wave_minima_gaps','20261212_hard6_hybrid_navigation','20261212_hard6_joint_orbit_inverse','20261213_hard6_corotating','20261213_hard6_jacobian_descent']
source_hashes={s:sha256((P/s/'audit.py').read_bytes()).hexdigest() for s in src}
def mul(a,b):
    x,y=a;z,w=b;return x*z-y*w,x*w+y*z
def pw(a,n):
    r=(1,0)
    while n:
        if n&1:r=mul(a,r)
        a=mul(a,a);n//=2
    return r
# Normalized residual D(n)= (F(n)-n)/R.
# At all hypothetical zeros n>=4, |D(n)|=n/R<=4/65^2<1/1000.
assert 4000<65**2 and 6<4*65
# Write u=(Re A^n,Im A^n)/R, v=(8 Re B^n-2 Im B^n,
# 2 Re B^n+8 Im B^n)/R. Norms: ||u||=1, ||v||=sqrt(68).
# For h=48j, let a+ib=A^h, c+id=B^h, q=65^(h/2).
# The two residual inequalities imply
# u=-(1/68)*L*v+e, L=[[1,0],[(a-c)/b,d/b]],
# ||e|| <= 3*q/(68000*|b|) by triangle inequality.
# Thus if ||L||^2 < 68*(1-delta)^2, delta<1, both residuals
# cannot be <=1/1000. Test positive definiteness exactly after clearing
# denominators, with integer Sylvester criterion.
# Independent first-wave test: |cos theta|<= (sqrt68+1/1000)/68 <1/8.
# If both phases satisfy that, |sin htheta| < 1/4 (sine difference).
# So |b| >= q/4 is forbidden.
assert 68*1000**2 < (8500-1)**2
stepA,stepB=pw((8,1),48),pw((-4,7),48)
stepR=65**24
A=B=(1,0);q=1
rows=[];t0=perf_counter()
for j in range(1,257):
    A=mul(A,stepA);B=mul(B,stepB);q*=stepR
    a,b=A;c,d=B
    assert a*a+b*b==c*c+d*d==q*q
    one=4*abs(b)>=q
    K=68000*abs(b)-3*q
    strong=False
    if K>0:
        t=68*K*K;fac=68000**2
        P0=t-fac*(b*b+(a-c)**2)
        R0=t-fac*d*d
        S0=fac*(a-c)*d
        strong=P0>0 and P0*R0>S0*S0
    rows.append(dict(lag_gate=j,lag_index=48*j,one_wave=one,two_wave=strong,excluded=one or strong))
# Derive an unconditional geometric near-return exclusion result.
# No two near-null events on the gate can have any excluded lag;
# this applies to near events, not just actual zeros (already at most one).
excluded=[r['lag_gate'] for r in rows if r['excluded']]
assert all(j in excluded for j in range(1,10))
# Compare with simple chord criterion.
# Exact finite angular-speed/chord tests, not finite search of the sequence.
out=dict(original="F(n)=68 Re((8+i)^n)+8 Re((-4+7i)^n)-2 Im((-4+7i)^n)+n",
    source_sha256=source_hashes,lag_count=len(rows),
    excluded_lags=len(excluded),one_wave_exclusions=sum(r['one_wave'] for r in rows),
    extra_two_wave_exclusions=sum(r['two_wave'] and not r['one_wave'] for r in rows),
    first_unexcluded_lag=next((r['lag_gate'] for r in rows if not r['excluded']),None),
    excluded_gate_lags=excluded,rows=rows,elapsed_seconds=perf_counter()-t0,
    proof="For even n use normalized integer orbit coordinates. At two near-null events separated by h, the two real projections have residual <=1/1000. Solve the 2x2 linear system for u, obtaining L and the stated error bound: the first error component <=eps/68, second <=2eps*q/(68|b|). Their Euclidean norm <=3eps*q/(68|b|). The exact Sylvester criterion proves the largest singular value of L is strictly below sqrt(68)*(1-delta). This contradicts ||u||=1. The simpler sine-difference condition uses |cos theta|<1/8 at both near events. Hence every listed lag is impossible for any pair of near-null events, without enumerating indices. The dominant phase bound n/R is below eps for all even n>=4 by monotonicity.",
    archived_method_comparison="Berstel phase_global_certificate used Baker-Wustholz for a FIXED algebraic target, then inhomogeneous continued fractions for the finite cutoff. hard6 has two independent dominant angular coordinates and a moving Mobius target; the fixed-target lower bound does not transfer. wave_minima_gaps used segment length / two-wave singular values, transferred above with exact integer certificates. hard6_hybrid_navigation established density and a fixed-width window barrier. hard6_moving_center supplied the exact 7-adic lower bound, not an angular-speed upper bound.",
    upper_bound_found=False,lean_verified=False,
    limitations="Pair-spacing exclusion does not eliminate an isolated zero. No global upper bound; original recurrence unchanged. Existing at-most-one theorem is stronger for exact zeros, but not near-null events. No novelty claim.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('rows','source_sha256','excluded_gate_lags','proof')},ensure_ascii=False),flush=True)

