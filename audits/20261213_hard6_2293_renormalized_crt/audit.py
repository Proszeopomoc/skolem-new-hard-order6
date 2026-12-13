"""Renormalized 2293 near-return, 13-adic scale, certified CRT phase block.
Original recurrence unchanged. All huge-index phase exclusions use Arb intervals.
"""
from pathlib import Path
from hashlib import sha256
from time import perf_counter
from flint import arb,ctx
import json,sys
sys.set_int_max_str_digits(100000)
P=Path(__file__).resolve().parents[1]
src=P/'20261213_hard6_geometry_padic_equivalence'/'report.json'
old=json.loads(src.read_text())
r=int(old['least_candidate']);M=int(old['combined_period']);N=2**34062
assert N<=r<M and r%48==4 and M%48==0 and M%13**4096==0
t0=perf_counter()
def centered(x):
    k=(x+arb(1)/2).floor().unique_fmpz()
    assert k is not None
    y=x-k
    assert -arb(1)/2<y<arb(1)/2
    return y
ctx.prec=640
pi=arb.pi()
alpha=2*pi-48*(arb(1)/8).atan()
beta=8*pi-48*(arb(4)/7).atan()
T=pi/alpha
h=2293;m=22931
assert abs(h*T-m)<arb(1)/3000
assert m%13==12
e1=centered((m*alpha-h*pi)/(2*pi))
e2=centered((m*beta-h*pi)/(2*pi))
assert 0<e1<arb(1)/70000
assert -arb(1)/2<e2<-arb(12)/25
assert (m*alpha-h*pi)>0
threshold=arb(1)/14
scales=[];first=None
for k in range(64):
    ok1=abs(e1)<threshold;ok2=abs(e2)<threshold
    assert ok1 or abs(e1)>threshold
    assert ok2 or abs(e2)>threshold
    if first is None and not ok1:first=k
    scales.append(dict(k=k,primary_error_turns=float(e1.mid()),secondary_error_turns=float(e2.mid()),primary_coherent=ok1,secondary_coherent=ok2,joint_coherent=ok1 and ok2))
    e1=centered(13*e1);e2=centered(13*e2)
assert first==4
# Whenever both successive centered errors are smaller than 1/14,
# the integer reduction is zero: |13*e-e_next|<14*(1/14)=1.
# Thus the drift multiplies exactly by 13 until the coherence window is left.
# No indefinitely coherent hierarchy unless initial error is exactly zero.
# Also, n mod13 changes by 48*m !=0 on a shift of m gate steps,
# and the kth scale is divisible by 13^k but not 13^(k+1).
assert (48*m)%13!=0
# Certified phase exclusion over the next 65536 indices on the full CRT.
# n has ~34065 bits. Use enough precision to reduce enormous phases
# without losing the fractional part, then compute in a 256-bit ball.
B=65536
ctx.prec=max(r.bit_length(),M.bit_length())+512
pi=arb.pi();tau=2*pi
a=(arb(1)/8).atan()/tau
b=(pi-(arb(7)/4).atan())/tau
a0=centered(a*r);b0=centered(b*r)
da=centered(a*M);db=centered(b*M)
phase0=[float(a0.mid()),float(b0.mid())]
phase_step=[float(da.mid()),float(db.mid())]
ctx.prec=256
tau=2*arb.pi()
tol=arb(2)**(-160)
# For all n>=N, n/R<2^(-2n)<tol since R=65^(n/2)>2^(3n).
assert N>80
least=None;least_j=None;positive=negative=0;signed_pass=0
for j in range(B):
    aa=a0*tau;bb=b0*tau
    X=68*aa.cos();Y=8*bb.cos()-2*bb.sin()
    S=X+Y
    # The tiny positive n/R shift cannot cancel S if |S|>tol.
    assert S>tol or S<-tol, (j,str(S))
    if S>tol:positive+=1
    else:negative+=1
    if abs(X)<arb(68).sqrt()+tol and ((X>0 and Y<0) or (X<0 and Y>0)):
        signed_pass+=1
    v=abs(S)
    if least is None or v<least:least=v;least_j=j
    else:assert v>least
    a0=centered(a0+da);b0=centered(b0+db)
assert least>tol and positive+negative==B
new=r+B*M
assert new>r and new%48==4
# Independently evaluate minimum and last candidate with full original high-precision angle.
ctx.prec=new.bit_length()+512
pi=arb.pi();tau=2*pi
a=(arb(1)/8).atan()/tau
b=(pi-(arb(7)/4).atan())/tau
direct=[]
for j in sorted(set([0,least_j,B-1])):
    n=r+j*M
    aa=centered(a*n)*tau;bb=centered(b*n)*tau
    S=68*aa.cos()+8*bb.cos()-2*bb.sin()
    assert abs(S)>arb(2)**(-160)
    if j==least_j:assert (abs(S)-least).contains(0)
    direct.append(dict(j=j,normalized_residual=float(S.mid())))
out=dict(original="u_n=68Re(A^n)+8Re(B^n)-2Im(B^n)+n",
    prior_report_sha256=sha256(src.read_bytes()).hexdigest(),
    crossing_lag=h,integer_gate_lag=m,center_error_gate_steps=float((h*T-m).mid()),
    first_primary_coherence_failure_scale=first,scales=scales,
    phase_return_rule="centered error at next scale = centered(13*error); consecutive errors <1/14 force exact multiplication by 13",
    phase_shift_index_valuation="v13(48*22931*13^k)=k",
    full_CRT_initial_phase_turns=phase0,full_CRT_step_turns=phase_step,
    candidates_excluded=B,phase_positive=positive,phase_negative=negative,signed_filter_pass_count=signed_pass,
    certified_minimum_abs_normalized_residual=str(least),minimum_candidate_offset=least_j,
    independent_direct_checks=direct,previous_lower_exponent=34062,new_lower_exponent=new.bit_length()-1,
    new_exact_lower_bound=str(new),new_lower_bound_decimal_digits=len(str(new)),
    elapsed_seconds=perf_counter()-t0,upper_bound_found=False,lean_verified=False,
    proof=[
    "For gate n=4+48t the phase decrements are alpha and beta. The unperturbed primary crossing spacing T=pi/alpha has near-return h=2293, m=22931. Relative to the simultaneous ideal sign reversal by h*pi, the two phase errors in turns are e_j=(m*omega_j-h*pi)/(2*pi) modulo one. Since 13 is odd, at scale 13^k both errors evolve by multiplication by 13 modulo one. The primary error is tiny but the secondary error is near half a turn, not near zero. As m is not divisible by 13, the physical index shift 48*m*13^k has exact 13-adic valuation k. If two successive centered errors are both strictly below 1/14 in absolute value, then the integer removed in reduction has absolute value <1, so it is zero. Consequently the errors grow by exactly 13 as long as that condition holds, and no nonzero initial error can remain coherent indefinitely. This applies to the specified scaling family, not to all return times.",
    "The earlier exact CRT certificate states that any zero is n=r+j*M with j>=0. For n>=N the normalized linear term n/65^(n/2)<2^(-2n)<2^(-160). To exclude a finite block of j, compute the fractional turns n*arg(A)/(2*pi), n*arg(B)/(2*pi) using Arb at precision exceeding the bit lengths of r,M by 512, then iterate the centered phase advances at 256-bit precision. Each ball contains the exact algebraic-orbit phase by directed interval arithmetic. The normalized dominant part S=68*cos(theta)+8*cos(psi)-2*sin(psi) is evaluated with balls. If S>2^(-160) or S<-2^(-160), no cancellation by the linear term is possible. All B indices are excluded with this certificate. Hence no zero exists below r+B*M, regardless of the previous finite scan range. Three independent direct evaluations at full precision verify the initial, minimal residual, and final samples.",
    "The finite phase exclusion is deterministic; it does not rely on equidistribution or a statistical model. It increases the certified lower bound but cannot supply an upper bound because arbitrarily large j are still untested. The scale 2293 does not synchronize both orbits and is not an exact self-similarity of the recurrence."
    ],limitations="The primary drift test covers only the selected 13-power family. The 65536-point CRT scan proves a finite extension of the lower bound, not a global upper bound. No proof of a uniform separation from the exponentially shrinking moving target, no Lean verification, no novelty claim.")
Path(__file__).with_name('report.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('proof','scales','new_exact_lower_bound')},ensure_ascii=False),flush=True)
print("SCALES",scales[:6],flush=True)

