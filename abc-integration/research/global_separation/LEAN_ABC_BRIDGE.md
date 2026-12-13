# Hard Skolem sequence — formal ABC reduction (2026-12-13)

Scope: formalization of the upper-bound argument, NOT a proof of nonvanishing.
No additional numerical search or increase in the CRT lower bound.

## Local verification

HardABCBridge.lean (Lean 4.35.0) imports the existing checked modules
GlobalSeparation, UpperRoutesCore, ConditionalUpperCore, EffectiveABCOrbitCore.
The file defines the exact sequence in Gaussian integers:
u(n)=n+68 Re((8+i)^n)+2 Re((4+i)(-4+7i)^n).
The initial values and the order-six recurrence are proved, not assumed.

The local theorem chain now covers:
- hard_initial, hard_recurrence: identity of the target recurrence.
- zero_even, hard_even: every zero index is even and the exact orbital factorization.
- norm_bounds_at_zero: for every zero n=2k>=2048, existence of natural
  w>0,N,C, k*k+w*w=C=13^(2*k)*N, both norm bounds and w<=39*65^k.
- primitive_triple: divide by gcd, producing positive a,b,c and gcd(a,b)=1.
- height_at_zero: 4^(2*k)<=c.
- radical_gap_bridge: integer arithmetic establishes R^10<c^9 from the bounds.
- hard_zero_primitive_radical: all of the above combined, given the five
  elementary RadicalLaws hypotheses about the natural-number radical.
- hard_upper_from_abc: every index n>=max(2048,H) is nonzero, given
  RadicalLaws and the integer threshold inequality for coprime triples:
  for 4^H<=c, c^9<rad(a*b*c)^10.

All ten printed theorem checks passed, exit 0. No sorryAx or nonstandard
axioms. The upper-bound theorem has EXPLICIT hypotheses, not a local
proof of the external ABC theorem. In particular RadicalLaws is a Prop
structure passed as an argument, not an axiom declaration.

## Exact external interface, remaining work

Andrew Sutherland's independent verification:
https://math.mit.edu/~drew/abc/
Pinned external OpenAI source commit 0a7d702ba75d, Lean 4.34.1,
Mathlib d13f23b7; EffectiveABC solution module
OAI.NumberTheory.ABC.Effective.Main. The external challenge statements
and solution passed the checks reported on that page. Its dependency
closure is 569 modules, 117320 lines in addition to Mathlib.

To finish the end-to-end integration, instantiate RadicalLaws for
OAI.NumberTheory.ABC.radical (product of distinct Nat.primeFactors).
In the matching Mathlib environment, derive the integer threshold
inequality at eta=1/10 from the actual theorem
OAI.NumberTheory.ABC.Effective.log_radical_bound, using 4^H<=c and
log(4)>1 to establish its height hypothesis, then exponentiating
10*log(rad)>9*log(c). Take H=heightThreshold(1/10).
The local toolchain is 4.35.0; the external proof was checked with 4.34.1.
No external dependency build/import has been performed locally.
The separate Mathlib adapter, radical facts, logarithmic bridge and
rechecking under the pinned external version remain outstanding.
The CRT lower-bound certificate also remains separately checked in
Python, not fully reflected into Lean. No claim that the interval closes.

## Reproduce

From research/global_separation with Lean 4.35.0, set LEAN_PATH to the
current directory. In order compile:
lean -o GlobalSeparation.olean GlobalSeparation.lean
lean -o UpperRoutesCore.olean UpperRoutesCore.lean
lean -o ConditionalUpperCore.olean ConditionalUpperCore.lean
lean -o EffectiveABCOrbitCore.olean EffectiveABCOrbitCore.lean
lean HardABCBridge.lean

No changes to stable v1.1.0 or the public preprint.
