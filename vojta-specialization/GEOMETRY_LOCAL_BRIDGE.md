# Local geometric bridge for the hard order-six recurrence

Date: 2026-12-13. No change to either numeric bound.

## Exact local arithmetic (Lean checked)

GeometryLocalCore.lean: PC Lean 4.35.0, LEAN_EXIT=0,
3.97 seconds. Five printed theorem reports, only standard
axioms (propext, Classical.choice, Quot.sound); no sorryAx
and no native_decide dependence in these reports.

Let n=2k be a hypothetical zero, W=W_k, Z=2k, A=N(W),
q=A*2k, where N is the squared complex modulus.
The previously verified contact_product is
  W*Z*(W+Z) = -q.
unitMod m a is an explicit Gaussian modular inverse certificate.
contact_unit proves that if q*u=1+m*v, then W, Z and W+Z
all have such inverse certificates modulo m.
This is the exact arithmetic component of the local contact
argument, not yet a theorem about number-field valuations.
At an actual prime ideal above a rational prime p not dividing
q, the same elementary argument says all three integral factors
are local units. Therefore the homogeneous coordinates are
primitive and the divisor equation does not vanish on reduction.
Formalizing this interpretation is still required.

## Explicit geometry: the two standard charts

Set t=X/Y and s=Y/X. On the first affine chart choose the
logarithmic frame omega_t=dt/(t(t+1)); on the other choose
omega_s=ds/(s(s+1)). These are local frames of the logarithmic
canonical line for the reduced divisor at 0,-1,infinity.
On the overlap s=1/t, dt/ds=-1/s^2, so
  omega_t = -s*omega_s.
The two global sections t*omega_t and omega_t have coordinates
(t,1) and (-1,-s) on the respective charts. They generate
the line in both charts, and yield projective coordinates
[t:1]=[1:s]. This is the ordinary algebraic geometry explanation
of why the log-canonical line has the O(1) presentation with
exactly the same projective height as the big line O(1).
The kernel-checked chart_frame_identity, contact_chart_change,
section_coordinates and sections_nonzero are denominator-cleared
Gaussian algebra identities underlying this argument. They do
NOT yet construct the sheaf, global sections or their generating
property in the upstream scheme library.

The pinned source
OAI/NumberTheory/EffectiveVojta/ProjectiveSetup.lean
provides presentation_logCanonicalBundle (transport an actual
presentation along the log-canonical isomorphism, preserving
its generators) and Problem.onProjective (identity modification).
The latter requires a covering list of patches, whereas the
general Problem structure only requires a nonempty patch.
Thus the existing one-chart syntactic input was not invalid,
but it cannot by itself be used with the covering constructor.

VojtaTwoChartCandidate.lean adds a second affine packet
using coordinates (1,s), with the same homogeneous divisor
XY(X+Y), the same two height recipes and tolerance 1/6.
The upstream
Transcendence/Deep/ProjectiveLine/Line.lean
defines the actual ProjectiveLine, charts and mkPt.
The candidate uses its mkPt_eq_iff to express the identity
of the two representations of a nonzero orbit point.
The proposed field lemma frame_formula clears the differential
denominators. This candidate has not yet been compiled in
pinned Mathlib; do not report these two theorems as PASS.
No solver run with this second payload is claimed.

## Consequence for the normalized inequality

At a hypothetical zero, t=W/Z has real part -1/2 and
nonzero imaginary part. Its two complex embeddings have
squared modulus A/N(Z). In ordinary arithmetic, the normalized
projective height of [t:1] is therefore at least
(log A-log N(Z))/2: finite-place contributions for coordinates
(t,1) are nonnegative. For contact, every rational prime
contributing divides q. Summing normalized residue degrees
over primes above p gives a contribution at most log(p).
Consequently contact <= log(rad(q)). This is the intended
bridge in VojtaPlaceBridge.lean; the actual place, field and
scheme identifications have not been fully verified.
If the prescribed inequality with C=-1 holds at this point,
the known normalized discriminant log(2) is absorbed and
the previously checked NormClosingCore inequality follows.

## Status / next concrete obligation

The old Step 7 CI 49163421527 passed. At inspection,
49162358378 had passed the typecheck of the one-chart payload
but was still building the actual solver. The revised workflow
adds a typecheck of the two-chart candidate using the same
pinned source closure. It does not claim a computed cut.

Still required:
- construct the actual two Patch objects with EqPatch.Encodes;
- construct the reduced three-point divisor, its normal
  crossings proof, log-canonical and O(1) presentations,
  and their actual generator/recipe realization;
- instantiate the contact and height bounds and field data;
- obtain a genuine exceptional polynomial and bound it
  (if the output uses s, convert it to t by clearing powers
  of t, remove identically zero leading coefficients);
- compare with the existing lower certificate.

No new unconditional upper cutoff, numerical ABC constant
or valid exceptional polynomial was obtained.
