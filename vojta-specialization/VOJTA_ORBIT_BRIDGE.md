# Quadratic point and normalized place bridge

2026-12-13. No change to either numeric bound.

## New kernel-verified arithmetic

VojtaOrbitCore.lean: PC Lean 4.35.0, exit 0, 3.17 s.
All five printed reports only propext, Classical.choice, Quot.sound.
No sorryAx and no native_decide dependence in these new reports
(despite importing the preceding closure module).

At a hypothetical zero n=2k, put W as before and Z=2k.
N is the squared complex modulus, A=N(W), G=N(Z), q=A*2k.
Lean proves:
- W*conj(W)*Z = q as a Gaussian scalar;
- W*Z*(W+Z) = -q at a zero (the actual contact equation);
- W^2+W*Z+A=0 at a zero;
- Im(W) is nonzero for k>0 at a zero;
- G^2-4*G*A<0 for k>0.

Consequently t=W/Z satisfies G*t^2+G*t+A=0, is nonreal,
and generates Q(i) over Q. At all complex embeddings,
|t|^2=A/G. Thus we need only the lower height bound
2*h(t)>=log(A)-log(G), rather than the exact height or
a Gaussian gcd normalization. The quadratic statement
and contact evaluation above are exact arithmetic; the
field embeddings and height identification still need Lean.

## Actual upstream compilation status

CI 49162358308 (Step 7): SUCCESS.
CI 49162358378: Build and type-check actual finite payload SUCCESS,
using the pinned EffectiveVojta.Problem, Lean4.34.1 and Mathlib.
Full solver build was still in progress at last inspection.
Syntactic typing does not establish Problem.Encoded or a cut.

## Candidate actual-place bridge

VojtaPlaceBridge.lean is new SOURCE UNDER REVIEW, not yet
a verified Lean result. It uses actual upstream
Contact.count, HomogContact.reduction_of_hit, FinPlace.natCast_mem,
Place.weighted_base, Place.logHeight_eq and Place.sum_weight_inf.
The planned lemmas are:
1. Contact count is bounded by the sum of log rational primes
   in a finite set containing all hit places' residue primes.
   Each rational prime has total normalized place weight 1;
   step = log(p)/e <= log(p).
2. A projective tuple containing coordinate 1 has nonnegative
   contributions at every place. The infinite weights sum to
   one, giving the lower bound log R when all archimedean
   absolute values of one coordinate are >=R.
3. If an actual primitive representative and normalized
   equation evaluate to -q, a contact requires residue prime
   dividing q (with explicit primitivity assumptions).
4. The real-log inequality with prescribed constant -1,
   height lower bound, contact <=log(rad(q)), and discriminant
   <=log(2), implies the exact Nat inequality
   A^5<=G^5*rad(q)^12 used by NormClosingCore.

These are proposed proofs awaiting the pinned Mathlib build.
Still missing: actual P^1 Problem.Encoded construction,
proof of representative/coefficient primitivity for its contact,
field degree/discriminant and archimedean identifications,
prime factor list to integer radical comparison, and concrete
valid exceptional cut. No numeric C_G or effective new upper
bound was obtained. Do not treat the candidate source or
syntactic input as a solution.

The workflow is extended to compile the candidate place bridge
against the full pinned dependency closure once available.
