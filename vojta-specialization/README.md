# EffectiveVojta specialization for the hard order-six recurrence

Status: candidate encoding, NOT a compiled upstream instance or solver result.
Pinned upstream: OpenAI math commit
0a7d702ba75db81ba09de7600adeefcd637588c1.
Source definitions inspected: EffectiveVojta/Problem.lean,
PolynomialCodes.lean, HeightRecipes.lean, ReductionModel.lean,
TruncatedCount.lean, Main.lean and ProofSearchAlgorithms.lean.

## Mathematical specification

K = Q(i), primitive element i with minimal polynomial X^2+1.
X = P^1_K, Y=X, f=id. Use the affine patch Y_coord != 0,
t=X_coord/Y_coord. Divisor D consists of 0,-1,infinity,
with homogeneous equation X_coord*Y_coord*(X_coord+Y_coord)=0.
K_X+D has degree 1, and the big error bundle is O(1).
Use the generating tuples (t,1) and (1) for the positive and
trivial negative parts of both height presentations. Degree
bound b=1, epsilon=1/6, prescribed integer C=0.
Use homogeneous contact, no omitted finite places.
VojtaInput.lean.draft.txt contains the actual proposed data
using upstream Coeff, Poly, Recipe, HeightCode, ContactCode,
Packet and Input types, and the call prescribe (input,0).

## Target implication, pending geometric proof

The intended point at an even zero n=2k is W/(2k), where
W=den((2-i)^(2k))*(3+2i)^(2k). The marked points are avoided,
as proved in DOAM ExceptionalCore.lean.

If both height presentations equal the normalized projective
height h and the contact count equals the normalized radical r,
then Vojta with C=0 yields
  (5/6) h <= r + log(2),
because the absolute field discriminant of Q(i) is 4 and its
degree is 2. Thus h <= (6/5)*r+(6/5)*log(2).
In the convention of DOAMGaussianUpper this would give K=2^12
outside the exceptional set. This number is a conditional
algebraic consequence, NOT a verified Vojta multiplier yet.
Height/contact identifications and exact discriminant bridge
must be formalized. The output cut is not known.

With K=4096 one may take B=4 in the verified close_with_radius
theorem; only the exceptional radius exponent E would then
control the large-index cutoff max(2048,8,E). For an explicit
nonzero polynomial on the affine chart with Gaussian integer
coefficients (clear denominators), Cauchy's bound gives squared
root radius <=4*max(1,max coefficient norms). It suffices to
bound E by the already certified lower cutoff; for example
E<=2^37767 would suffice, with strict comparison to exact cutoff
and the appropriate exclusion of endpoints. No exceptional
polynomial or height bound of this size has been obtained.

## Missing formal work

1. Construct the actual scheme-level Problem (P^1, identity
modification, normal crossings, line bundles and presentations,
homogeneous contact) and prove P.Encoded i input.
2. Check the draft against the full upstream Lean build.
3. Obtain a concrete Cut from the prescribed search or another
explicit theorem. Upstream is a verified partial recursive
proof search, not a practical numerical black box. Its existential
termination statement alone does not provide a usable coefficient
bound. No solver run was performed.
4. Instantiate Gaussian radical laws, height comparison and
exception radius in Lean, then compare with the exact archived
lower bound.

The known explicit EffectiveABC upper bound remains
2^(2^(3*2^27960000)), as independently checked in DOAM CI
49153795939. This draft does not improve it unconditionally.

## Subsequent polynomial bound
The new PolynomialEscapeCore.lean proves close_with_polynomial with standard Lean axioms only. See POLYNOMIAL_ESCAPE.md. This still needs an actual Vojta cut. DOAM commit ec5335509b4eca11e6a4e4e48f2572d1dd4ad666.

## Step 7 verified conditional closure
See STEP7_CLOSURE.md, ClosingCore.lean and NormClosingCore.lean. The new bounded upstream probe is experimental; its input is not yet a geometric certificate. No new unconditional upper cutoff. The DOAM source commit is c4e10870a92c31faeeefe25e9b18f451ee883b3b .

## Quadratic orbit and place bridge
See VOJTA_ORBIT_BRIDGE.md. VojtaOrbitCore.lean is kernel-checked; VojtaPlaceBridge.lean is a candidate pending the pinned Mathlib check. Finite input typecheck passed; actual geometric encoding and valid cut remain missing. DOAM commit e59a015b0e6e83575d43dfa2dd10c8e120fd90cc.

## Local geometry and two-chart input
See GEOMETRY_LOCAL_BRIDGE.md. GeometryLocalCore.lean passed Lean; VojtaTwoChartCandidate.lean awaits pinned Mathlib verification. The local identities are not a full scheme-level proof. DOAM commit b0fe42d6d0786a21cfb8337d4d2298628db81cc9.
