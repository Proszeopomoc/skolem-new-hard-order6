# Direct Gaussian ABC route — audit 2026-12-13

User suggestion: avoid constructing Problem.onProjective for the
three-point projective line if a direct Gaussian ABC theorem suffices.
This is mathematically appropriate for the existential ABC route.
The separate prescribed-constant Vojta route still serves a different
purpose: attempting to obtain a concrete exceptional cut.

## Exact reduction (already verified)

At a hypothetical even zero n=2k, set A=W_k, B=conj(W_k), C=2k.
Then A+B+C=0, all three nonzero for k>0. The Gaussian norm N(W)
is at least 841*65^n and equals 13^n*N(D), with N(D)<=1521*5^n.
The product A*B*C is the integer q=N(W)*n. These are the previous
Lean results in GaussianUpperCore, VojtaOrbitCore and NormClosingCore.
No new assumption that the triple is primitive is necessary for the
projective number-field ABC statement.

## Actual pinned upstream theorem

OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean:
sharp_higher_abc for n=2 has three coordinates and explicitly P=1.
Hence the exceptional polynomial test is automatic. With base and
extension fields both Q(i), ratioField has degree one and the relative
ramification charge is zero. Taking epsilon=1/5 gives the desired
coefficient 6/5. With rate u=1, FieldTerms.lean defines the base cost
as 2*(1+log(2)), using the normalized discriminant of Q(i).
Thus the upstream conclusion specializes mathematically to
h <= (6/5)*radical + C_up*2*(1+log(2)).
These field/discriminant identifications have not been newly checked
in Lean, and this note does not assert an imported adapter PASS.

Using the previously established sufficient condition C_G<=L0/10,
L0=2^37767, a sufficient upstream bound is
C_up <= L0/(20*(1+log(2))).
The explicit arithmetic closure already exists in ClosingCore and
NormClosingCore, with the archived lower certificate (native_decide).
The number-field height/radical comparison remains to be verified.

## Critical limitation confirmed in actual source

HigherAbc/JacobianBound.lean implements the result as
reduction (extract (generic jt)).
HigherAbc/ExceptionalEquation.lean, theorem extract, uses
by_contra, choice of violating tuples, and Ultrafilter.of atTop
over finite sets of equations and rate-dependent cost functions.
It returns existential constants; there is no numerical estimate
for C_up in this proof as written. P=1 removes the exceptional
polynomial but does not bound C_up. Do not equate P=1 with C_up=0.
No new upper bound results from just instantiating the theorem.

The direct ABC route should be preferred for concise mathematical
presentation, and pursued computationally only if a quantitative
bound on the constant can be derived. The already-running bounded
EffectiveVojta probe is retained as a distinct experiment. Do not
start additional scheme constructions merely to restate ABC.
CI 49164462159 for the existing algebraic geometry identities passed;
solver build 49162358378 remained in progress at inspection.
No new Lean verification, numeric upper bound, or complete Skolem
solution is claimed in this audit.
