# Step 7: exact closing criteria and norm-radical simplification

Date 2026-12-13. The archived lower cutoff is
L=r+256M ~= 1.0641687782*10^11369, not the older 10^5474.
Let L0=2^37767 <= L and B0=2^37766. The concrete
certificate used native_decide for giant finite checks.
Independent Python/FLINT replay and linked Lean CI 49160966865
passed. The previous polynomial escape CI 49161225812 also passed.

## New verified final implications

ClosingCore.lean: generic close_abc and close_vojta require only
standard Lean axioms, with explicit lower-bound and upper-bound
hypotheses. The actual_abc_closure and actual_vojta_closure
instantiate the archived lower certificate; their printed axioms
also include its compiler-trusted native_decide checks.
All four reports PASS on Lean4.35.0. No sorryAx.

If every hypothetical even zero satisfies the Gaussian ABC
inequality A^5 <= K G^5 R^6, with A=N(W), G=N(Z), R the
Gaussian radical norm, and K <= 2^(3*B0), then no zeros exist.
The explicit sufficient condition is
  log_2(K) <= 3*2^37766.
The polynomial variant with K=4096 also needs the valid
exceptional equation and 2*d+e<=L0 (d degree, 2^e bounds
squared norms of the lower Gaussian integer coefficients).
The upper implications do not require new candidate scanning.

## Distinguish additive constant from multiplier

For the normalized Gaussian projective height h, the ordinary
inequality h <= (6/5)*r_G + C_G gives the multiplicative
inequality with multiplier exp(10*C_G), or any larger integer K,
assuming the height and radical identifications.
A sufficient additive bound in natural-log units is C_G<=L0/10:
10*C_G <= L0 < (3/2)*L0*ln(2) = ln(2^(3*B0)).
This is ordinary real arithmetic (ln 2 > 2/3), not a newly
formalized real-analysis adapter. The older suggestion C<10^5400
is sufficient if C denotes such an additive constant in the
correct normalization, but is far more restrictive than necessary.
Existence of a constant is not a bound for it.

## Simplified rational radical

At a hypothetical zero W+conj(W)+Z=0, Z=2k.
The product W*conj(W)*Z is the rational integer q=N(W)*(2k).
For Q(i) and integer q>0 the norm of the radical of the
principal ideal (q) is <=rad(q)^2: for each rational prime p
the product of the norms of the distinct primes above p is
<=p^2, including p=2. This elementary field comparison still
needs the actual Mathlib number-field bridge.

NormClosingCore.lean avoids a separate abstract GaussRadicalLaws
parameter, using the existing Nat RadicalLaws from HardABCBridge
(actualRadicalLaws was checked in EffectiveABCAdapter).
Lean proves rad(q)<=19773*(2k)*5^(2k) and derives
  NormABC(rad,K,k): N(W)^5<=K*N(Z)^5*rad(q)^12
  => k<B if k>=1024 and K<=2^(3B).
close_norm_abc and close_norm_vojta join this to the lower cutoff.
The latter requires K=1 outside the exceptional equation.
actual_norm_abc uses the exact archived lower-floor certificate.
All five printed reports PASS (3.17s), no sorryAx; generic
lemmas use standard axioms only, concrete inherits native_decide.

## Prescribed constant -1

The actual pinned EffectiveVojta Main.lean and
ProofSearchAlgorithms.lean accept any integer constant in
positive dimension, not just zero. For the proposed P^1 over Q(i)
with degree bound1, eps=1/6 and correctly identified heights,
prescribing -1 gives
  (5/6)h <= r_G + ln(2) - 1 < r_G.
Thus h <= (6/5)r_G and K=1 is sufficient outside a genuine cut.
This is a conditional improvement of the interface, not a proof
that the solver returns a small cut. Prescribing a smaller
constant can enlarge the exception.

VojtaInputCandidate.lean supplies a syntactic input payload,
VojtaProbe.lean attempts to expand the actual upstream finite
Config via explicit_value% and checks equality via explicit_rfl,
then evaluates at most 16 search steps. The pinned source
closure (1327 OAI modules) was extracted on PC under
D:\DOAM_VOJTA_BUILD with prepare_vojta.py.
Separate effective-vojta.yml builds against pinned Lean4.34.1
and Mathlib, checks the payload and attempts the bounded probe
with a time limit. This is exploratory; it is NOT a geometric
Problem.Encoded proof or a computed certified cut.
No actual numerical C_G, valid exceptional polynomial or
unconditional new upper bound has been obtained.

Sources: pinned OpenAI commit 0a7d702ba75db81ba09de7600adeefcd637588c1;
lean/OAI/NumberTheory/EffectiveVojta/{Main,Problem,ProofSearchAlgorithms}.lean;
lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean;
https://github.com/openai/math/blob/main/lean/docs/383.md.
The number-field sharp higher ABC theorem gives C existentially,
not numerically. Its proof uses generic extraction, not a small
explicit bound. Separate public announcements alone are not used
as proved inequalities.

The unconditional explicit EffectiveABC upper bound remains
2^(2^(3*2^27960000)). The numeric lower bound is unchanged.
