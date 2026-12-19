# Effective zero bounds for a sixth-order linear recurrence via Gaussian orbital geometry and Effective ABC

Author: Michal Machura. Research publication staging, 2026-12-13. **Partial result; global nonvanishing remains open.**

**Update 2026-12-18 (conditional):** `baker-conditional/` contains a Lean 4 proof, standard axioms only, that an abc bound with exponent 10/9 for c ≥ 4^(2^257), implied by Baker's explicit abc conjecture, gives u(n) ≠ 0 for every n; the range n < 2^257 is excluded by a kernel computation. Global nonvanishing remains open unconditionally. Published: aiXiv:2612.07002, https://aixiv.online/abs/2612.07002 (18 Dec 2026, CC BY 4.0, AI label ai-derived).

## Exact target

SKOLEM Tool, "New Hard order-6 (non-simple)", https://skolem.mpi-sws.org/ (retrieved 2026-12-12).
Initial values: 76, 499, 4134, 37393, 228720, 1799543.
Recurrence coefficients: 10, -19, 532, -5267, 8970, -4225.
For n >= 0:
u(n) = n + 68 Re((8+i)^n) + 2 Re((4+i)(-4+7i)^n).
The source tool labels the case New Hard; this is not an exhaustive literature priority check.
The separate earlier order-six publication and the DOAM engine are not part of this publication.

## Evidence and scope

- Formal global reduction: audits/20261213_lean4_hard6_global_reduction/GlobalReduction.lean and its archived verification. The file establishes the recurrence, modular gates, at most one zero, and an equivalence with a remaining exact exclusion proposition. It does not prove that proposition.
- Latest exact arithmetic lower-bound report: audits/20261213_hard6_mixed_newton_tail_word/report.json. The residue has 11,367 decimal digits (begins 4118097661394198), floor(log2(residue)) = 37759. The reported conclusion is that any zero must be at least that residue, hence at least 2^37759. The CRT/analytic uniqueness argument is not yet fully reflected in Lean. Do not equate this with 5478 decimal digits or with enumerating the prefix. An independent checker now verifies the finite premises directly, without replaying the full dependency chain; see independent-check/LOWER_BOUND_PROOF.md and verification.json.
- Lower-bound dependency audit: audits/20261213_hard6_lower_bound_dependence/report.json. All four recorded input hashes checked against the pinned source snapshot; all matched.
- EffectiveABC upper-bound integration: abc-integration/research/global_separation/EffectiveABCAdapter.lean. Verified GitHub Actions run 49129657622, DOAM commit 257710bdb97d38cec28f15d984b8825348930d1f. The theorem hard_explicit_upper excludes all n >= max(2048, heightThreshold(1/10)). The log reports standard Lean axioms only. This is a formal symbolic upper cutoff, not a numerically useful cutoff closing the interval. Upstream OpenAI commit 0a7d702ba75db81ba09de7600adeefcd637588c1; Lean 4.34.1; Mathlib d13f23b7. Independent upstream check: https://math.mit.edu/~drew/abc/.
- Orbit-specific eight-coordinate encoding: audits/20261213_lean4_abc_orbit_specialization/ABCSpecialization.lean. Archived Lean PASS proves grouped identity and modular replacement, not new EffectiveABC probe estimates. Its README documents the scale obstruction.
- Improved eta = 143/1250 integration failed in the later DOAM run 49140679006; not presented as verified.
- All other selected hard6 audit folders are working research evidence, not automatically accepted theorems. Some exploratory scripts reference older comparative studies that are intentionally outside this repository. No claim of general Skolem decidability, priority or global zero exclusion.

## Independent lower-bound verification

The original script replayed successfully; the independent checker directly validates the final five prime-power congruences, the modulo-48 state return, exact prefix n<4096, and the valuation lifting seeds. The accompanying elementary proof certifies every zero index n >= r; Lean reflection of this new independent proof remains open.

## Source provenance

Structure-engine branch research/abc-orbit-specialization, commit 04217978fd92f9ec435a244c1c1f1114c4ad8d9a. Selected target-related audit folders only.
DOAM exact passing integration commit 257710bdb97d38cec28f15d984b8825348930d1f. Selected proof dependencies, workflow (archived, not activated), and source manifest only.
Files extracted via git archive from the pinned commits; not copied from mutable working files.
SHA256SUMS.txt records the staged bytes. See AUDIT_STATUS.md for the release checklist.

This private staging snapshot is not the final public preprint.

## Combined vector / CRT update (2026-12-13)

All first 256 candidates of the certified latest CRT class have been excluded. New exact lower cutoff r+256M: 11370 digits, floor(log2)=37767, ratio 258.412710358 to the old cutoff. 170 negative Jacobi witnesses, 86 direct residues; a separate original-recurrence verifier independently checks all 256 exclusions. See vector-crt/README.md and report.json. The new finite certificate is not yet reflected in Lean. Global nonvanishing remains open.

## Research history and attribution (added 2026-12-19)

1. **Method check on a solved case (12–13 Dec 2026).** The orbital method was first tested on the *former* hard order-six instance (survey Eq. (13), 12, 49, 374, …), which had already been solved: elementary proof by Tornado guy (TORNADOG69), Zenodo 10.5281/zenodo.25076696, 11 Dec; the SKOLEM tool also lists it as solved by GPT-5.6 Sol. Lean 4 formalization: [skolem-order6-lean](https://github.com/Proszeopomoc/skolem-order6-lean), 13 Dec.
2. **Open case, New Hard (13 Dec).** In Lean: any zero satisfies n ≡ 2164 (mod 3120), and there is at most one zero. Reduction of a zero to an effective-abc inequality (doam-engine commits 00c8849–257710b, 13 Dec, about 15:56–16:45 CET).
3. **Conditional result.** "Baker's explicit abc conjecture ⇒ New Hard has no zero" was first stated by TORNADOG69 ([skolem-2520 PR #29](https://github.com/TORNADOG69/skolem-2520), 14 Dec, not formalized). The first Lean formalization of that conditional proof is ours: aiXiv:2612.07002, 18 Dec (folder [`baker-conditional/`](baker-conditional/)).

**How this work was done.** The research was carried out with AI models (ChatGPT, later Claude), which produced the derivations and the Lean code. The author, Michał Machura, chose the problems, the order of steps and the research directions, and required machine verification of every claim. Dates above are git commit times (set by the author) checked against GitHub push and Actions records where available.
