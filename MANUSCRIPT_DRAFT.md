# Effective Zero Bounds for a Sixth-Order Linear Recurrence via Gaussian Orbital Geometry and Effective ABC

Michal Machura — working manuscript, 2026-12-13

## Abstract (draft)

We investigate the non-simple order-six linear recurrence designated New Hard by the SKOLEM Tool. The sequence admits a representation in terms of two conjugate pairs of Gaussian integer roots of equal modulus and a linear index term. We develop exact orbital identities, modular constraints and a reduction to primitive ABC triples. We report a finite CRT lower-bound certificate with an 11,367-digit least admissible representative; an independent exact checker and elementary valuation proof establish the necessary lower bound without the intermediate Newton lifts. Full Lean reflection of the CRT certificate remains pending. A separate Lean 4 integration of EffectiveABC establishes a symbolic upper cutoff, but the available threshold is too large to close the remaining interval. An eight-coordinate grouped orbit identity and modular lifting construction are formalized; they do not supply the specialized probe estimates required to improve the cutoff. The existence of a zero remains unresolved.

## Manuscript outline

1. Instance and prior work: SKOLEM Tool, exact recurrence and characteristic polynomial.
2. Gaussian orbital identities and the obstruction to uniform positive separation.
3. Modular and p-adic gates, uniqueness, nested CRT lower bound and exact certificate validation.
4. Primitive norm triple and formal EffectiveABC upper cutoff.
5. Grouped eight-coordinate encoding and scale obstruction.
6. Reproducibility, proof dependency audit and open interval.
7. Limitations: no global solution or general decision procedure claimed.

References: https://skolem.mpi-sws.org/ ; https://math.mit.edu/~drew/abc/ ; upstream OpenAI EffectiveABC pinned commit 0a7d702ba75d. Full bibliographic review is pending.

## Combined vector / CRT update (2026-12-13)

All first 256 candidates of the certified latest CRT class have been excluded. New exact lower cutoff r+256M: 11370 digits, floor(log2)=37767, ratio 258.412710358 to the old cutoff. 170 negative Jacobi witnesses, 86 direct residues; a separate original-recurrence verifier independently checks all 256 exclusions. See vector-crt/README.md and report.json. The new finite certificate is not yet reflected in Lean. Global nonvanishing remains open.
