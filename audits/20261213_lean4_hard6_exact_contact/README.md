# Exact contact — Lean verified on retry

The initial arithmetic audit and two draft sources are retained for provenance (commit 1568f2f). The previously interrupted builds did not establish a formal proof.

On retry, a standalone core build completed with CORE_EXIT=0 (49.55 seconds), with only an unused-variable warning. The integrated ExactContact.lean was then compiled after renaming that unused parameter. RETRY_VERIFICATION.txt records the successful Lean 4.35.0 build and all printed axiom dependencies (only propext, Classical.choice, Quot.sound; no sorryAx).

Verified for the original recurrence:
- bracket5_norm_residue and bracket13_norm_residue: exact residue identities modulo 25 and 13.
- contact5_identity and contact13_identity: explicit Gaussian factorizations at a hypothetical zero.
- exact_norm_contacts: at any hypothetical zero n, the Gaussian norms of splitTerm5 and splitTerm are 5^(n+1)*q with q mod5=3, and 13^n*r with r mod13=3.
- exact_norm_not_next: neither norm is divisible by the next power.
- all earlier gate, uniqueness, height and reflection lemmas in the integrated file remain checked.

These are exact valuations of integer Gaussian norms; they do not by themselves establish the infinite p-adic root identities or exclude positive zeros. Negative-index exclusion is still an arithmetic argument in audit.py, not a new Lean theorem in this commit. No additional candidate search, lower-bound increase, unconditional upper bound or global proof.
