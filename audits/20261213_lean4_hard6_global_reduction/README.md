# Hard6 — formal global reduction

Status: partial formal proof, not a proof of global zero exclusion.

Original recurrence and six initial values are unchanged. GlobalReduction.lean extends the previously verified Orbital.lean using Lean core only. It proves:
- original closed form has the specified initial values and recurrence, and uniqueness of that recurrence;
- all zeros satisfy n = 2164 modulo 3120 (48, 5 and 13);
- adaptive 7-adic step separator for every positive step 48*k, hence at most one zero;
- necessary square condition and exact Gaussian split-prime divisibility;
- equivalence of the squared signed rectangle width and zero on the gate;
- equivalence of the original all-index zero-free claim with RemainingCRT.

RemainingCRT is a proposition, NOT an axiom and NOT a proved theorem. Its missing proof is the exact universal exclusion of the weighted Gaussian dot product -k for k=1082+1560*j, j natural. The final equivalence does not solve this exclusion or establish an effective upper bound.

PROOF_PROBE.txt contains a separate deliberately incomplete automated proof search (omega/grind) using the proved certificate, modular gates and split contact. The compiler leaves False as the open goal. This file is not a Lean proof and is not imported. The successful compiler audit is LEAN_VERIFICATION.txt. An earlier build failed because by_contra was unavailable in the Lean core installation; it was replaced with a verified by_cases proof.

Only these central lemmas have been formalized in this pass; the other Python audits (in particular large CRT lower cutoff, effective separation / claimed external effective subspace theorem, and high-precision area bounds) are not formalized here. No new candidate scan, lower-bound increase or unconditional upper bound. No assumed external conjecture, custom axiom, sorry or admitted proof in the successful source.
