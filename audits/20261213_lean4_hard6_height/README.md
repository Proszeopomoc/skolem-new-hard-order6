# Hard6 — formal height and split-contact reduction

This is a continuation of the all-index reduction in commit 7afd081, with the original sixth-order recurrence and all six initial values unchanged. The source is self-contained Lean Core (import Lean); no additional axiom, sorry, admitted proof, or external effectiveness theorem.

New proved statements:
- cancel_int_power: cancellation of an integer factor invertible modulo p, for all powers of p.
- gaussian_cancel_power: Gaussian divisibility cancellation with a supplied explicit Bezout witness.
- U_relation_height: nonzero d in d*conj(U)^n=U^n*e has norm >=5^n.
- split_relation_norm_bound: for even n with n mod13=6, any nonzero Gaussian-integer homogeneous relation on (n,conj(A)^n,B^n) has at least one coefficient norm >=5^n. This is equivalent to max complex coefficient modulus >=5^(n/2).
- both_split_contacts: at a zero, the respective partial sums are divisible by U^n and V^n. This establishes Gaussian divisibility, not exact p-adic valuations or the infinite p-adic root irrationality.
- n_sq_lt_five and rectangle_no_small_relation: on the zero rectangle condition, there is no nonzero Gaussian relation with each coefficient modulus <=n.
- global_of_rectangle_relation: a sufficient conditional bridge to global zero exclusion. Its explicit premise (construction of a small relation from the rectangle condition on the CRT gate) is NOT proved. It is not an assumption of any earlier theorem. This bridge is a reformulation of the missing obstacle, not a proof of the original claim.

The first compilation failed on unavailable or insufficient tactics, square nonnegativity, rewrite direction, and a dependent induction. These were fixed using explicit core lemmas, separate induction, and direct Bezout witnesses. The final compilation and axiom checks are recorded in LEAN_VERIFICATION.txt. No new index scan or lower bound increase; no unconditional effective upper bound and no global zero-free proof. RemainingCRT remains open. The Python geometric area and denominator estimates and exact p-adic contact exponents are not formalized in this pass.
