# Joint norm elimination — Lean 4

Extends 9d4a1bf without changing the order-six recurrence or initial values.
Let R=65^n, x=Re(34 A^n), J=radPlus(n), K=radMinus(n), b5=norm(bracket5(n)), b13=norm(bracket13(n)). At any hypothetical zero:
- J=5^n b5, K=13^n b13.
- JK=R*(1139^2 R+1156 n^2+2278 n x).
- b5*b13=1139^2 R+1156 n^2+2278 n x.
- Any common integer divisor d of b5,b13 divides 19652*(n^2-76313 R)*(4 n^2-4489 R). The polynomial elimination identity is checked for arbitrary integers.
- Any common divisor of n and b5*b13 divides 1139^2 R. The original modular gates exclude 5 and 13 as divisors of n. The chord residue lemmas exclude 17 and 67. For 67, A^816 and B^816 are both 9 modulo67 in the Gaussian ring; 17 residual phases and invertibility of 9 suffice. Thus gcd(n,b5*b13)=1 at any zero.

These are necessary constraints and a nonlinear elimination, not a proof of nonvanishing. The product still depends on the original real coordinate x, and no independent bound on its admissible values has been obtained. No new lower bound or global upper cutoff. RemainingCRT remains open.

Initial norm-product build succeeded. Subsequent modular builds required corrections to scalar-power base case, closed Fin-table evaluation, casts, and isolation of a modular arithmetic sublemma to avoid a deterministic heartbeat timeout. Final clean integrated compilation and axiom dependency checks recorded in LEAN_VERIFICATION.txt (count the actual printed declarations); standard Lean axioms only, no sorryAx.
