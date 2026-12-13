# Cross-level split contact gap — Lean 4

Extends 38e7e92. The original order-six recurrence and initial values are unchanged. No new axiom, external effective theorem, candidate search or lower-bound increase.

SplitPair(k,a,z) means conjugate(V^k) divides z and V^k divides a+z, V=3+2i. Write z_n=pairSecond(n). Earlier results establish SplitPair(n,n,z_n) at an actual zero, N(z_n)<=1521*65^n, exact norm contact and at most one actual zero.

New unconditional formal results:
1. Contact divisibility descends from level m to k<=m.
2. For k>=320 and m<=k+floor(k/5), 6084*m^2*65^m<169^k, by induction on blocks of five. For k<=m in that range, two pairs satisfying a^2<=k^2, b^2<=m^2, N(z)<=1521*65^k, N(w)<=1521*65^m, and both contacts at level k have determinant zero. This also applies if the second pair has contacts at level m. Nonzero eligible vectors are proportional; existence and uniform stability across arbitrary gaps are not established.
3. At an actual zero n, N(z_n)=13^n*r with r=3 mod13. If a pair (b,w) with contacts at m>n is proportional to (n,z_n), then 13 divides b. Consequently the interval n<m<=n+floor(n/5) has no eligible pairs with scalar coordinate a unit mod13 and the above norm/coordinate bounds. Conditional on a zero, not a proof of its impossibility.
4. For even m and k<=m, SplitPair(k,m,z_m) iff 13^k divides u_m, using conjugation and V^k|a iff 13^k|a for rational integers a.
5. For a hypothetical actual zero n and even n<m<=n+floor(n/5), 13^n does not divide u_m. Common-depth determinant zero forces n*u_m=m*u_n, then uniqueness of a zero gives a contradiction. An unmodified nearby orbital observation cannot serve as comparator at the original depth. Does not rule out independently constructed comparators.

Missing global step: force an eligible unit pair in an overlap interval or prove an independent uniform effective height bound on the exceptional line. Local proportionality plus terminal empty intervals cannot by themselves supply that existence. No unconditional upper cutoff, global nonvanishing proof, or proof of the announced effective subspace theorem. RemainingCRT remains open.

First build required an explicit Int.neg_mul rewrite. Final build raised exponentiation.threshold to 1024 to eliminate a warning in the closed base-case computation; no theorem assumptions changed. LEAN_VERIFICATION.txt records clean compilation and dependency checks (standard Lean axioms only).