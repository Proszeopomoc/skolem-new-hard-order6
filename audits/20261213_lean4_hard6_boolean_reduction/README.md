# Boolean reduction of the inverse certificate — Lean 4

Extends 3f7cb2f. Original recurrence and initial values unchanged. No index scan or lower-bound increase.

A = both coordinates of W=inverseUReadout divisible by 1139.
B = norm of the coordinatewise integer quotient inverseCandidate equals 5^n.
C = phase5(inverseCandidate) = 1 mod5.
The earlier inverse_selector_iff gives u_n=0 iff A and B and C on n=4 mod48.

New unconditional logical dependency: for n=4 mod48 and n=4 mod5, A implies C. Indeed exact divisibility gives inverseC=compressedU(inverseCandidate); conjugate(V)^n=1 mod5 and inverseX=3 mod5, so 38a-b=3 mod5 and a-2b=1 mod5. Thus 100 and 110 are impossible on this gate, and u_n=0 iff A and B.

The two coordinate residuals e,f of W modulo1139 satisfy f=38e mod1139, hence A iff e=0. Define correction D=inverseC-compressedU(inverseCandidate). The exact relation compressedU(residual)=1139D proves 0<=Re D<=37 and -29<=Im D<=0 for all n. If B and C hold, the earlier phase selector gives inverseCandidate=U^n, hence u_n=-2 Re(conjugate(V)^n D). Since conjugate(V)^n=1 mod24, u_n=0 mod48, and C holds on n=4 mod48, n=4 mod5, the real coordinate of D is divisible by24 and5, and is therefore zero. Then u_n=2*invQ(n)*Im D with invQ=10 mod13. On the additional necessary gate u_n=0 mod169, cancellation gives 169|Im D, so Im D=0 and A follows. Thus 011 is excluded on the strengthened gate, and there u_n=0 iff B and C (equivalently A and B).

Of the eight logical patterns, on the initial gate 100 and 110 are impossible; on the strengthened gate 011 is also impossible. The other patterns are not excluded by this analysis; no assertion that each occurs in the actual inverse orbit. 111 is exactly the zero condition, not yet proved impossible. The additional condition u_n=0 mod169 is explicitly a hypothesis; it is necessary for any zero and not asserted to follow from CRT alone. No new lower bound, no unconditional upper bound, no global proof. RemainingCRT remains open.

Initial build errors in rewriting projections and linear expressions were corrected. Final clean Lean 4 compilation and axiom checks in LEAN_VERIFICATION.txt. Standard Lean axioms only, no sorryAx.