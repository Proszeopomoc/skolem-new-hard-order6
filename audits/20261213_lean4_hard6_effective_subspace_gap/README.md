# Effective subspace proof attempt: split-contact gap in dimension two

Extends e2244a6. No change to recurrence or initial values. Source statement inspected: Michael Rubinstein's transcription of the Alpöge statements-only archive, section VI item 13, https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#VI . Its effective subspace theorem remains unproved in that release. We do not import it, or use sorry, as an axiom.

Define SplitPair(k,a,z) by bar(V)^k | z and V^k | (a+z), where V=3+2i, a is an integer and z a Gaussian integer. The original pair (n,pairSecond(n)) satisfies SplitPair(n,n,z) at any hypothetical zero.

Unconditional Lean results:
- Explicit inverse of bar(V) modulo V: 11*bar(V)=1+V*(4-10i). It extends to powers and gives cancellation via previously proved Gaussian divisibility.
- If V^k and bar(V)^k divide a Gaussian integer then the scalar 13^k divides it.
- For two split pairs, D=a*w-b*z is divisible by 13^k. If nonzero its norm is at least 13^(2k). The upper bound N(D)<=2*(a^2 N(w)+b^2 N(z)) gives a gap criterion forcing D=0.
- The reflected lattice is explicit: z=bar(V)^k q, a=-2 Re z. Two such pairs have determinant -2i*13^k*(Re(q)Im(t)-Im(q)Re(t)); a nonzero determinant of modulus 2*13^k occurs by q=1,t=i. These pairs are not asserted to lie on the recurrence.
- For k>=16, 6084*k^2*65^k<169^k. Thus all split pairs with a^2<=k^2 and N(z)<=1521*65^k at a FIXED k are mutually proportional. This is a one-level gap principle, not uniform across k, and does not guarantee a nonzero pair exists. The line can depend on k.
- For any Gaussian annihilating relation n*c+d*z_n=0 with d nonzero, N(c)>841*13^n; proof uses N(z_n)>=841*65^n and n^2<5^n. This holds regardless of whether n is a zero, and establishes the coefficient obstruction with explicit integers. It is not a bound for an unnormalized projective coefficient alone.
- The elementary numerical inequality from e2244a6, n^10*1521^11*15625^n <=841^5*28561^n for n>=256, is now proved by induction in Lean rather than checked only by Python. The external effective theorem and projective-height formalization are NOT proved here.

Open: construct an independent sufficiently small comparator or prove a uniform effective height bound on the exceptional line, using additional recurrence-specific structure. Rank one for each k does not imply a bound on k, even if at most one actual zero is already proved. No lower-bound increase, no candidate scan, no unconditional upper bound, no global proof. RemainingCRT remains open.

The initial determinant proof compiled successfully. The expanded build required explicit arguments to power rewrites and casts from Nat to Int. Final clean compilation and dependency checks recorded in LEAN_VERIFICATION.txt. Standard Lean axioms only.
