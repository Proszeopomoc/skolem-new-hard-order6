# Gaussian orientations — Lean 4

Extends c2bbf62. Original order-six recurrence and initial values unchanged.

Let Z5=primitive5(n), Z13=primitive13(n), A=8+i, W=67 conjugate(A^n)+2n, F=n²-76313*65^n and G=4n²-4489*65^n. At a hypothetical zero, Z5*Z13=-W.

The new lemmas work with explicit Gaussian divisibility witnesses, without assuming unique factorization. If d divides Z5 and Z13 (same orientation), it divides conjugate(A^n)-68 A^n for every n and divides the rational Gaussian integer 4F at a zero. Moreover d² divides W. If d divides Z5 and conjugate(Z13) (opposite orientation), it divides conjugate(A^n)-A^n for every n and G at a zero. Its integer norm divides both coordinates of W and divides G. Because gcd(F,G)=1 at a zero and the primitive13 norm is odd on the gate, any d occurring in both orientations has norm 1.

These results classify conditional common factors; they do not prove the existence of a nonunit common factor. An independent exact integer diagnostic evaluated gcd(N(Z5),N(Z13)) for n=2164+3120*j, j=0,...,9. All ten gcd values were 1. The diagnostic is not a zero scan, does not exclude any zero candidate, and does not disprove a stronger zero-specific implication. No new lower bound, no upper cutoff, no global proof. RemainingCRT remains open.

Both compilation passes succeeded. LEAN_VERIFICATION.txt records the final clean build and axiom checks. No sorryAx. The next investigation should require an independent zero-specific arithmetic obstruction rather than further equivalent product identities.
