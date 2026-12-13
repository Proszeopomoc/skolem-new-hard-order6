# Linear resultant factors and primitive Gaussian norms — Lean 4

Extends d64fb68 without changing the order-six recurrence or initial values.

For even n put r=65^(n/2), F=n²-76313*r², Lminus=67*r-2*n, Lplus=67*r+2*n. G=4*n²-4489*r²=-Lminus*Lplus. At a hypothetical zero all three F,Lminus,Lplus are pairwise coprime. Both linear factors are 3 modulo 4 for even n, hence neither is a Gaussian norm. This does not exclude individual divisors of them from appearing in a norm.

The exact Gaussian factorization bracket5=(4+i)*primitive5, bracket13=(4-i)*primitive13 gives b5=17*norm(primitive5), b13=17*norm(primitive13). On n=4 mod48 the primitive norms have residues 2 and 12 modulo17, respectively, so each reduced norm has exactly one factor of 17. Cross residues: norm(primitive5)=2 mod13, norm(primitive13)=4 mod5. At any hypothetical zero b5*b13 is a unit modulo67; hence both primitive norms are units modulo67.

A common divisor of the two integer coordinates of primitive5 divides 67*13^n; analogously for primitive13 it divides 67*5^n. Using the cross and 67 residues, primitive_coords_coprime establishes that both coordinate pairs are coprime at any hypothetical zero. By the elementary sum-of-two-squares prime divisor criterion this would restrict odd prime divisors of their norms to 1 mod4; that general prime criterion is not formalized in this file. No conclusion that the common norm divisor equals17, or that a whole linear resultant factor must divide either norm.

Initial compilation errors in unfolding, multiplication association, and modular rewrites were corrected. The final clean compilation and axiom checks are recorded in LEAN_VERIFICATION.txt. Standard Lean axioms only, no sorryAx. No new index scan, no lower-bound increase, no upper cutoff, no global proof. RemainingCRT remains open.
