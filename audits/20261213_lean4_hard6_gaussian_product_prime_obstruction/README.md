# Gaussian product and inert-prime transfer obstruction — Lean 4

Extends 7d2807a; original recurrence and initial values unchanged.

For even n the product Z5*Z13 of the Gaussian factors after removing 4+i and 4-i equals 68 A^n + conjugate(A^n) + 4 Re((4+i) B^n). At a hypothetical zero this simplifies exactly to -67 conjugate(A^n)-2n. Thus N(Z5)N(Z13)=N(67 conjugate(A^n)+2n). This retains Gaussian phase information lost in the earlier scalar norm product.

Any common integer divisor of the two coordinates of W=67 conjugate(A^n)+2n divides G=4n²-4489*65^n. At a hypothetical zero gcd(F,G)=1, hence gcd(gcd(Re W,Im W), F)=1. Coordinate divisors therefore occur only in the two linear resultant branches, not F.

A factor 3 modulo4 cannot be a Gaussian norm, but may have divisors which are norms: 5 divides 15 and 5=N(1+2i). The formal generic excluded_modulus_norm proves that any integer modulus p>1 for which p|a²+b² implies p|a and p|b cannot divide either primitive norm at a zero. The usual prime criterion for p=3 mod4 follows from elementary number theory, not a fully formalized prime theorem here.

The original sequence gives a stronger illustration: for every n=4 mod48, Lplus=0 mod3, Lminus=2 mod3, while both primitive norms are 1 mod3. Thus the inert prime 3 is forced in the resultant but absent from both norms. The divisibility of the common norm divisor into the resultant cannot by itself force an inert prime into a norm. This does not exclude other recurrence-specific constraints. No forced forbidden divisor established; no global proof, no index scan or lower-bound increase, no upper cutoff. RemainingCRT remains open.

First compilation failed on a definitional equality containing an added zero; corrected by explicit simplification. Final clean Lean verification in LEAN_VERIFICATION.txt, standard axioms only, no sorryAx.
