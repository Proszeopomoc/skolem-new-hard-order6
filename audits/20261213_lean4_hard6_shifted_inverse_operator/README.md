# Shifted inverse reflection — Lean 4

Extends 23f1875. Original order-six recurrence and initial values unchanged.

For the integer reflected numerator R(n)=reverseN(n), the exact identity is
80600 R(n)+3593 R(n+1)-332 R(n+2)+9 R(n+3)+92820 n=92820 newer(n).
Thus the zero condition is equivalent to one affine linear combination of four reflected observations. This is reconstruction, not an independent relation.

The coefficient vector is unique up to integer scaling among universal linear readouts using shifts 0,1,2,3. There is no nonzero universal readout using only shifts 0,1,2. A^h has imaginary residue 1 modulo5 for every h>0, which also rules out a single shifted reflection with nonzero scaling and a coordinate-independent correction preserving the entire integer zero hyperplane.

The affine rigidity theorem states that any integer affine form L=P*a+Q*b+R*c+S*d+C vanishing on every integer point of 68*a+8*c-2*d+2*m=0 is necessarily proportional to that equation: 2L=-S*(68*a+8*c-2*d+2*m). This rules out independent relations obtained solely by universal affine zero-preserving operators on the four coordinates, including finite linear combinations of shifted reflected observations. It does NOT rule out operators using additional arithmetic or nonlinear properties of the actual orbit.

All source checks succeeded. LEAN_VERIFICATION.txt records clean compilation and 58 axiom dependency checks, standard Lean axioms only. No global proof, no upper bound, no new candidate search or lower bound increase. RemainingCRT remains open. Stop expanding universal affine reflection operators; the next route must exploit additional recurrence-specific arithmetic.
