# Inverse reflection and transfer obstruction — Lean 4

Extends 06cb3c2; original recurrence and initial values unchanged.
- forward_phase13: for n=4 mod48, Im(A^n)=1, Re(B^n)=7, Im(B^n)=4 mod13.
- reverse_unit_at_zero: at any hypothetical forward zero, reverseN(n)=10 mod13.
- inverse_reflection_unique: given n and the exact reflected numerator, forward zero, the two circle norms and the signed residues modulo13 uniquely determine all four coordinates. This is reconstruction, not an independent observation.
- reverse_transfer_obstruction: no integer k with k nonzero mod13 and integer l can give k*reverseN(n)+13*l=0 at a hypothetical forward zero. This excludes that class of zero-preserving reflection maps, not all operators.
- zero_imaginary_large: at a hypothetical zero, |Im(B^n)|>n; proof uses integral radius 65^(n/2), nonzero imaginary coordinate, and the gap between consecutive integer squares.
- reverse_far_at_zero: reverseN(n)<-5n or reverseN(n)>3n. This is a separation of the integer reflected numerator, not a bound for the index or the normalized negative-index value.

First four checks passed. Additional inequality initially failed because Lean tokenized '<-' as a single token; corrected spacing and unused parameter warning. Final clean compilation and axiom checks in LEAN_VERIFICATION.txt. RemainingCRT remains open. No new index scan, lower-bound increase or unconditional upper bound. No independent small relation constructed.
