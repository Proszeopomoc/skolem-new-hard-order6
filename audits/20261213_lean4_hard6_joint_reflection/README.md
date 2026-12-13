# Joint reflection and exact contacts — Lean 4

Extends fd1cde2, without changing the order-six recurrence or initial values.
- negative_no_zero: for every j>0, reverseN(j) != j*65^j, i.e. the numerator of the rational negative-index extension is nonzero. Proof uses incompatible residues j=0 mod4 and j=3 mod12.
- contact_geometry: at a hypothetical positive zero, the Gaussian norms of splitTerm5 and splitTerm equal the squared radii chord²+vertPlus² and chord²+vertMinus² respectively.
- reflected_exact_contacts: these two squared radii have exact 5-adic order n+1 and 13-adic order n, respectively, with unit quotients mod5 and mod13 equal to 3.
- zero_reverse_readout: at a hypothetical positive zero, reverseN(n)=4 Im(B^n)-n.

The first compilation failed on two Fin-to-Nat residue conversions; explicit change tactics fixed them. LEAN_VERIFICATION.txt records successful compilation and printed axiom dependencies. No sorryAx. The negative-index obstruction does not imply a positive-index obstruction, and the geometric norm identities are not an independent small relation. RemainingCRT remains open. No new candidate scan, lower-bound increase or unconditional upper bound.
