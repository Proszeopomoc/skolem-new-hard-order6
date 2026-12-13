# Polynomial escape from the exceptional locus (2026-12-13)

PolynomialEscapeCore.lean checked locally in Lean 4.35.0:
LEAN_EXIT=0, 3.49 s; all four printed theorem reports use
only propext, Classical.choice, Quot.sound; no sorryAx.

For a nonzero polynomial P of degree d, clear denominators
and write its coefficients as Gaussian integers. Let C bound
the squared norms of all lower coefficients (the nonzero
leading coefficient has norm at least one). Write the
homogeneous evaluation at (W,Z) as lead*W^d+Z*low(W,Z,cs).
The verified low_bound and homogeneous_root_bound show that,
if this evaluation vanishes and N(Z)<=N(W), then
  N(W)<=4^d*C*N(Z).
At our orbital point W_k/Z_k, Z_k=2k, ratio_escape gives
  N(W_k)>2^(2k)*N(Z_k).
If C<=2^e, a root necessarily has n=2k<2*d+e.
This is a coarse exact Cauchy-type bound and avoids root
enumeration. The affine polynomial coefficients must actually
be supplied, nonzero and with denominators cleared.

close_with_polynomial combines this bound with the Gaussian
radical inequality. If K<=2^(3B), the radical laws hold, and
every even zero satisfies either the Gaussian ABC inequality
or this specific polynomial equation, then there are no zeros
for n>=max(2048,2B,2*d+e).

The proposed Vojta instance with epsilon=1/6 and C_Vojta=0
would give K=4096, B=4 after the still-unproved height,
contact and discriminant identifications. It would then
suffice to exhibit an exceptional polynomial with
2*d+e <= L, where L is the archived exact lower bound.
This does not compute a Vojta cut or prove any specific
polynomial is valid. The scheme-level Problem and Encoded
proof, actual search result or explicit substitute,
and Gaussian height/radical identification remain open.
No new unconditional upper cutoff is claimed.

The separate concrete archived lower-bound certificate now
compiles using native_decide for giant finite checks; see
CONCRETE_ARCHIVE.md for its compiler-trust caveat.
