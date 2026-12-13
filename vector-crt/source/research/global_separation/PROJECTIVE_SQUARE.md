# Projective square and self-index modular obstruction (2026-12-13)

## Geometry without large angle computations

For even n=2k use a=(2-i)^k and b=(3+2i)^k. Both have
integer coordinates, norm(a)=5^k and norm(b)=13^k.
Every nonzero vector can be quarter-turned into the chart
x>0, -x<=y<=x. Its direction is represented by (chart,y/x),
with exact inverse up to the original length. We retain x,y
to retain the full original vector. This is a radial projection
onto one side of a square; the rational coordinate is not an
angle, and does not preserve Euclidean distance.

Write A+iB=den(a^2)=34*a^2+(4-i)*conj(a^2).
For b=s+it:
  hard(2k)/2=k+A*(s^2-t^2)-2*B*s*t.
At a hypothetical zero this yields the generalized Pell equation
  (A*s-B*t)^2-(A^2+B^2)*t^2=-A*k.
There is also a dual form in a with coefficient
C+iD=dual(b^2)=34*b^2+(4+i)*conj(b^2).
The half-exponent vectors have smaller coordinates than the
previous full-exponent vectors. The quartic / Pell representation
does not by itself solve the recurrence or eliminate its exponential
output size.

## New variable-modulus condition

If hard(2k)=0, the two full-exponent products have real part -k:
  k^2+w1^2=13^(2k)*norm(den((2-i)^(2k)))
  k^2+w2^2=5^(2k)*norm(dual((3+2i)^(2k))).
Take any positive odd m dividing k with gcd(m,65)=1.
Reducing these identities modulo m and using modular inverses
of 13^k and 5^k shows that both norms must be squares mod m.
Therefore either Jacobi symbol being -1 excludes a zero.
A Jacobi symbol +1 or 0 is not a sufficient square condition.
The theorem hard_self_modulus verifies the necessary congruences
for every k with the explicit inverse hypotheses. The standard
Jacobi-symbol implication and the concrete huge computations
are not separately checked by Lean.

For m equal to the odd cofactor of k after removing all factors
2,5,13, the required Gaussian powers can be computed mod m.
This uses O(log k) bits per coordinate and O(log k) modular
multiplications, instead of O(k) bits for the full power. The
direct check hard(2k) mod m is stronger, since a zero mod m
implies both norm square conditions. A single norm test needs
only one of the two Gaussian powers. No factorization of m
is required for the Jacobi calculation.

## Tests on DESKTOP-688UDEC

projective_square.py:
1000 small k: exact quarter-chart reconstruction, both half-power
forms, and Pell identity checked. 954 eligible nontrivial m;
first Jacobi test excludes439, second470, union647. These are
index exclusions, not fully resolved sequences.
Independent Jacobi implementation cross-check against SymPy
on 4100 small input pairs passed.

The first two actual astronomical candidates of the existing
CRT class n=r+j*L from factor_structure.json were tested,
not small analogues. See projective_square_results.json for
timings, SHA256 of residues and the two direct modular checks.
Both first norm symbols are -1. Thus assuming the existing
CRT restriction, any zero must have n>=r+2*L, approximately
4.181678244572508e5478 (5.19126 times the preceding lower bound).
The full CRT chain has not been reflected into Lean, and
these numerical modular exclusions are Python computations.
No all-index result follows; the variable modulus depends
on k, so a universal Jacobi-sign or other separation theorem
would be necessary to use it for an infinite tail.

## Formal verification
ProjectiveSquareCore.lean, Lean 4.35.0:
LEAN_EXIT=0, 3.55 seconds. Six printed theorem reports for
chart_cover, hard_half_vectors, hard_half_dual, pell_identity,
square_projection, hard_self_modulus. All only
propext, Classical.choice, Quot.sound. No sorryAx.
The linked VectorCore CI49150982640 passed.
New CI adds ProjectiveSquareCore.
Stable engine, public preprint and verified EffectiveABC
upper bound unchanged.
