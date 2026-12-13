# Exact vector orbit and fixed hyperplane (2026-12-13)

For the hard sequence and n=2k, put A=8+i, B=4+7i,
a+ib=A^(2k), c+id=B^(2k). Then
hard(2k)=2*(34*a+4*c+d+k).
The raw six-coordinate state is (a,b,c,d,k,1).
A single integer linear operator advances this state:
(a,b) -> (63*a-16*b,16*a+63*b)
(c,d) -> (-33*c-56*d,56*c-33*d)
(k,1) -> (k+1,1).
The first two blocks multiply squared norms by 65^2.
Dividing the state by 65^k gives a bounded normalized orbit;
its two rotation blocks are the above blocks divided by 65,
and the last block is [[1,1],[0,1]]/65.
The zero target is the fixed hyperplane
34*x1+4*x3+x4+x5=0 in this six-dimensional state space.
No trig approximation and no loss of coordinates. The operator
is a representation of the original recurrence, not a new
polynomial-time algorithm in the bit length of k.

## Relative phase vector and two circle tests
For a complex vector a=A^n (even n), v=(3+4i)^n, R=5^n,
the secondary vector is (4-i)*a*v/R.
The zero condition requires
(4*Re(a)+Im(a), Re(a)-4*Im(a)) dot v = -R*(k+34*Re(a)).
The normal has squared norm 17*N(a). The squared determinant
with v equals R^2*(17*N(a)-(k+34*Re(a))^2) at a zero.
This is the exact moving-line intersection, not a fixed-target
chord inequality.

More generally for any two Gaussian terms P=c*z^n and Q=d*w^n,
a zero at n=2k requires k+Re(P)+Re(Q)=0.
Both N(Q)-(k+Re(P))^2 and N(P)-(k+Re(Q))^2
must be nonnegative integer squares. Each test can be done
from one term and the norm of the other, without computing
both full vectors. Non-square proves nonzero for that index.
This differs from the earlier combined-vector norm square test
in geometry.py. It is an elementary necessary condition.

## Exact results
vector_test.py / vector_results.json on DESKTOP-688UDEC:
209 hard indices n=4 mod48 up to10000: both tests excluded all.
All 2270 unresolved benchmark inputs, even n=2..128:
145280 indices; first square obstruction excludes145237,
second excludes145254, union145279, negative discriminant
in at least one test92404. Previous two-axis test excluded145018.
New union excludes261 of its262 survivors. Combined145279.
All3 positive exact-zero controls retained.
The single survivor is dataset index800, n=2:
terms (((3,3),(-9,2)),((-4,0),(-7,6))),
P=(339,123), Q=(-52,336).
The two discriminants are 0 and 127449=357^2.
Actual u(2)=576, which is 1 mod5. It is not a zero.
This is a simple additional modular check, not a new global theorem.
Runtime10.0085s, includes previous axis check and exact value
control. No performance comparison claim.

## Formal verification
VectorCore.lean Lean4.35.0: LEAN_EXIT=0, runtime3.45s.
Nine printed axiom reports for vector_lagrange, partner_square,
vector_obstruction, moving_line_discriminant, hard_vector_necessary,
state_step, readout_hard, rotation_blocks, fixed_hyperplane.
Only propext, Classical.choice, Quot.sound; no sorryAx.
The new CI adds VectorCore to the linked research check.
Prior RationalCircleCore CI49150319777 passed.

## Limit
The target hyperplane is fixed, but its intersection with the
two rotating circles and the decaying coordinates remains a
nontrivial shrinking-target problem. The integer representation
requires O(k) bits, even if powering is logarithmic in k in
number of multiplications. No all-index separation inequality,
no additional globally resolved sequence. Stable engine and
public preprint unchanged.
