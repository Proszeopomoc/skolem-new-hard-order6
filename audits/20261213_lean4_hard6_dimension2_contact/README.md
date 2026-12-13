# Two-dimensional 13-adic contact compression

Extends commit 2f86934. The original order-six recurrence and initial values are unchanged. No index scan or lower-bound increase.

## Unconditional, checked by Lean 4

Set A=8+i, B=-4+7i, V=3+2i, z=34 conjugate(A^n)+(4+i) B^n. Then u_n=n+2 Re(z). For all n, 841*65^n <= N(z) <= 1521*65^n. At any even n, conjugate(V)^n divides z in Z[i]; at a zero, V^n divides n+z. In fact at a zero n+z=-conjugate(z). These are explicit Gaussian divisibility and exact integer norm bounds; all are verified in Dimension2.lean without sorryAx.

## Conditional effective upper cutoff (not a Lean theorem)

This section applies the *announced*, unproved effective Subspace Theorem of Alpoge and an anonymous collaborator (statements-only release 2026-12-07). Source: Michael Rubinstein's transcription, section VI, item 13, https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#VI ; status https://isitsolved.com/claims/3847 . The publicly available statements do not contain proofs. All height calculations below are mathematical derivations conditional on the accuracy and eventual proof of that statement. They are NOT imported as an axiom into Dimension2.lean.

Let K=Q(i), x=(n,z), T={V,conjugate(V)} be the two finite places above 13. At every hypothetical zero n>=2164 and n=6 mod13, so n is a unit at both finite places, ||x||=1 there, and at the complex place ||x||=N(z) since n^2<N(z). Use the three forms X,Y,X+Y (all affine coefficient heights zero); choose X,Y at infinity and conjugate(V), and X+Y,Y at V. Each pair is linearly independent. Normalize complex absolute value by squaring and finite values by ideal norm. Since conjugate(V)^n|z and V^n|(n+z), the normalized product Pi <= n^2/(841*65^n*13^(2n)). The relative projective height H_K(x) <= N(z) <=1521*65^n, since coordinates are Gaussian integers. Therefore Pi <= H_K(x)^(-11/5) if
n^10*1521^11*15625^n <= 841^5*28561^n.
The inequality holds for all n>=256: exact base case at 256, and the step follows from (n+1)/n<=33/32 and 15625*33^10<28561*32^10. audit.py checks both integer inequalities.

For the announced effective theorem choose r=2 variables, R=3 forms, d=2, parameter j=4 (epsilon=1/5). Its stated threshold factor is B=2^E, E=96^76*3^7*5^6*4^7. The height multiplier 1+h(L)+log|D_K|+sum(log Nv) = 1+log4+2log13 <8. The absolute projective logarithmic height h(x)=h(n:z) >= log(|z|/n) >= log29+(n/2)log65-log n > n for n>=256. A nonzero hyperplane coefficient vector y annihilating x in dimension two must be proportional to (z,-n), so h(y)=h(x). The announced result would require h(y)<=4^2*(2+1)^2*(1+h(L))=144 once h(x)>8B. Consequently, CONDITIONAL ON THE ANNOUNCED THEOREM, every zero must have n<2^(E+3).

The earlier dimension-three conditional approach used four forms and a larger exponent. This compression removes the need to bound the height of arbitrary three-coordinate relations; in dimension two the annihilator's projective height is exactly that of the input. This is a conditional improvement, NOT an unconditional effective upper bound and NOT a proof of nonvanishing. E is about 2.516e162, still vastly above the existing lower-bound exponent 37759. Neither the conjectural theorem nor the numerical gap closes the original problem.

Unconditional classical subspace theorem gives finiteness of eligible projective ratios; in this dimension it still gives no effective height cutoff. The normalized product inequality alone is not a contradiction. No claim of a universal logarithmic valuation bound. RemainingCRT remains open.

Lean verification: see LEAN_VERIFICATION.txt. Standard Lean axioms only.
