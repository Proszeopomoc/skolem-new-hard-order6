# Rationality reduction for the unique 7-adic root (2026-12-13)

Research note: classical mathematical argument, not yet a full Lean
formalization. The finite arithmetic prerequisites are kernel-checked
in RationalTwistCore.lean (Lean 4.35.0, exit 0, 3.64s, five axiom
reports, no sorryAx and no native_decide). This does not assert an
irrationality proof or a new numerical upper bound.

## 1. Target and interpolation
Let a=8+i, b=-4+7i. The sequence is
u_n=n+34*a^n+34*conj(a)^n+(4+i)*b^n+(4-i)*conj(b)^n.
Any natural zero lies on n=4 mod 48 (previous gate).
Put K0=Q(i), and embed into Q_7(i), the unramified quadratic extension
of Q_7 (X^2+1 irreducible modulo 7). The four lambda are units and
lambda^48=1 mod 7. On j in Z_7 define
F(j)=4+48*j+sum c_lambda*lambda^4*exp(j*log(lambda^48)).
All interpolation operations converge. F(j)-F(j') is congruent to
48*(j-j') modulo 7^(v_7(j-j')+1) for distinct j,j': principal-unit
power congruence, or first prove for natural j,j' and extend by
continuity. Hence v_7(F(j)-F(j'))=v_7(j-j'). The rational-valued
(conjugation-invariant) F maps Z_7 to Z_7, and its residue map is
bijective at each precision, by the unique-lift argument.
There is exactly one root alpha in Z_7; first digit alpha=2 mod 7
verified. Let x=4+48*alpha; x=2 mod 7.
Every natural zero gives this root. We prove the converse for
RATIONAL alpha below.

## 2. No nonintegral twisted rational zero for this particular LRS
Suppose x=A/B in lowest terms, B>1. A is nonzero.
Let beta_lambda be the four interpolated exponential terms
without their coefficients. Since 48*B*alpha=A-4*B,
beta_lambda^(48*B)=lambda^(48*A). Thus beta_lambda is algebraic,
and differs from a B-th root of lambda^A by a root of unity.
The sum x+sum c_lambda*beta_lambda=0 is an algebraic identity.

Claim: for every lambda in {a,conj(a),b,conj(b)}, no B-th root
of lambda^A lies in an abelian extension of Q.
Proof: if such a root lies in an abelian extension, Bezout for A,B
gives a B-th root of lambda there; choose a prime ell|B and raise
to B/ell to obtain delta with delta^ell=lambda. Each lambda has a
Gaussian prime factor of valuation 1:
a=(2-i)*(3+2i), b=-(2-i)*(3-2i), and conjugates.
The factors of norms 5 and 13 are Gaussian primes, distinct from
each other's conjugates. By Eisenstein over Z[i],
[K0(delta):K0]=ell. This field must be normal over Q because
it is a subfield of an abelian Galois extension.
For ell odd, normality over K0 gives a primitive ell-th root of
unity in K0(delta). Its degree over K0 is at most ell-1 and divides
ell, so equals 1, impossible as K0 has only fourth roots of unity.
For ell=2, normality over Q gives a square root of conj(lambda)
in K0(delta); their product squares to 65. Thus K0(delta)=
K0(sqrt(65)), a quadratic extension (sqrt(65) not in K0).
Writing delta=r+s*sqrt(65), with r,s in K0, its square in K0
forces r*s=0. Either lambda or lambda/65 is a square in K0.
Both are impossible: lambda has a prime of odd valuation,
and lambda/65=1/conj(lambda) has a prime of odd valuation.
This proves the claim.

Take K=Q(i,mu_(48*B)), an abelian cyclotomic extension.
None of the beta_lambda lies in K by the claim, since their
root-of-unity factors lie in K. The splitting field E obtained by
adjoining all beta_lambda to K is Galois over K. Each beta_lambda
transforms by a character of Gal(E/K) with values in mu_(48*B);
the character is nontrivial, else beta_lambda belongs to K.
Its trace to K is zero (sum of a nontrivial character).
Taking the trace of x+sum c_lambda*beta_lambda=0 gives
[E:K]*x=0, contradiction. Therefore rational x must be integral.
This argument also excludes nonintegral twisted rational zeros
in the general sense with arbitrary root-of-unity factors on
the nonconstant exponential terms, by enlarging the cyclotomic
base field to contain those factors. It assumes the coefficient
of the polynomial term x is unchanged; for any additional
root-of-unity twist on that term include it in K as well.

## 3. No spurious integral root of the 7-adic interpolation
We now assume x=n is an integer. It is not necessarily a priori
4 mod 48 as an ordinary integer, so twisting must be handled.
Let omega_lambda be the Teichmuller root of unity of lambda in
Q_7(i). Principal-unit interpolation gives
beta_lambda=lambda^n*omega_lambda^(4-n).
Generator g=1+2i modulo 7 has order 48. Let eta be its Teichmuller
lift. The residues of the four lambda are g^34,g^46,g^40,g^40,
respectively. This and g^12=-i mod 7 are checked in Lean.
Writing zeta=eta^2 (primitive 24th root), I=zeta^6=-i,
J=zeta^8 (primitive cube root), d=4-n, the twists are
zeta^(17*d),zeta^(23*d),zeta^(20*d),zeta^(20*d).

First exclude n<=0: for n<=-2 the modulus of all exponential
terms combined under any complex embedding is at most
(68+2*sqrt(17))*65^(n/2)<77/65<2<=abs(n);
all twists have modulus one. n=0,-1 excluded by n=2 mod 7.
Thus n>0.

If d is odd, the automorphism zeta -> -zeta of Q(zeta)
fixes Q(i) and the two b-terms but negates both a-terms.
Subtracting the conjugate of the zero equation shows the two
a-terms sum to zero. This implies (a/conj(a))^n is a root
of unity, impossible by its nonzero Gaussian prime valuation
and n>0. Hence d=2m.
Since zeta^2=I^3*J (check exponents mod 24),
the four twists become I^(3m)*J^(2m), I^m*J^(2m),
J^(2m),J^(2m). The entire exponential sum is J^(2m)
times an element of Q(i). Since it equals -n !=0,
J^(2m) lies in Q(i), hence 3 divides m. Thus d=6h.
The twists are then I^h,I^(-h),1,1. The zero equation is
n+68*Re(I^h*a^n)+2*Re((4+i)*b^n)=0.
We only need its residue modulo 48. Both a^48,b^48=1 mod48,
and h mod4 is fixed by n mod24; hence this residue depends
only on n mod48. For the 8 possible residues n=4 mod6 the
respective residues of the twisted sum are:
n     4  10  16  22  28  34  40  46
value 0  18   4  46  24  42  28  22
The complete finite implication twist_table in Lean proves
that only n=4 mod48 can be a zero. Then h=0 mod4, all twists
are 1, and the original u_n is zero.
Consequently the unique 7-adic root alpha is rational if and
only if it corresponds to an actual natural zero of this LRS.
In fact rational alpha must be a nonnegative integer.
No assertion is made that alpha is irrational or transcendental.

## 4. Significance and limits
For the base-7 digits of alpha this proves an exact dichotomy:
either they eventually become all zero (a genuine integer zero),
or they are not even eventually periodic (irrational alpha).
There is no nonintegral rational periodic tail and no negative
integer tail. In particular a finite nonzero periodic tail is
not evidence of an alternative rational solution.
The proof is special to the Gaussian factorization, the linear
term n and the four Teichmuller exponents. It is not a solution
of the remaining irrationality decision. Infinite digit
nonperiodicity must still be established by an independent
argument. Grouping 2,3,5 into base 12 or 60 does not prove it.
Existing unconditional upper and lower cutoffs remain unchanged.

## 5. References and status
Bacik et al., On the p-adic Skolem Problem, STACS 2026,
https://doi.org/10.4230/LIPIcs.STACS.2026.8, sections 1.3,1.4,4.1.
Bilu et al., Twisted rational zeros of linear recurrence sequences,
JLMS 2025, https://doi.org/10.1112/jlms.70126.
These identify the rationality and twisting issues; the
specific argument above was derived for our actual recurrence.
No claim of worldwide novelty. Full formalization of the
cyclotomic/Galois and p-adic parts is still pending.
