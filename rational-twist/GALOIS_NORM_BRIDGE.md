# Galois trace bridge — shorter abelian norm argument

Status: candidate Lean/Mathlib source, not a fully verified result.
Previous finite RationalTwistCore CI 49167327301 succeeded.
The full Galois bridge is tested separately with Lean 4.34.1,
Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
First test 49168307226 uses commit eaf5bca76b3b7f4e2484606517f2de82da2b28f5.

## New mathematical reduction
Instead of separately proving radical irreducibility for each
prime dividing the rational denominator, use the common Gaussian
norm of the four characteristic roots, 65.

Let K be a cyclotomic number field containing Q(i) and the
(48B)-th roots of unity; let c be complex conjugation on K.
For any beta in K satisfying beta^(48B)=lambda^(48A),
where lambda*c(lambda)=65, we have
  (beta*c(beta))^(48B)=65^(48A).
For every automorphism sigma of K/Q, sigma commutes with c.
Consequently sigma(beta*c(beta)) has positive real image
if beta != 0, and the same (48B)-th power. It must equal
beta*c(beta) because positive real powers are injective.
The fixed-field theorem implies beta*c(beta)=r in Q.
Applying the 5-adic valuation of rational numbers gives
  48 B v_5(r) = 48 A,
hence B divides A. This contradicts a reduced nonintegral
rational exponent A/B.

For beta in a finite Galois extension E/K with the stated power
relation, every sigma(beta)/beta is a (48B)-th root of unity
and hence belongs to K. If beta is not in K, some sigma moves it.
Trace invariance under sigma, and K-linearity, then imply
Tr(beta)=0. Thus a sum of the four radical terms cannot cancel
a nonzero base-field term. This excludes the nonintegral
rational zero once the cyclotomic and interpolation interfaces
are instantiated.

## Actual Mathlib interfaces
The pinned source declares
- IsGalois.mem_range_algebraMap_iff_fixed
- Algebra.trace_eq_of_algEquiv
- Algebra.trace_algebraMap
- padicValRat.pow, padicValRat.zpow, padicValRat.mul
- IsCyclotomicExtension.isAbelianGalois
- IsCyclotomicExtension.splits_X_pow_sub_one
- Complex.mul_conj'

GaloisTraceCandidate.lean expresses the trace and norm arguments
and their combination with explicit assumptions. It is not
yet a proof of the actual p-adic root's irrationality. The
cyclotomic field, all roots of unity, conjugation, and p-adic
interpolation must still be instantiated; integral twisting
and the final irrationality decision remain separate.
The existing numerical bounds do not change.
