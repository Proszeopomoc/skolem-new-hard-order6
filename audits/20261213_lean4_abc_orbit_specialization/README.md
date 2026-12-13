# Orbit-specific EffectiveABC encoding — verified algebra, scale obstruction

Base: df359334db04597f22d47d662ca2a4c7cc61b7c5. Separate worktree and branch research/abc-orbit-specialization; no changes to DOAM or active structure-engine main. No new index scan and no increase of the lower bound.

## Lean verified

At a hypothetical zero, z=pairSecond(n), x=-n/2, y=Im z, N(z)=13^n*reduced13(n). Prior exact index-product coprimality yields gcd(n,N(z))=1, gcd(n/2,y)=1 and hence gcd((n/2)^2,|y|^2)=1. The sum of these two squares is N(z). Thus no gcd normalization is needed for this particular ABC triple.

For any block length L, set p=bar(V)^(n/L), r=bar(V)^(n%L), q=U^(n/L), t=U^(n%L) (integer division). The grouped orbit F= p^L*r*compressedU(q^L*t) exactly equals z on even indices. Its norm identically equals N(p)^L*N(r)*N(compressedU(q^L*t)). Four Gaussian integers, eight integer coordinates. The polynomial identity holds for arbitrary coordinates; the specific known factor 13^n holds at the original target only, not at arbitrary replacements. For each positive modulus M, every coordinate can be replaced by a congruent integer in [1,M]; the grouped orbit congruence and norm identity persist. Positivity of the input coordinates does NOT guarantee nonvanishing of each output summand. No assertion that this supplies all the required probe certificates.

Clean integrated compile after explicit Int.natAbs_natCast rewrite. See LEAN_VERIFICATION.txt. Standard Lean axioms only.

## Exact limitation of reuse of unchanged general criterion (mathematical derivation, not a new Lean theorem)

Inspected the pinned EffectiveABC implementation in DOAM_ABC_BUILD, specifically Effective/Params.lean, Effective/Rational/ParameterChoice.lean, Effective/Rational/Deduction.lean, Effective/Rational/Estimates.lean, Effective/Line/Statement.lean, Effective/Criterion.lean and Rational/ProbesMain.lean.

The unchanged Params requires s>=10^10, k>=exp(s^300), X>=exp(k^10000), H=X^1000. Consequently log H>=1000*k^10000>=1000*exp(10000*s^300)>=1000*exp(10000*10^3000). This is independent of the dimension of the encoding. At n<=2^37759 the log-height of the primitive norm triple is H=log N(z)<=log(1521)+n*log(65)<8+5n<=8*2^37759 (for n>=3). Therefore log H<37762*log 2<37762. These inequalities are incompatible with the required scale. In particular replacing the digit record by eight coordinates alone cannot make the existing criterion applicable around the previously excluded range. This is an obstruction to this unchanged proof architecture, not a lower bound on possible effective estimates for the sequence.

The stronger line certificate also requires 40<=epsilon*log s, with epsilon=eta/100 in Rational.Case. At eta=143/1250, log s>=4000/eta=5000000/143; approximate binary exponent of s is at least 50444 if s is chosen as a power of two. Tightening general parameter choice only reduces constants, and does not by itself remove the scale hierarchy.

Next necessary research step: construct the specialized probe saving and polynomial nonvanishing certificates with a different scale regime, not merely rewrite the final ABC inequality. Existing generic certificates are proved for digitForm and require more than the grouped identity and modular lifts. No new effective cutoff obtained here; the previously verified DOAM upper cutoff remains the applicable result. No proof of global nonvanishing.
