# Inverse phase selector — Lean 4

Extends 6960cc3. Original recurrence and initial values unchanged. No candidate scan and no increase of the lower bound.

For a Gaussian integer z=a+bi define phase5(z)=a-2b. Lean proves: if N(z) is divisible by 5 and phase5(z) is nonzero modulo5, then U=2-i divides z. The proof uses a finite 5-by-5 residue table and an explicit integer quotient. The quotient retains the nonzero phase residue. Induction therefore proves that N(z)=5^n and phase5(z) nonzero modulo5 imply z=U^n e for a Gaussian unit e. The phase satisfies phase5(U^n)=4^n modulo5; on n=4 mod48, this equals 1. Among the four norm-one units, only 1 has phase residue 1. Consequently N(z)=5^n and phase5(z)=1 mod5 select exactly U^n on this gate, without unique factorization axioms or computing the full power for comparison.

Let W=inverseUReadout(n) be the reconstructed Gaussian vector, and let (a,b) be its integer-coordinate quotients by1139. For n=4 mod48 the theorem inverse_selector_iff proves u_n=0 iff W.re and W.im are both divisible by1139, a^2+b^2=5^n, and a-2b=1 mod5. All implications verified. The selector is sufficient as well as necessary; it eliminates the full phase comparison but does not prove that the arithmetic conditions are incompatible for all n. No unconditional upper bound or global nonvanishing proof; RemainingCRT remains open.

The full compilation succeeded on the first Lean run, slower than usual because other Lean processes were active on the PC. LEAN_VERIFICATION.txt records clean output and axiom checks (standard Lean axioms only, no sorryAx).