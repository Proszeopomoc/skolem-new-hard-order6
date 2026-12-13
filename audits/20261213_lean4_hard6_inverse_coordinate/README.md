# Inverse coordinate reconstruction — Lean 4

Extends 1638f09. Original recurrence and initial values unchanged. No new index scan or lower-bound increase.

For n=4 mod48 define p+iq=conjugate(V)^n, M=13^n, x=-floor(n/2). Lean proves p=11 mod13 and explicitly constructs its inverse I modulo M using I=6*S_n(1-6p), where S_0=0 and S_(k+1)=1+t*S_k. This is an existence/correctness formula, not a claim of optimal computational complexity.

Gaussian divisibility (p+iq)|(x+iy) is equivalent to M|(py-qx), using p^2+q^2=M and the explicit modular inverse. The unique centered solution is Y=(x*q*I+floor(M/2)) mod M-floor(M/2). Lean proves divisibility, uniqueness in the centered interval, and that at a hypothetical zero the original z_n lies in that interval by the previously established archimedean norm bounds. Thus u_n=0 iff z_n=x+iY on n=4 mod48.

The recovered quotient C=(x+iY)/(p+iq) is an exact Gaussian integer; Lean verifies both integer coordinate divisions. For even n, z_n=conjugate(V)^n*(34 conjugate(U^n)+(4+i)U^n), U=2-i. The inverse linear map T(C)=34 conjugate(C)-(4-i)C obeys T(34 conjugate(u)+(4+i)u)=1139u for all Gaussian integers u. Hence at a zero T(C)=1139 U^n, and N(T(C))=1139^2*5^n=1297321*5^n. This is a necessary norm condition, not sufficient by itself; the full reconstructed vector equality is equivalent to the original zero condition.

The inverse construction determines a unique candidate for each n without enumerating y, but still depends on n. No independent proof that its norm or phase must fail at large n. No global proof, no unconditional upper bound, no proof of the announced effective subspace theorem. RemainingCRT remains open.

Initial build had two proof elaboration errors, fixed by ordering the imaginary multiplication terms and expanding both centered interval bounds. Final integrated build and dependency checks recorded in LEAN_VERIFICATION.txt. Standard Lean axioms only, no sorryAx.
