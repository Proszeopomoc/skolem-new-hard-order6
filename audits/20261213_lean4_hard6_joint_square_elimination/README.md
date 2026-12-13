# Joint square elimination — Lean 4

Extends 28fc5ab, original recurrence unchanged. Write R=65^n, s=chord(n), x=Re(34 A^n), v=Re((4+i)B^n), J=radPlus(n), K=radMinus(n), M=reduced5(n)*reduced13(n), D=1139^2 R-M.

For every even index, J=5^n b5, K=13^n b13 and M=1139^2 R+4624 s^2-4556 sx. The following polynomial eliminates the explicit horizontal coordinate from the test:
P=(4D+2346 n^2)^2-2278^2 n^2*(n^2+4*(2346R-J-K)).
Lean verifies P=(n^2-4s^2)*(314432 n^2-18496 (x+68v)^2).
On the necessary gate n=4 mod48, n not divisible by17, P=0 iff newer(n)=0; the second factor would force an integer square equal to 17 n^2, which is impossible by reduction modulo17 twice. This formalizes and extends the earlier arithmetic compatibility test, not a new independent upper bound.

New resultant separation: any common divisor of F=n^2-76313R and G=4n^2-4489R divides 300763R=67^3 R. At a hypothetical zero, gcd(n,1139^2 R)=1 by the earlier theorem. Hence gcd(F,G)=1, as verified in resultant_branches_coprime. This constrains assignment of common prime factors of b5,b13 to the resultant branches outside the constant factor 19652. It does not show that either branch must vanish or that common factors must exist. No classification of all common prime factors claimed.

Initial proof attempts required correction of multiplication association, modular divisibility, and casts. Final clean Lean compilation and axiom audit recorded in LEAN_VERIFICATION.txt. Standard Lean axioms only, no sorryAx. No new index scan, no lower-bound increase, no unconditional upper bound, no global proof. RemainingCRT remains open.
