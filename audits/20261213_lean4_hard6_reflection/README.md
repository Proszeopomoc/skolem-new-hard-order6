# Hard6 — formal reflection and rational arc denominators

Continuation of commit 0346c0b. Original recurrence and initial values unchanged.

ArcLattice.lean is a standalone Lean Core proof of the cleared circle equation denominator inequality 2T < a²q for positive ordinate, absence of interior integer lattice points when a² <= 2T, existence of rational interior points by a secant from (-a,0), and arbitrarily large required denominators for fixed chord (choose T=a²M). ReflectionReduction.lean incorporates the same lemmas into the previously verified height reduction, proves the reflected norms, vertical scale T>28*65^(n/2) at a hypothetical zero, and establishes 224*65^(n/2)<n²q, hence q>n². It proves rational point existence, but not existence with a small denominator.

global_of_small_arc is a conditional reduction: its explicit bridge is unproved. It is not assumed by other theorems. Neither the general geometric construction nor the verified Gaussian height lower bound constructs an independent small relation. The general counterexample establishes that a uniform small denominator cannot follow from chord width and circle geometry alone; it does not refute an additional recurrence-specific property. RemainingCRT remains open. No new lower bound, no index scan, no global proof. No claim that the earlier area estimates or restrictions on every prime factor of q are formalized here.

Initial combined builds were stopped during slow compilation; subsequent attempts exposed association/rewrite issues and were corrected. The final successful builds and axiom checks are recorded in LEAN_VERIFICATION.txt. Standard Lean axioms only.
