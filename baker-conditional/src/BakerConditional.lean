import LowerBound257
import AbcHardABCBridge
/-!
# A conditional zero-exclusion theorem for New Hard

Author of this file: Claude (Anthropic), 2026-12-18, at the request of
Michal Machura.

Combines two independent pieces:

* `LowerBound257.no_zero_below` (this session, Claude): no zero below
  `2^257`, checked by the Lean kernel, standard axioms only;
* `AbcSide.hard_upper_from_abc` (repository work by Michal Machura,
  developed with ChatGPT; file `HardABCBridge.lean`, renamed namespace
  `GlobalSeparation → AbcSide` only to avoid a name clash): the zero
  triple `k^2 + w^2 = 13^n N(D)` and its radical bound turn an abc
  inequality `c^9 < rad(abc)^10` into the absence of zeros `n ≥ H`.

The hypothesis `AbcTenNinths` is the abc inequality with exponent
`10/9` for coprime triples with `c ≥ 4^(2^257)`. It is NOT proved here.
Baker's explicit abc conjecture (Baker 2004; Laishram–Shorey,
Acta Arith. 155 (2012)) implies it: by Robin's bound
`ω(N) ≤ 1.3841 log N / log log N`, the factor `(log N)^ω/ω!` is at most
`N^0.06` once `c ≥ 4^(2^257)` (which forces `log log N > 170`), far
below the tolerated `N^(1/9)`. That implication is a paper argument
(see BAKER_EXPLICIT_ABC.md) and is not formalized here.

`RadicalLaws` is the repository's explicit interface to the natural
radical; it must be instantiated with the actual radical (e.g. from
Mathlib) — it is a hypothesis, not an axiom.
-/
namespace BakerConditional

/-- Same Gaussian data, two namespaces: the two definitions of `hard` agree. -/
def toGS (z : AbcSide.G) : GlobalSeparation.G := ⟨z.re, z.im⟩

theorem toGS_mul (a b : AbcSide.G) :
    toGS (AbcSide.mul a b) = GlobalSeparation.mul (toGS a) (toGS b) := rfl

theorem toGS_gp (a : AbcSide.G) (n : Nat) :
    toGS (AbcSide.gp a n) = GlobalSeparation.gp (toGS a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [AbcSide.gp, GlobalSeparation.gp, toGS_mul, ih]

theorem hard_agree (n : Nat) : AbcSide.hard n = GlobalSeparation.hard n := by
  have h1 : (AbcSide.gp ⟨8,1⟩ n).re = (GlobalSeparation.gp ⟨8,1⟩ n).re :=
    congrArg GlobalSeparation.G.re (toGS_gp ⟨8,1⟩ n)
  have h2 : (AbcSide.mul ⟨4,1⟩ (AbcSide.gp ⟨-4,7⟩ n)).re =
      (GlobalSeparation.mul ⟨4,1⟩ (GlobalSeparation.gp ⟨-4,7⟩ n)).re := by
    have h := congrArg GlobalSeparation.G.re (toGS_mul ⟨4,1⟩ (AbcSide.gp ⟨-4,7⟩ n))
    rw [toGS_gp] at h
    exact h
  simp only [AbcSide.hard, GlobalSeparation.hard]
  rw [h1, h2]

/-- abc with exponent 10/9 for all coprime triples with `c ≥ 4^H`. -/
def AbcTenNinths (rad : Nat → Nat) (H : Nat) : Prop :=
  ∀ a b c : Nat, 0<a → 0<b → a+b=c → a.gcd b=1 → 4^H≤c → c^9<(rad (a*b*c))^10

set_option exponentiation.threshold 2000 in
/-- Main conditional theorem: the abc inequality above (implied by Baker's
explicit abc conjecture) gives that New Hard never vanishes. -/
theorem no_zero_of_abc (rad : Nat → Nat) (laws : AbcSide.RadicalLaws rad)
    (abc : AbcTenNinths rad (2^257)) : ∀ n, GlobalSeparation.hard n ≠ 0 := by
  intro n
  by_cases hn : n < 2^257
  · exact LowerBound257.no_zero_below n hn
  · have hge : max 2048 (2^257) ≤ n := by
      have : (2048:Nat) ≤ 2^257 := by decide
      omega
    have h := AbcSide.hard_upper_from_abc rad laws (2^257) abc n hge
    rwa [hard_agree] at h

/-- The sequence is the SKOLEM-tool "New Hard" order-six recurrence. -/
theorem is_new_hard :
    [GlobalSeparation.hard 0, GlobalSeparation.hard 1, GlobalSeparation.hard 2,
     GlobalSeparation.hard 3, GlobalSeparation.hard 4, GlobalSeparation.hard 5] =
    [76,499,4134,37393,228720,1799543] := by decide

end BakerConditional
#print axioms BakerConditional.no_zero_of_abc
#print axioms BakerConditional.is_new_hard
