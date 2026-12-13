import ConditionalUpperCore
namespace GlobalSeparation

-- The numeric radical gap needed by EffectiveABC.log_radical_bound.
-- All k>=1024, not a finite numerical check.
theorem effective_radical_gap (k : Nat) (hk : 1024 ≤ k) :
    771147^10*k^28*(5^20)^k < (65^8)^k := by
  have H : 1 ≤ k^3 := Nat.one_le_pow 3 k (by omega)
  have J : k^28 ≤ k^31 := by
    calc
      k^28 = k^28*1 := by simp
      _ ≤ k^28*k^3 := Nat.mul_le_mul_left _ H
      _ = k^31 := by rw [← Nat.pow_add]
  have C : 771147^10 ≤ 2^220 := by decide
  have B := Nat.le_trans (Nat.mul_le_mul C J) (cf_abc_poly k hk)
  have P : (2*5^20)^k < (65^8)^k :=
    Nat.pow_lt_pow_left (by decide) (by omega)
  rw [Nat.mul_pow] at P
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ B) P

end GlobalSeparation
#print axioms GlobalSeparation.effective_radical_gap
