import UpperRoutesCore

set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 10000000

namespace GlobalSeparation

theorem zero_norm_equation (a b : G) (k : Int)
    (h : (mul (den a) b).re = -k) :
    k*k + (mul (den a) b).im*(mul (den a) b).im =
      norm (den a)*norm b := by
  rw [← norm_mul]
  simp [norm,h]
  grind

theorem cf_abc_ratio (k : Nat) (hk : 1024 ≤ k) :
    (k+1)^31 ≤ 2*k^31 := by
  have H : 1024*(k+1) ≤ 1025*k := by omega
  have Hpow := Nat.pow_le_pow_left H 31
  rw [Nat.mul_pow,Nat.mul_pow] at Hpow
  have C : 1025^31 ≤ 2*1024^31 := by decide
  have J := Nat.mul_le_mul_right (k^31) C
  have HH := Nat.le_trans Hpow J
  have E : 2*1024^31*k^31 = 1024^31*(2*k^31) := by grind
  rw [E] at HH
  exact Nat.le_of_mul_le_mul_left HH (by decide)

theorem cf_abc_poly (k : Nat) (hk : 1024 ≤ k) :
    2^220*k^31 ≤ 2^k := by
  obtain ⟨j,hj⟩ : ∃ j : Nat, k=1024+j := ⟨k-1024,by omega⟩
  subst k
  clear hk
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.add_succ,Nat.pow_succ]
    have H := cf_abc_ratio (1024+j) (by omega)
    calc
      2^220*(1024+j+1)^31 ≤ 2^220*(2*(1024+j)^31) := Nat.mul_le_mul_left _ H
      _ = (2^220*(1024+j)^31)*2 := by grind
      _ ≤ 2^(1024+j)*2 := Nat.mul_le_mul_right 2 ih

-- Arithmetic consequence of the quantitative abc inequality after
-- clearing the positive denominator and bounding the radical.
-- This is NOT a proof of abc or of the radical-bound derivation.
theorem conditional_abc_bound (A k : Nat) (hk : 1024 ≤ k)
    (h : (65^9)^k ≤ A*2^220*k^31*(5^22)^k) :
    2^(2*k) < A := by
  have H : (8*5^22)^k < (65^9)^k :=
    Nat.pow_lt_pow_left (by decide) (by omega)
  rw [Nat.mul_pow] at H
  have J := Nat.lt_of_lt_of_le H h
  have Q : 8^k < A*2^220*k^31 := Nat.lt_of_mul_lt_mul_right J
  have P := cf_abc_poly k hk
  have R : A*2^220*k^31 ≤ A*2^k := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ P
  have T := Nat.lt_of_lt_of_le Q R
  have E : 8^k = 2^(2*k)*2^k := by
    rw [← Nat.pow_add]
    rw [show 2*k+k=3*k by omega,Nat.pow_mul] <;> rfl
  rw [E] at T
  exact Nat.lt_of_mul_lt_mul_right T

theorem cofactor_not_square (m : Nat) (h : m%3=2) : ¬ ∃ x : Nat, m=x^2 := by
  intro H
  obtain ⟨x,hx⟩ := H
  rw [hx,Nat.pow_mod] at h
  have hr : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases hr with a|a|a <;> rw [a] at h <;> contradiction

end GlobalSeparation
#print axioms GlobalSeparation.zero_norm_equation
#print axioms GlobalSeparation.cf_abc_ratio
#print axioms GlobalSeparation.cf_abc_poly
#print axioms GlobalSeparation.conditional_abc_bound
#print axioms GlobalSeparation.cofactor_not_square
