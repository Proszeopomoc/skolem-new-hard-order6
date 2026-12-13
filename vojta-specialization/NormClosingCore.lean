import ClosingCore
set_option maxHeartbeats 10000000
namespace DOAMNormClosing
open GlobalSeparation DOAMGaussianUpper DOAMExceptional DOAMPolynomialEscape DOAMClosing

-- The Gaussian product W*conj(W)*Z is the rational integer
-- q=N(W)*(2k).  Its ideal radical norm is <=rad(q)^2.
-- The latter number-field comparison is a separate geometric
-- obligation; this module needs only the already verified Nat laws.
def q (k : Nat) : Nat := N (W k)*(2*k)

theorem norm_factor (k : Nat) :
    N (W k)=13^(2*k)*N (den (gp U (2*k))) := by
  unfold W
  rw [N_mul,N_gp,show N V=13 by decide,Nat.mul_comm]

theorem rad_q_bound (rad : Nat → Nat) (laws : RadicalLaws rad)
    (k : Nat) (hk : 0<k) :
    rad (q k)≤19773*(2*k)*5^(2*k) := by
  let D := N (den (gp U (2*k)))
  have hD : 0<D := by
    have H := (N_den_bounds k).1
    have J : 0<841*5^(2*k) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    omega
  have h13 : 0<(13:Nat)^(2*k) := Nat.pow_pos (by decide)
  have hA : 0<N (W k) := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (N_W_lower k)
  have h := laws.mul_le (N (W k)) (2*k) hA (by omega)
  have h2 : rad (N (W k))≤13*D := by
    rw [norm_factor]
    exact Nat.le_trans (laws.mul_le _ _ h13 hD)
      (Nat.mul_le_mul (laws.thirteen_pow_le _) (laws.self_le _ hD))
  have h3 := Nat.mul_le_mul h2 (laws.self_le (2*k) (by omega))
  have h4 := Nat.mul_le_mul_right (2*k)
    (Nat.mul_le_mul_left 13 (N_den_bounds k).2)
  unfold q
  exact Nat.le_trans h (Nat.le_trans h3 (Nat.le_trans h4 (by
    change 13*(1521*5^(2*k))*(2*k)≤19773*(2*k)*5^(2*k)
    rw [← Nat.mul_assoc 13 1521,show 13*1521=19773 by decide]
    ac_nf
    exact Nat.le_refl _)))

def NormABC (rad : Nat → Nat) (K : Nat) (k : Nat) : Prop :=
  (N (W k))^5≤K*(N (Z k))^5*(rad (q k))^12

theorem norm_abc_index (rad : Nat → Nat) (laws : RadicalLaws rad)
    (k K B : Nat) (hk : 1024≤k) (abc : NormABC rad K k)
    (hK : K≤2^(3*B)) : k<B := by
  have hr := Nat.pow_le_pow_left (rad_q_bound rad laws k (by omega)) 2
  have habc : (N (W k))^5≤K*(N (Z k))^5*((rad (q k))^2)^6 := by
    rw [← Nat.pow_mul]
    exact abc
  exact index_bound k (N (W k)) (N (Z k)) ((rad (q k))^2) K B hk
    (N_W_lower k) (by rw [N_Z]; exact Nat.le_refl _) hr habc hK

theorem close_norm_abc (L B K : Nat)
    (lower : ∀ n : Nat, n<L → hard n≠0)
    (hL : 2048≤L) (hB : 2*B≤L)
    (rad : Nat → Nat) (laws : RadicalLaws rad)
    (abc : ∀ k : Nat, hard (2*k)=0 → NormABC rad K k)
    (hK : K≤2^(3*B)) : ∀ n : Nat, hard n≠0 := by
  intro n hz
  have hn : L≤n := by
    by_cases h : n<L
    · exact False.elim (lower n h hz)
    · omega
  have he := zero_even n hz
  let k := n/2
  have hn2 : n=2*k := by dsimp [k]; omega
  have hk : 1024≤k := by omega
  have hz2 : hard (2*k)=0 := by rw [← hn2]; exact hz
  have H := norm_abc_index rad laws k K B hk (abc k hz2) hK
  omega

-- Prescribing -1 instead of zero absorbs log(2), the normalized
-- discriminant term over Q(i), once the height/contact comparison
-- is proved. In that case the intended multiplier is 1.
theorem close_norm_vojta (L C e : Nat)
    (lower : ∀ n : Nat, n<L → hard n≠0)
    (hL : 2048≤L)
    (rad : Nat → Nat) (laws : RadicalLaws rad)
    (lead : G) (cs : List G) (ha : 0<N lead)
    (hc : ∀ c ∈ cs, N c≤C) (hC : C≤2^e)
    (hdegree : 2*cs.length+e≤L)
    (abc_or_exception : ∀ k : Nat, hard (2*k)=0 →
      NormABC rad 1 k ∨
      add (mul lead (gp (W k) cs.length)) (mul (Z k) (low (W k) (Z k) cs))=⟨0,0⟩) :
    ∀ n : Nat, hard n≠0 := by
  intro n hz
  have hn : L≤n := by
    by_cases h : n<L
    · exact False.elim (lower n h hz)
    · omega
  have he := zero_even n hz
  let k := n/2
  have hn2 : n=2*k := by dsimp [k]; omega
  have hk : 1024≤k := by omega
  have hz2 : hard (2*k)=0 := by rw [← hn2]; exact hz
  rcases abc_or_exception k hz2 with h|h
  · have H := norm_abc_index rad laws k 1 0 hk h (by decide)
    omega
  · have H := orbit_polynomial_bound k (2*cs.length+e) C (by omega)
      lead cs ha hc (degree_coefficient_bound cs.length C e hC) h
    omega

theorem actual_norm_abc (rad : Nat → Nat) (laws : RadicalLaws rad)
    (K : Nat) (abc : ∀ k : Nat, hard (2*k)=0 → NormABC rad K k)
    (hK : K≤2^(3*Bfloor)) : ∀ n : Nat, hard n≠0 :=
  close_norm_abc Lfloor Bfloor K archive_floor floor_large (Nat.le_of_eq double_budget)
    rad laws abc hK

end DOAMNormClosing
#print axioms DOAMNormClosing.rad_q_bound
#print axioms DOAMNormClosing.norm_abc_index
#print axioms DOAMNormClosing.close_norm_abc
#print axioms DOAMNormClosing.close_norm_vojta
#print axioms DOAMNormClosing.actual_norm_abc
