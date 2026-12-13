import EffectiveABCOrbitCore
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
namespace GlobalSeparation

def hard (n : Nat) : Int :=
  (n:Int)+68*(gp ⟨8,1⟩ n).re+2*(mul ⟨4,1⟩ (gp ⟨-4,7⟩ n)).re

theorem mul_assoc_g (a b c : G) : mul (mul a b) c = mul a (mul b c) := by
  apply geq <;> simp [mul] <;> grind
theorem mul_shuffle_g (a b c d : G) :
    mul (mul a b) (mul c d) = mul (mul a c) (mul b d) := by
  apply geq <;> simp [mul] <;> grind
theorem gp_product_g (a b : G) (n : Nat) : gp (mul a b) n = mul (gp a n) (gp b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gp,ih]
    exact mul_shuffle_g _ _ _ _
theorem gp_conj_g (a : G) (n : Nat) : gp (conj a) n = conj (gp a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gp,ih]
    apply geq <;> simp [mul,conj] <;> grind
theorem gp_even_B (k : Nat) :
    gp ⟨-4,7⟩ (2*k) = gp ⟨4,-7⟩ (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega]
    simp only [gp,ih]
    apply geq <;> simp [mul] <;> grind
theorem hard_even (k : Nat) :
    hard (2*k) = 2*(k:Int)+2*(mul (den (gp U (2*k))) (gp V (2*k))).re := by
  unfold hard
  rw [gp_even_B k,show (⟨8,1⟩:G)=mul U V by decide,
      show (⟨4,-7⟩:G)=mul U (conj V) by decide,
      gp_product_g,gp_product_g,gp_conj_g]
  simp only [den,mul,add,conj]
  push_cast
  grind

theorem zero_even (n : Nat) (h : hard n=0) : n%2=0 := by
  unfold hard at h
  omega

-- All actual large zeros produce the precise positive primitive ABC triple.
theorem primitive_triple (k w C : Nat) (hk : 0 < k) (hw : 0 < w)
    (hC : k*k+w*w=C) :
    ∃ a b c d : Nat, 0<a ∧ 0<b ∧ a+b=c ∧ a.gcd b=1 ∧
      0<d ∧ d≤k*k ∧ a*d=k*k ∧ b*d=w*w ∧ c*d=C := by
  let d := (k*k).gcd (w*w)
  let a := k*k/d
  let b := w*w/d
  have Hk : 0<k*k := Nat.mul_pos hk hk
  have Hw : 0<w*w := Nat.mul_pos hw hw
  have ha : 0<a := Nat.div_gcd_pos_of_pos_left _ Hk
  have hb : 0<b := Nat.div_gcd_pos_of_pos_right _ Hw
  have hd : 0<d := by dsimp [d]; exact Nat.gcd_pos_of_pos_left _ Hk
  have hda : a*d=k*k := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hdb : b*d=w*w := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hcop : a.gcd b=1 := Nat.gcd_div_gcd_div_gcd_of_pos_left Hk
  have hdle : d≤k*k := Nat.gcd_le_left _ Hk
  refine ⟨a,b,a+b,d,ha,hb,rfl,hcop,hd,hdle,hda,hdb,?_⟩
  rw [Nat.add_mul,hda,hdb,hC]

end GlobalSeparation
#print axioms GlobalSeparation.hard_even
#print axioms GlobalSeparation.zero_even
#print axioms GlobalSeparation.primitive_triple

namespace GlobalSeparation

theorem nat_lt_pow65 (k : Nat) : k < 65^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have H := Nat.pow_pos (a:=65) (n:=k) (by decide)
    rw [Nat.pow_succ]
    omega

-- No assumptions on the imaginary coordinate are needed.
theorem norm_bounds_at_zero (k : Nat) (hk : 1024 ≤ k)
    (hz : hard (2*k)=0) :
    ∃ w N C : Nat, 0<w ∧
      k*k+w*w=C ∧ C=13^(2*k)*N ∧
      841*5^(2*k)≤N ∧ N≤1521*5^(2*k) ∧
      841*65^(2*k)≤C ∧ C≤1521*65^(2*k) ∧
      w≤39*65^k := by
  let a := gp U (2*k)
  let b := gp V (2*k)
  let v := mul (den a) b
  have hx : v.re = -(k:Int) := by
    have H := hard_even k
    rw [hz] at H
    change 0=2*(k:Int)+2*v.re at H
    omega
  have hnormA : norm a=(5:Int)^(2*k) := by
    dsimp [a]; rw [norm_gp]; rfl
  have hnormB : norm b=(13:Int)^(2*k) := by
    dsimp [b]; rw [norm_gp]; rfl
  have hlow := norm_den_lower a
  have hupp := norm_den_upper a
  rw [hnormA] at hlow hupp
  let N := (norm (den a)).natAbs
  have hN0 : 0≤norm (den a) := by
    have H := sq_nonneg (den a).re
    have J := sq_nonneg (den a).im
    simp [norm]
    omega
  have hN : (N:Int)=norm (den a) := Int.natAbs_of_nonneg hN0
  have hNlo : 841*5^(2*k)≤N := by
    have H : ((841*5^(2*k):Nat):Int)≤(N:Int) := by
      push_cast
      rw [hN]
      exact hlow
    omega
  have hNhi : N≤1521*5^(2*k) := by
    have H : (N:Int)≤((1521*5^(2*k):Nat):Int) := by
      push_cast
      rw [hN]
      exact hupp
    omega
  let w := v.im.natAbs
  let C := k*k+w*w
  have hC : C=13^(2*k)*N := by
    have H : (C:Int)=((13^(2*k)*N:Nat):Int) := by
      dsimp [C,w]
      push_cast
      rw [Int.natAbs_mul_self',hN]
      have E := zero_norm_equation a b (k:Int) hx
      rw [hnormB] at E
      grind
    omega
  have hClo : 841*65^(2*k)≤C := by
    rw [hC, show (65:Nat)=13*5 by decide,Nat.mul_pow]
    have H := Nat.mul_le_mul_left (13^(2*k)) hNlo
    grind
  have hChi : C≤1521*65^(2*k) := by
    rw [hC, show (65:Nat)=13*5 by decide,Nat.mul_pow]
    have H := Nat.mul_le_mul_left (13^(2*k)) hNhi
    grind
  have hsq : 65^(2*k)=(65^k)*(65^k) := by
    rw [show 2*k=k+k by omega,Nat.pow_add]
  have hkbound := nat_lt_pow65 k
  have hw : 0<w := by
    by_cases E : w=0
    · have HC : C=k*k := by dsimp [C]; rw [E]; simp
      rw [HC,hsq] at hClo
      have H := Nat.mul_lt_mul_of_pos_right hkbound (show 0<k by omega)
      have J := Nat.mul_le_mul_left (65^k) (show k≤65^k by omega)
      grind
    · omega
  have hwb : w≤39*65^k := by
    rw [hsq] at hChi
    change k*k+w*w≤1521*(65^k*65^k) at hChi
    by_cases H : w≤39*65^k
    · exact H
    · have HH : 39*65^k<w := by omega
      have E := Nat.mul_lt_mul_of_pos_right HH hw
      have J := Nat.mul_le_mul_left (39*65^k) (show 39*65^k≤w by omega)
      grind
  exact ⟨w,N,C,hw,rfl,hC,hNlo,hNhi,hClo,hChi,hwb⟩

end GlobalSeparation
#print axioms GlobalSeparation.norm_bounds_at_zero

namespace GlobalSeparation

theorem nat_lt_pow2 (k : Nat) : k < 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have H := Nat.pow_pos (a:=2) (n:=k) (by decide)
    rw [Nat.pow_succ]
    omega

-- Exact integer replacement for the logarithmic height comparison.
theorem height_at_zero (k c : Nat) (h : 65^(2*k)≤c*k^2) :
    4^(2*k)≤c := by
  by_cases hk : k=0
  · subst k
    simp at h
  · have K : k^2 ≤ (2^k)^2 := Nat.pow_le_pow_left (by have := nat_lt_pow2 k; omega) 2
    have H : 4^(2*k)*k^2 ≤ 65^(2*k) := by
      calc
        _ ≤ 4^(2*k)*(2^k)^2 := Nat.mul_le_mul_left _ K
        _ = 8^(2*k) := by rw [← Nat.pow_mul, Nat.mul_comm k 2, ← Nat.mul_pow]
        _ ≤ _ := Nat.pow_le_pow_left (by decide) _
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans H h) (Nat.pow_pos (by omega))

theorem radical_gap_bridge (k c R : Nat) (hk : 1024≤k)
    (hc : 65^(2*k)≤c*k^2)
    (hR : R≤771147*k*65^k*5^(2*k)) :
    R^10 < c^9 := by
  have P : R^10*k^18 ≤
      (771147^10*k^28*(5^20)^k)*(65^k)^10 := by
    have H := Nat.mul_le_mul_right (k^18) (Nat.pow_le_pow_left hR 10)
    rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow] at H
    have E : ((5:Nat)^(2*k))^10 = (5^20)^k := by
      rw [← Nat.pow_mul,← Nat.pow_mul]
      congr 1
      omega
    rw [E] at H
    have J : k^10*k^18=k^28 := by rw [← Nat.pow_add]
    calc
      _ ≤ _ := H
      _ = _ := by grind
  have G := Nat.mul_lt_mul_of_pos_right (effective_radical_gap k hk)
      (Nat.pow_pos (Nat.pow_pos (by decide : 0<(65:Nat))) : 0<(65^k)^10)
  have E : (65^8)^k*(65^k)^10=(65^(2*k))^9 := by
    rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_mul]
    congr 1
    omega
  rw [E] at G
  have C := Nat.pow_le_pow_left hc 9
  rw [Nat.mul_pow] at C
  have F : (k^2)^9=k^18 := by rw [← Nat.pow_mul]
  rw [F] at C
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt P G) C)

end GlobalSeparation
#print axioms GlobalSeparation.height_at_zero
#print axioms GlobalSeparation.radical_gap_bridge

namespace GlobalSeparation

-- A small interface to the ordinary natural-number radical. These are
-- explicit hypotheses, not declared axioms. The Mathlib adapter must
-- instantiate every field with the actual radical.
structure RadicalLaws (rad : Nat → Nat) : Prop where
  dvd_le : ∀ a b : Nat, 0<b → a ∣ b → rad a ≤ rad b
  mul_le : ∀ a b : Nat, 0<a → 0<b → rad (a*b) ≤ rad a*rad b
  square_le : ∀ a : Nat, 0<a → rad (a*a)≤a
  thirteen_pow_le : ∀ j : Nat, rad (13^j)≤13
  self_le : ∀ a : Nat, 0<a → rad a≤a

theorem hard_zero_primitive_radical
    (rad : Nat → Nat) (laws : RadicalLaws rad)
    (k : Nat) (hk : 1024≤k) (hz : hard (2*k)=0) :
    ∃ a b c : Nat, 0<a ∧ 0<b ∧ a+b=c ∧ a.gcd b=1 ∧
      4^(2*k)≤c ∧ (rad (a*b*c))^10<c^9 := by
  obtain ⟨w,N,C,hw,hC,hCN,hNlo,hNhi,hClo,hChi,hwb⟩ :=
    norm_bounds_at_zero k hk hz
  obtain ⟨a,b,c,d,ha,hb,hab,hcop,hd,hdle,hda,hdb,hdc⟩ :=
    primitive_triple k w C (by omega) hw hC
  have hc : 0<c := by omega
  have hN : 0<N := by
    have H := Nat.pow_pos (a:=5) (n:=2*k) (by decide)
    omega
  have hCpos : 0<C := by
    have H := Nat.pow_pos (a:=13) (n:=2*k) (by decide)
    rw [hCN]
    exact Nat.mul_pos H hN
  have Hheight : 65^(2*k)≤c*k^2 := by
    have H := Nat.mul_le_mul_left c hdle
    rw [hdc] at H
    have I : 65^(2*k)≤841*65^(2*k) := by omega
    simpa [Nat.pow_succ] using (Nat.le_trans I (Nat.le_trans hClo H))
  have hdvd : a*b*c ∣ (k*k)*(w*w)*C := by
    refine ⟨d*d*d,?_⟩
    rw [← hda,← hdb,← hdc]
    grind
  have Hkw : 0<k*k := Nat.mul_pos (by omega) (by omega)
  have Hww : 0<w*w := Nat.mul_pos hw hw
  have HradC : rad C ≤ 13*N := by
    rw [hCN]
    have H := laws.mul_le (13^(2*k)) N (Nat.pow_pos (by decide)) hN
    exact Nat.le_trans H (Nat.mul_le_mul (laws.thirteen_pow_le _) (laws.self_le N hN))
  have Hrad : rad (a*b*c) ≤ 771147*k*65^k*5^(2*k) := by
    calc
      _ ≤ rad ((k*k)*(w*w)*C) := laws.dvd_le _ _ (Nat.mul_pos (Nat.mul_pos Hkw Hww) hCpos) hdvd
      _ ≤ rad ((k*k)*(w*w))*rad C := laws.mul_le _ _ (Nat.mul_pos Hkw Hww) hCpos
      _ ≤ (rad (k*k)*rad (w*w))*rad C :=
        Nat.mul_le_mul_right _ (laws.mul_le _ _ Hkw Hww)
      _ ≤ (k*w)*(13*N) :=
        Nat.mul_le_mul (Nat.mul_le_mul (laws.square_le k (by omega)) (laws.square_le w hw)) HradC
      _ ≤ (k*(39*65^k))*(13*(1521*5^(2*k))) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hwb) (Nat.mul_le_mul_left _ hNhi)
      _ = _ := by grind
  exact ⟨a,b,c,ha,hb,hab,hcop,height_at_zero k c Hheight,
    radical_gap_bridge k c (rad (a*b*c)) hk Hheight Hrad⟩

-- The only remaining external assumption is the integer form of
-- EffectiveABC, plus the elementary RadicalLaws interface.
theorem hard_upper_from_abc
    (rad : Nat → Nat) (laws : RadicalLaws rad) (H : Nat)
    (abc : ∀ a b c : Nat, 0<a → 0<b → a+b=c → a.gcd b=1 →
      4^H≤c → c^9<(rad (a*b*c))^10)
    (n : Nat) (hn : max 2048 H≤n) : hard n ≠ 0 := by
  intro hz
  have he := zero_even n hz
  let k := n/2
  have hn2 : n=2*k := by dsimp [k]; omega
  have hk : 1024≤k := by omega
  have hz2 : hard (2*k)=0 := by rw [← hn2]; exact hz
  obtain ⟨a,b,c,ha,hb,hab,hcop,hheight,hgap⟩ :=
    hard_zero_primitive_radical rad laws k hk hz2
  have Hle : H≤2*k := by omega
  have hp : 4^H≤4^(2*k) := by
    obtain ⟨j,hj⟩ : ∃ j : Nat, 2*k=H+j := ⟨2*k-H,by omega⟩
    rw [hj,Nat.pow_add]
    have J : 1≤4^j := Nat.one_le_pow _ _ (by decide)
    simpa using Nat.mul_le_mul_left (4^H) J
  exact (Nat.not_lt_of_ge (Nat.le_of_lt (abc a b c ha hb hab hcop (Nat.le_trans hp hheight)))) hgap

end GlobalSeparation
#print axioms GlobalSeparation.hard_zero_primitive_radical
#print axioms GlobalSeparation.hard_upper_from_abc

namespace GlobalSeparation

theorem hard_initial :
    [hard 0,hard 1,hard 2,hard 3,hard 4,hard 5] =
    [76,499,4134,37393,228720,1799543] := by decide

theorem hard_recurrence (n : Nat) :
    hard (n+6) = 10*hard (n+5)-19*hard (n+4)+532*hard (n+3)
      -5267*hard (n+2)+8970*hard (n+1)-4225*hard n := by
  simp only [hard,gp,mul]
  push_cast
  grind

end GlobalSeparation
#print axioms GlobalSeparation.hard_initial
#print axioms GlobalSeparation.hard_recurrence
