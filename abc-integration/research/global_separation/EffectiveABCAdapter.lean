import OAI.NumberTheory.ABC.Effective.Main
import Mathlib.RingTheory.Radical.NatInt
import Mathlib
import HardABCBridge

/-! Adapter for the pinned OpenAI proof. This file must be compiled in
Lean 4.34.1 with the exact Mathlib revision before it is called verified. -/
namespace DOAMEffectiveABC

open GlobalSeparation
open UniqueFactorizationMonoid
abbrev abcRad := OAI.NumberTheory.ABC.radical

private theorem rad_eq (n : Nat) :
    abcRad n = UniqueFactorizationMonoid.radical n := by
  exact (Nat.radical_eq_prod_primeFactors (n := n)).symm

theorem actualRadicalLaws : RadicalLaws abcRad := by
  constructor
  · intro a b hb hab
    simp only [rad_eq]
    exact Nat.le_of_dvd (Nat.radical_pos b)
      (UniqueFactorizationMonoid.radical_dvd_radical hab (Nat.ne_of_gt hb))
  · intro a b ha hb
    simp only [rad_eq]
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos a) (Nat.radical_pos b))
      UniqueFactorizationMonoid.radical_mul_dvd
  · intro a ha
    simp only [rad_eq]
    rw [← pow_two, UniqueFactorizationMonoid.radical_pow a (by decide : (2:Nat) ≠ 0)]
    exact Nat.radical_le_self_iff.mpr (Nat.ne_of_gt ha)
  · intro j
    simp only [rad_eq]
    by_cases hj : j=0
    · simp [hj]
    · rw [UniqueFactorizationMonoid.radical_pow 13 hj]
      exact Nat.radical_le_self_iff.mpr (by decide)
  · intro a ha
    simpa only [rad_eq] using Nat.radical_le_self_iff.mpr (Nat.ne_of_gt ha)

noncomputable def H : Nat :=
  OAI.NumberTheory.ABC.Effective.heightThreshold (1/10 : ℝ)

theorem integerThreshold (a b c : Nat) (ha : 0<a) (hb : 0<b)
    (hadd : a+b=c) (hcop : a.gcd b=1) (hh : 4^H≤c) :
    c^9 < (abcRad (a*b*c))^10 := by
  have hc : 0<(c:ℝ) := by exact_mod_cast (show 0<c by omega)
  have hr : 0<(abcRad (a*b*c):ℝ) := by
    rw [rad_eq]
    exact_mod_cast Nat.radical_pos (a*b*c)
  have hp : (4:ℝ)^H≤(c:ℝ) := by exact_mod_cast hh
  have h4 : 1 ≤ Real.log 4 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    have h2 := Real.log_two_gt_d9
    norm_num at *
    linarith
  have hlog : (H:ℝ)≤Real.log c := by
    calc
      _ ≤ (H:ℝ)*Real.log 4 := by
        simpa using mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg H : (0:ℝ)≤H)
      _ = Real.log ((4:ℝ)^H) := by rw [Real.log_pow]
      _ ≤ _ := Real.log_le_log (by positivity) hp
  have habc := OAI.NumberTheory.ABC.Effective.log_radical_bound
    (1/10 : ℝ) (by norm_num) (by norm_num) a b c ha hb hadd hcop hlog
  by_contra hn
  have hle : (abcRad (a*b*c):ℝ)^10 ≤ (c:ℝ)^9 := by
    exact_mod_cast (Nat.le_of_not_gt hn)
  have hlogs := Real.log_le_log (pow_pos hr _) hle
  rw [Real.log_pow,Real.log_pow] at hlogs
  norm_num at habc hlogs
  linarith

theorem hard_explicit_upper (n : Nat) (hn : max 2048 H≤n) :
    GlobalSeparation.hard n ≠ 0 :=
  hard_upper_from_abc abcRad actualRadicalLaws H integerThreshold n hn

end DOAMEffectiveABC
#print axioms DOAMEffectiveABC.actualRadicalLaws
#print axioms DOAMEffectiveABC.integerThreshold
#print axioms DOAMEffectiveABC.hard_explicit_upper
