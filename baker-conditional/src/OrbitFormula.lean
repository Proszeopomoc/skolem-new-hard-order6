import ZeroPhase
namespace OrbitFormula
open GlobalSeparation DOAMFinitePrefix ZeroPhase
set_option maxHeartbeats 3000000
theorem gp_add (a : G) (m n : Nat) : gp a (m+n)=mul (gp a m) (gp a n) := by
 induction n with
 | zero => apply geq <;> simp [gp,mul]
 | succ n ih =>
   rw [Nat.add_succ,gp,ih,gp]
   apply geq <;> simp [mul] <;> grind
theorem mul_comm_g (a b : G) : mul a b=mul b a := by
  apply geq <;> simp [mul] <;> grind

theorem mod_mul_both (p : Int) (a b : G) :
    modG p (mul (modG p a) (modG p b))=modG p (mul a b) := by
  rw [modG_mul,mul_comm_g a (modG p b),modG_mul,mul_comm_g b a]

-- Logarithmic depth in the index, rather than forming the full
-- Gaussian powers. The result remains exact modulo p.
def fastG (p : Int) (a : G) (n : Nat) : G :=
  if n=0 then modG p ⟨1,0⟩
  else
    let x := fastG p a (n/2)
    let y := modG p (mul x x)
    if n%2=0 then y else modG p (mul y a)
termination_by n
decreasing_by omega

theorem fastG_correct (p : Int) (a : G) (n : Nat) :
    fastG p a n=modG p (gp a n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [fastG]
    by_cases hz : n=0
    · subst n
      simp [gp]
    · rw [ite_eq_right hz]
      have hlt : n/2<n := by omega
      rw [ih (n/2) hlt]
      dsimp only
      rw [mod_mul_both,← gp_add]
      by_cases he : n%2=0
      · rw [ite_eq_left he,show n/2+n/2=n by omega]
      · rw [ite_eq_right he,modG_mul]
        change modG p (gp a (n/2+n/2+1))=modG p (gp a n)
        rw [show n/2+n/2+1=n by omega]
theorem eqdiv (n r m : Nat) :
 n%m=r%m ↔ m ∣ ((n:Int)-r).natAbs := by
 rw [← Int.ofNat_inj, Int.natCast_emod, Int.natCast_emod,
   Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero,
   ← Int.natAbs_dvd_natAbs]
 rfl
theorem merge (n a b x y m r : Nat) (ha : n%a=x) (hb : n%b=y)
 (hm : Nat.lcm a b=m) (hx : r%a=x) (hy : r%b=y) (hr : r<m) : n%m=r := by
 have h := Nat.lcm_dvd ((eqdiv n r a).mp (ha.trans hx.symm))
   ((eqdiv n r b).mp (hb.trans hy.symm))
 rw [hm] at h
 exact ((eqdiv n r m).mpr h).trans (Nat.mod_eq_of_lt hr)
def F (p x : Nat) : Int :=
 (-(68*(fastG p ⟨8,1⟩ x).re+2*(mul ⟨4,1⟩ (fastG p ⟨-4,7⟩ x)).re))%(p:Int)
theorem predict (n p L x r : Nat) (hz : hard n=0) (hx : n%L=x)
 (hp : (1:Int)%(p:Int)=1)
 (ha : fastG p ⟨8,1⟩ L=⟨1,0⟩) (hb : fastG p ⟨-4,7⟩ L=⟨1,0⟩)
 (hf : F p x = (r:Int)) : n%p=r := by
 simp only [F,fastG_correct,← mgp_correct] at ha hb hf
 have H := force n hz p L x (offset p x) hp hx ha hb rfl
 apply Int.ofNat_inj.mp
 rw [Int.natCast_emod,← hf]
 apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
 rw [Int.sub_neg]
 exact H
theorem direct (n : Nat) (hz : hard n=0) :
 n%1002856=978420 ∧ n%1002857=80108 := by
 have h240 := (zero_phase n hz).1
 have h65 := base65 n hz (base48 n hz)
 have h13 : n%13=6 := (Nat.mod_mod_of_dvd n (show 13 ∣ 65 by decide)).symm.trans (by rw [h65])
 have h8 : n%8=4 := (Nat.mod_mod_of_dvd n (show 8 ∣ 240 by decide)).symm.trans (by rw [h240])
 have h16 : n%16=4 := (Nat.mod_mod_of_dvd n (show 16 ∣ 240 by decide)).symm.trans (by rw [h240])
 have h24 : n%24=4 := (Nat.mod_mod_of_dvd n (show 24 ∣ 240 by decide)).symm.trans (by rw [h240])
 have h120 : n%120=4 := (Nat.mod_mod_of_dvd n (show 120 ∣ 240 by decide)).symm.trans (by rw [h240])
 have h32 := predict n 32 16 4 20 hz h16 (by decide) (by native_decide) (by native_decide) (by native_decide)
 have h9 := predict n 9 24 4 1 hz h24 (by decide) (by native_decide) (by native_decide) (by native_decide)
 have h11 := predict n 11 120 4 7 hz h120 (by decide) (by native_decide) (by native_decide) (by native_decide)
 have h17 := predict n 17 16 4 2 hz h16 (by decide) (by native_decide) (by native_decide) (by native_decide)
 have h480 := merge n 240 32 _ _ 480 244 h240 h32 (by decide) (by decide) (by decide) (by decide)
 have h1440 := merge n 480 9 _ _ 1440 244 h480 h9 (by decide) (by decide) (by decide) (by decide)
 have h18720 := merge n 1440 13 _ _ 18720 14644 h1440 h13 (by decide) (by decide) (by decide) (by decide)
 have h205920 := merge n 18720 11 _ _ 205920 183124 h18720 h11 (by decide) (by decide) (by decide) (by decide)
 have h3500640 := merge n 205920 17 _ _ 3500640 3271924 h205920 h17 (by decide) (by decide) (by decide) (by decide)
 have h4488 : n%4488=172 := (Nat.mod_mod_of_dvd n (show 4488 ∣ 3500640 by decide)).symm.trans (by rw [h3500640])
 have h67 := predict n 67 4488 172 19 hz h4488 (by decide) (by native_decide) (by native_decide) (by native_decide)
 have h1871 := predict n 1871 3500640 3271924 1758 hz h3500640 (by decide) (by native_decide) (by native_decide) (by native_decide)
 have h536 := merge n 8 67 _ _ 536 220 h8 h67 (by decide) (by decide) (by decide) (by decide)
 have h1002856 := merge n 536 1871 _ _ 1002856 978420 h536 h1871 (by decide) (by decide) (by decide) (by decide)
 have h1002857 := predict n 1002857 1002856 978420 80108 hz h1002856 (by decide) (by native_decide) (by native_decide) (by native_decide)
 exact ⟨h1002856,h1002857⟩
theorem excluded (w : Nat) (hz : hard (4+240*w)=0) : ¬ 1002857 ∣ w := by
 rintro ⟨k,hk⟩
 have h := (direct _ hz).2
 rw [hk, show 240*(1002857*k)=1002857*(240*k) by omega,Nat.add_mul_mod_self_left] at h
 contradiction
#print axioms direct
#print axioms excluded
end OrbitFormula