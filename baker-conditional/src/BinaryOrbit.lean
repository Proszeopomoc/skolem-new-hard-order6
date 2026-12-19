import OrbitFormula
namespace BinaryOrbit
open GlobalSeparation DOAMFinitePrefix ZeroPhase OrbitFormula
set_option maxHeartbeats 3000000
def D : Nat → Nat
 | 0 => 4
 | k+1 => D k + D k
theorem large (k : Nat) : k+4 ≤ D k := by
 induction k with
 | zero => decide
 | succ k ih => rw [D]; omega
def digit : Nat → Nat
 | 0 => 0
 | k+1 => (F (D (k+1)) (digit k)).toNat

theorem lift (a : G) (base : ∃ u v : Int,
 (gp a 4).re=1+8*u ∧ (gp a 4).im=8*v) (k : Nat) :
 ∃ u v : Int, (gp a (D k)).re=1+2*(D k:Int)*u ∧ (gp a (D k)).im=2*(D k:Int)*v := by
 induction k with
 | zero => exact base
 | succ k ih =>
   obtain ⟨u,v,hu,hv⟩ := ih
   refine ⟨u+(D k:Int)*(u*u-v*v),v*(1+2*(D k:Int)*u),?_⟩
   rw [D,gp_add]
   simp only [mul,hu,hv,Int.natCast_add]
   constructor <;> grind

theorem ret (a : G) (base : ∃ u v : Int,
 (gp a 4).re=1+8*u ∧ (gp a 4).im=8*v) (k : Nat) :
 fastG (D (k+1)) a (D k)=⟨1,0⟩ := by
 obtain ⟨u,v,hu,hv⟩ := lift a base k
 have h := large k
 have e : (D (k+1):Int)=2*(D k:Int) := by rw [D]; omega
 rw [fastG_correct,e]
 apply geq
 · simp only [modG,hu,Int.add_mul_emod_self_left]
   apply Int.emod_eq_of_lt <;> omega
 · simp only [modG,hv,Int.mul_emod_right]

theorem formula (m n : Nat) :
 ((n:Int)+F m n * (-1))%(m:Int)=hard n%(m:Int) := by
 rw [← mhard_correct]
 simp only [F,fastG_correct,← mgp_correct,mhard,Int.mul_neg_one]
 rw [Int.add_assoc (n:Int) (68*_)]
 simp only [← Int.sub_eq_add_neg]
 rw [Int.sub_emod,Int.emod_emod,← Int.sub_emod,Int.sub_neg]

theorem kernel48 (n : Nat) (hz : hard n=0) : n%48=4 := by
  have H := mhard_correct 48 n
  rw [hz, Int.zero_emod, mhard, reduce 48 _ 48 n (by decide +kernel) (by decide),
      reduce 48 ⟨-4,7⟩ 48 n (by decide +kernel) (by decide), Int.add_assoc] at H
  change ((n:Int)+offset 48 (n%48))%48=0 at H
  have cast : ((n%48:Nat):Int)=(n:Int)%48 := Int.natCast_emod ..
  rw [Int.add_emod, ← cast] at H
  have T : ∀ i : Fin 48, ((i.val:Int)+offset 48 i.val%48)%48=0 → i.val=4 := by decide +kernel
  exact T ⟨n%48,Nat.mod_lt _ (by decide)⟩ H

theorem exact_digits (n : Nat) (hz : hard n=0) (k : Nat) :
 n%D k = digit k := by
 induction k with
 | zero =>
   have h := kernel48 n hz
   exact (Nat.mod_mod_of_dvd n (show 4 ∣ 48 by decide)).symm.trans (by rw [h]; rfl)
 | succ k ih =>
   have h := large (k+1)
   have hp : (1:Int)%(D (k+1):Int)=1 := Int.emod_eq_of_lt (by decide) (by omega)
   have hf : 0 ≤ F (D (k+1)) (digit k) := Int.emod_nonneg _ (by omega)
   rw [digit]
   exact predict n _ _ _ _ hz ih hp
     (ret _ ⟨464,252,by decide⟩ k) (ret _ ⟨-256,462,by decide⟩ k)
     (Int.toNat_of_nonneg hf).symm

def Stops (n : Nat) := ∃ K : Nat, ∀ k ≥ K, digit k=n
theorem iff_stop (n : Nat) : hard n=0 ↔ Stops n := by
 constructor
 · intro hz
   refine ⟨n,fun k hk => ?_⟩
   rw [← exact_digits n hz k]
   have := large k
   exact Nat.mod_eq_of_lt (by omega)
 · rintro ⟨K,h⟩
   let k := K+(hard n).natAbs
   have h0 := h k (by unfold k; omega)
   have h1 := h (k+1) (by unfold k; omega)
   rw [digit,h0] at h1
   have big := large (k+1)
   have hf : 0 ≤ F (D (k+1)) n := Int.emod_nonneg _ (by omega)
   have eq : F (D (k+1)) n=(n:Int) := by omega
   have t := formula (D (k+1)) n
   rw [eq,Int.mul_neg_one,Int.add_right_neg,Int.zero_emod] at t
   have dvd : D (k+1) ∣ (hard n).natAbs :=
     Int.natAbs_dvd_natAbs.mpr (Int.dvd_iff_emod_eq_zero.mpr t.symm)
   by_cases e : (hard n).natAbs=0
   · omega
   have le := Nat.le_of_dvd (by omega : 0<(hard n).natAbs) dvd
   have lower : (hard n).natAbs ≤ k := Nat.le_add_left _ _
   omega
theorem unique (n m : Nat) (hn : hard n=0) (hm : hard m=0) : n=m := by
 obtain ⟨i,hi⟩ := (iff_stop n).mp hn
 obtain ⟨j,hj⟩ := (iff_stop m).mp hm
 exact (hi (i+j) (by omega)).symm.trans (hj (i+j) (by omega))

theorem global_iff :
 (∀ n, hard n ≠ 0) ↔ ∀ K, ∃ k ≥ K, digit (k+1) ≠ digit k := by
 constructor
 · intro h K
   apply Classical.byContradiction
   intro he
   apply h (digit K)
   apply (iff_stop _).mpr
   refine ⟨K,?_⟩
   intro k hk
   induction k with
   | zero => rw [show K=0 by omega]
   | succ k ih =>
     by_cases e : K=k+1
     · rw [e]
     have g : digit (k+1)=digit k := Classical.byContradiction (fun f => he ⟨k,by omega,f⟩)
     exact g.trans (ih (by omega))
 · intro h n hz
   obtain ⟨K,hK⟩ := (iff_stop n).mp hz
   obtain ⟨k,hk,hne⟩ := h K
   exact hne ((hK (k+1) (by omega)).trans (hK k hk).symm)
#print axioms global_iff
#print axioms unique
theorem pause : digit 3=20 ∧ digit 4=20 ∧ digit 5=20 ∧ digit 6=20 ∧ digit 7=20 ∧ digit 8=532 := by native_decide
end BinaryOrbit