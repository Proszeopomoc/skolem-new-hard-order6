import Std

namespace GlobalSeparation

structure G where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def add (a b : G) : G := ⟨a.re+b.re,a.im+b.im⟩
def mul (a b : G) : G := ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩
theorem geq (a b : G) (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by cases a; cases b; simp_all
def gp (a : G) : Nat → G
  | 0 => ⟨1,0⟩
  | n+1 => mul (gp a n) a
def hard (n : Nat) : Int :=
  (n:Int)+68*(gp ⟨8,1⟩ n).re+2*(mul ⟨4,1⟩ (gp ⟨-4,7⟩ n)).re
end GlobalSeparation
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
namespace DOAMFinitePrefix
open GlobalSeparation

def modG (p : Int) (z : G) : G := ⟨z.re%p,z.im%p⟩
def mgp (p : Int) (a : G) : Nat → G
  | 0 => modG p ⟨1,0⟩
  | n+1 => modG p (mul (mgp p a n) a)

theorem mod_add (p x y : Int) :
    (x%p+y%p)%p=(x+y)%p := (Int.add_emod x y p).symm
theorem mod_sub (p x y : Int) :
    (x%p-y%p)%p=(x-y)%p := (Int.sub_emod x y p).symm
theorem mod_mul (p x y : Int) :
    (x%p*(y%p))%p=(x*y)%p := (Int.mul_emod x y p).symm
theorem mod_mul_l (p x y : Int) :
    (x%p*y)%p=(x*y)%p := by
  calc
    _ = ((x%p)%p*(y%p))%p := Int.mul_emod _ _ _
    _ = _ := by rw [Int.emod_emod,mod_mul]

theorem modG_mul (p : Int) (a b : G) :
    modG p (mul (modG p a) b)=modG p (mul a b) := by
  apply geq
  · simp only [modG,mul]
    rw [Int.sub_emod,mod_mul_l,mod_mul_l,← Int.sub_emod]
  · simp only [modG,mul]
    rw [Int.add_emod,mod_mul_l,mod_mul_l,← Int.add_emod]

theorem mgp_correct (p : Int) (a : G) (n : Nat) :
    mgp p a n=modG p (gp a n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mgp,ih,gp,modG_mul]

def mhard (p : Int) (n : Nat) : Int :=
  ((n:Int)+68*(mgp p ⟨8,1⟩ n).re+2*(mul ⟨4,1⟩ (mgp p ⟨-4,7⟩ n)).re)%p

theorem mhard_correct (p : Int) (n : Nat) : mhard p n=hard n%p := by
  simp only [mhard,mgp_correct,modG,hard,mul]
  let a := (gp ⟨8,1⟩ n).re
  let b := (gp ⟨-4,7⟩ n).re
  let c := (gp ⟨-4,7⟩ n).im
  change ((n:Int)+68*(a%p)+2*(4*(b%p)-1*(c%p)))%p =
    ((n:Int)+68*a+2*(4*b-1*c))%p
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  refine ⟨-68*(a/p)-8*(b/p)+2*(c/p),?_⟩
  have ha := Int.emod_add_mul_ediv a p
  have hb := Int.emod_add_mul_ediv b p
  have hc := Int.emod_add_mul_ediv c p
  grind
end DOAMFinitePrefix
namespace ZeroPhase
open GlobalSeparation DOAMFinitePrefix
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem shift (p : Int) (a : G) (x L : Nat)
    (h : mgp p a (x+L)=mgp p a x) (k : Nat) :
    mgp p a (x+L*k)=mgp p a x := by
  have move (t : Nat) : mgp p a (x+L+t)=mgp p a (x+t) := by
    induction t with
    | zero => exact h
    | succ t ih => rw [Nat.add_succ, Nat.add_succ x t, mgp, mgp, ih]
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Nat.add_comm (L*k), ← Nat.add_assoc, move, ih]

theorem reduce (p : Int) (a : G) (L n : Nat)
    (h : mgp p a L = ⟨1,0⟩) (hp : (1:Int)%p=1) : mgp p a n = mgp p a (n%L) := by
  have h0 : mgp p a (0+L)=mgp p a 0 := by simp [h, mgp, modG, hp]
  have move (t : Nat) : mgp p a (t+L)=mgp p a t := by
    induction t with
    | zero => exact h0
    | succ t ih => rw [Nat.succ_add, mgp, mgp, ih]
  simpa only [Nat.mod_add_div] using shift p a (n%L) L (move _) (n/L)
def offset (p : Int) (x : Nat) : Int :=
  68*(mgp p ⟨8,1⟩ x).re+2*(mul ⟨4,1⟩ (mgp p ⟨-4,7⟩ x)).re

theorem force (n : Nat) (hz : hard n=0) (p : Int) (L x : Nat) (c : Int)
    (hp : (1:Int)%p=1) (hx : n%L=x) (ha : mgp p ⟨8,1⟩ L = ⟨1,0⟩)
    (hb : mgp p ⟨-4,7⟩ L = ⟨1,0⟩) (hc : offset p x = c) :
    ((n:Int)+c)%p=0 := by
  have h := mhard_correct p n
  rw [hz, Int.zero_emod, mhard, reduce p _ L n ha hp, reduce p _ L n hb hp, hx, Int.add_assoc] at h
  rw [← hc]
  exact h

theorem fromOffset (n p c r : Nat) (hp : 0<p)
 (h : ((n:Int)+(c:Int))%(p:Int)=0)
 (t : ∀ i : Fin p, (i.val+c)%p=0 → i.val=r) : n%p=r := by
  apply t ⟨n%p,Nat.mod_lt _ hp⟩
  change (n%p+c)%p=0
  rw [Nat.mod_add_mod]
  have e : ((↑((n+c)%p)):Int)=0 := by
    rw [Int.natCast_emod, Int.natCast_add]
    exact h
  omega

theorem joinRes (n a b x y m r : Nat) (ha : n%a=x) (hb : n%b=y)
 (da : a ∣ m) (db : b ∣ m) (hm : 0<m)
 (t : ∀ i : Fin m, i.val%a=x → i.val%b=y → i.val=r) : n%m=r :=
 t ⟨n%m,Nat.mod_lt _ hm⟩ ((Nat.mod_mod_of_dvd n da).trans ha)
   ((Nat.mod_mod_of_dvd n db).trans hb)

theorem residues (n : Nat) (hz : hard n=0) (a : n%48=4) (b : n%65=19) :
    n%240=4 ∧ n%7=2 ∧ n%107=73 := by
  have h8 : n%8=4 := (Nat.mod_mod_of_dvd n (show 8 ∣ 48 by decide)).symm.trans (by rw [a])
  have h24 : n%24=4 := (Nat.mod_mod_of_dvd n (show 24 ∣ 48 by decide)).symm.trans (by rw [a])
  have h4 : n%4=0 := (Nat.mod_mod_of_dvd n (show 4 ∣ 48 by decide)).symm.trans (by rw [a])
  have h5 : n%5=4 := (Nat.mod_mod_of_dvd n (show 5 ∣ 65 by decide)).symm.trans (by rw [b])
  have h13 : n%13=6 := (Nat.mod_mod_of_dvd n (show 13 ∣ 65 by decide)).symm.trans (by rw [b])
  have h52 : n%52=32 := joinRes n _ _ _ _ _ _ h4 h13 (by decide) (by decide) (by decide) (by native_decide)
  have h240 : n%240=4 := joinRes n _ _ _ _ _ _ a h5 (by decide) (by decide) (by decide) (by native_decide)
  have r7 : n%7=2 := by
    have H := force n hz 7 48 4 236 (by decide) a
      (by native_decide) (by native_decide) (by native_decide)
    exact fromOffset n 7 236 _ (by decide) H (by native_decide)
  have r9 : n%9=1 := by
    have H := force n hz 9 24 4 368 (by decide) h24
      (by native_decide) (by native_decide) (by native_decide)
    exact fromOffset n 9 368 _ (by decide) H (by native_decide)
  have h72 : n%72=28 := joinRes n _ _ _ _ _ _ h8 r9 (by decide) (by decide) (by decide) (by native_decide)
  have r27 : n%27=10 := by
    have H := force n hz 27 72 28 1664 (by decide) h72
      (by native_decide) (by native_decide) (by native_decide)
    exact fromOffset n 27 1664 _ (by decide) H (by native_decide)
  have r53 : n%53=52 := by
    have H := force n hz 53 52 32 1962 (by decide) h52
      (by native_decide) (by native_decide) (by native_decide)
    exact fromOffset n 53 1962 _ (by decide) H (by native_decide)
  have h11448 : n%11448=5140 := by
    have T : ∀ i : Fin 11448, i.val%8=4 → i.val%27=10 → i.val%53=52 → i.val=5140 := by native_decide
    apply T ⟨n%11448,Nat.mod_lt _ (by decide)⟩
    · exact (Nat.mod_mod_of_dvd n (show 8 ∣ 11448 by decide)).trans h8
    · exact (Nat.mod_mod_of_dvd n (show 27 ∣ 11448 by decide)).trans r27
    · exact (Nat.mod_mod_of_dvd n (show 53 ∣ 11448 by decide)).trans r53
  have r107 : n%107=73 := by
    have H := force n hz 107 11448 5140 3458 (by decide) h11448
      (by native_decide) (by native_decide) (by native_decide)
    exact fromOffset n 107 3458 _ (by decide) H (by native_decide)
  exact ⟨h240,r7,r107⟩
theorem base48 (n : Nat) (hz : hard n=0) : n%48=4 := by
  have H := mhard_correct 48 n
  rw [hz, Int.zero_emod, mhard, reduce 48 _ 48 n (by native_decide) (by decide),
      reduce 48 ⟨-4,7⟩ 48 n (by native_decide) (by decide), Int.add_assoc] at H
  change ((n:Int)+offset 48 (n%48))%48=0 at H
  have cast : ((n%48:Nat):Int)=(n:Int)%48 := Int.natCast_emod ..
  rw [Int.add_emod, ← cast] at H
  have T : ∀ i : Fin 48, ((i.val:Int)+offset 48 i.val%48)%48=0 → i.val=4 := by native_decide
  exact T ⟨n%48,Nat.mod_lt _ (by decide)⟩ H

theorem base65 (n : Nat) (hz : hard n=0) (a : n%48=4) : n%65=19 := by
  have eq : n=4+48*(n/48) := by rw [← a]; exact (Nat.mod_add_div n 48).symm
  have H := mhard_correct 65 n
  rw [hz, Int.zero_emod, mhard] at H
  have red (z : G) (h : mgp 65 z (4+48)=mgp 65 z 4) : mgp 65 z n=mgp 65 z 4 :=
    (congrArg (mgp 65 z) eq).trans (shift 65 z 4 48 h _)
  rw [red ⟨8,1⟩ (by native_decide),red ⟨-4,7⟩ (by native_decide),Int.add_assoc] at H
  change ((n:Int)+offset 65 4)%65=0 at H
  exact fromOffset n 65 (offset 65 4).toNat 19 (by decide)
    (by rw [Int.toNat_of_nonneg (by native_decide : 0 ≤ offset 65 4)]; exact H) (by native_decide)

theorem zero_phase (n : Nat) (hz : hard n=0) :
    n%240=4 ∧ n%7=2 ∧ n%107=73 :=
  residues n hz (base48 n hz) (base65 n hz (base48 n hz))
#print axioms zero_phase
end ZeroPhase