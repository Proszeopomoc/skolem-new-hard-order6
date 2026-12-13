import LiftingCore
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
namespace DOAMPrimeLift
open DOAMLift

def readout (a b : G) (c d e f : Int) (n : Nat) : Int :=
  (n:Int)+c*(gp a n).re+d*(gp a n).im+e*(gp b n).re+f*(gp b n).im

theorem lifted_seed (p L v : Nat) (hp : 0<p) (a : G)
    (seed : Cong ((p:Int)^(v+1)) (gp a L) one) (j : Nat) :
    Cong ((p:Int)^(v+j+1)) (gp a (L*p^j)) one := by
  induction j with
  | zero => simpa using seed
  | succ j ih =>
    have H := raise_cong p hp ((p:Int)^(v+j+1)) ((p:Int)^(v+j))
      (by rw [Int.pow_succ]; grind) _ _ ih
    rw [gp_one,← gp_multiple] at H
    have E : L*p^j*p=L*p^(j+1) := by rw [Nat.pow_succ]; ac_rfl
    rw [E] at H
    have E2 : (p:Int)*p^(v+j+1)=p^(v+(j+1)+1) := by
      rw [show v+(j+1)+1=(v+j+1)+1 by omega,Int.pow_succ]
      grind
    rw [E2] at H
    exact H

theorem shifted_seed (p L v : Nat) (hp : 0<p) (a : G)
    (seed : Cong ((p:Int)^(v+1)) (gp a L) one) (j t : Nat) :
    Cong ((p:Int)^(v+j+1)) (gp a (L*p^j*t)) one := by
  have H := cong_pow _ _ _ (lifted_seed p L v hp a seed j) t
  rw [← gp_multiple,gp_one] at H
  exact H

theorem shift_readout (a b : G) (c d e f M : Int) (n h : Nat)
    (ha : Cong M (gp a h) one) (hb : Cong M (gp b h) one) :
    M ∣ readout a b c d e f (n+h)-readout a b c d e f n-(h:Int) := by
  have H1 := cong_mul M (gp a n) (gp a n) (gp a h) one (cong_refl _ _) ha
  have H2 := cong_mul M (gp b n) (gp b n) (gp b h) one (cong_refl _ _) hb
  rw [← gp_add,mul_one] at H1 H2
  obtain ⟨x,y,hx,hy⟩ := H1
  obtain ⟨z,w,hz,hw⟩ := H2
  refine ⟨c*x+d*y+e*z+f*w,?_⟩
  unfold readout
  push_cast
  grind

-- This is the general valuation argument behind all five prime-power
-- checks. Only the initial orbital seed and coprimality are needed.
theorem unique_digits (p L v l : Nat) (hp : 0<p) (hL : L=p^v*l)
    (hl : Nat.Coprime p l) (a b : G) (c d e f : Int)
    (sa : Cong ((p:Int)^(v+1)) (gp a L) one)
    (sb : Cong ((p:Int)^(v+1)) (gp b L) one)
    (n t j : Nat)
    (hval : (p:Int)^(v+j) ∣ readout a b c d e f (n+L*t)-readout a b c d e f n) :
    p^j ∣ t := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hval0 : (p:Int)^(v+j) ∣ readout a b c d e f (n+L*t)-readout a b c d e f n := by
      obtain ⟨q,hq⟩ := hval
      rw [show v+(j+1)=v+j+1 by omega,Int.pow_succ] at hq
      exact ⟨(p:Int)*q,by grind⟩
    obtain ⟨s,hs⟩ := ih hval0
    have A := shifted_seed p L v hp a sa j s
    have B := shifted_seed p L v hp b sb j s
    have he : L*t=L*p^j*s := by rw [hs]; ac_rfl
    rw [← he] at A B
    obtain ⟨x,hx⟩ := shift_readout a b c d e f ((p:Int)^(v+j+1)) n (L*t) A B
    obtain ⟨y,hy⟩ := hval
    rw [show v+(j+1)=v+j+1 by omega] at hy
    have hv : (p:Int)^(v+j+1) ∣ ((L*t:Nat):Int) := ⟨y-x,by grind⟩
    have ht : p^(v+j+1) ∣ L*t := by
      apply Int.ofNat_dvd.mp
      simpa only [Int.natCast_pow] using hv
    have eq1 : L*t=p^(v+j)*(l*s) := by
      rw [hL,hs,Nat.pow_add]
      ac_rfl
    rw [eq1,Nat.pow_succ] at ht
    have hls : p ∣ l*s :=
      Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp) ht
    obtain ⟨u,hu⟩ := hl.dvd_of_dvd_mul_left hls
    refine ⟨u,?_⟩
    rw [hs,hu,Nat.pow_succ]
    ac_rfl

theorem unique_shift (p L v l : Nat) (hp : 0<p) (hL : L=p^v*l)
    (hl : Nat.Coprime p l) (a b : G) (c d e f : Int)
    (sa : Cong ((p:Int)^(v+1)) (gp a L) one)
    (sb : Cong ((p:Int)^(v+1)) (gp b L) one)
    (n t j : Nat)
    (hval : (p:Int)^(v+j) ∣ readout a b c d e f (n+L*t)-readout a b c d e f n) :
    p^(v+j) ∣ L*t := by
  obtain ⟨s,hs⟩ := unique_digits p L v l hp hL hl a b c d e f sa sb n t j hval
  refine ⟨l*s,?_⟩
  rw [hL,hs,Nat.pow_add]
  ac_rfl

end DOAMPrimeLift
#print axioms DOAMPrimeLift.lifted_seed
#print axioms DOAMPrimeLift.unique_digits
#print axioms DOAMPrimeLift.unique_shift
