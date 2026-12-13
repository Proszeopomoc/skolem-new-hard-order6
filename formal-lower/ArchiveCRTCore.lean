import PrimeLiftCore
import FinitePrefixCore
import JointAxisCore
import NeighborAxisCore
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

namespace DOAMArchiveCRT
open DOAMPrimeLift

def cv (a : DOAMLift.G) : GlobalSeparation.G := ⟨a.re,a.im⟩

theorem cv_gp (a : DOAMLift.G) (n : Nat) : cv (DOAMLift.gp a n)=GlobalSeparation.gp (cv a) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [DOAMLift.gp_succ,GlobalSeparation.gp,← ih]
    rfl

theorem hard_readout (n : Nat) :
    readout ⟨8,1⟩ ⟨-4,7⟩ 68 0 8 (-2) n=GlobalSeparation.hard n := by
  have H := cv_gp ⟨8,1⟩ n
  have J := cv_gp ⟨-4,7⟩ n
  have h1 := congrArg GlobalSeparation.G.re H
  have h2 := congrArg GlobalSeparation.G.re J
  have h3 := congrArg GlobalSeparation.G.im J
  simp [cv] at h1 h2 h3
  simp [readout,GlobalSeparation.hard,GlobalSeparation.mul,h1,h2,h3]
  grind

theorem pair_mod (p v l j : Nat) (hp : 0<p) (hL : 48=p^v*l)
    (hl : Nat.Coprime p l) (a b : DOAMLift.G) (c d e f : Int)
    (sa : DOAMLift.Cong ((p:Int)^(v+1)) (DOAMLift.gp a 48) DOAMLift.one)
    (sb : DOAMLift.Cong ((p:Int)^(v+1)) (DOAMLift.gp b 48) DOAMLift.one)
    (n r : Nat) (hg : n%48=r%48)
    (hn : (p:Int)^(v+j) ∣ readout a b c d e f n)
    (hr : (p:Int)^(v+j) ∣ readout a b c d e f r) :
    n%(p^(v+j))=r%(p^(v+j)) := by
  have forward : ∀ x y : Nat, x≤y → x%48=y%48 →
      (p:Int)^(v+j) ∣ readout a b c d e f x →
      (p:Int)^(v+j) ∣ readout a b c d e f y →
      x%(p^(v+j))=y%(p^(v+j)) := by
    intro x y hxy hmod hx hy
    let t := (y-x)/48
    have H : y=x+48*t := by dsimp [t]; omega
    rw [H] at hy
    have D := Int.dvd_sub hy hx
    obtain ⟨q,hq⟩ := unique_shift p 48 v l hp hL hl a b c d e f sa sb x t j D
    rw [H,hq,Nat.add_mul_mod_self_left]
  by_cases h : n≤r
  · exact forward n r h hg hn hr
  · exact (forward r n (by omega) hg.symm hr hn).symm

theorem scalar_gp (a : Int) (n : Nat) :
    DOAMLift.gp ⟨a,0⟩ n=⟨a^n,0⟩ := by
  induction n with
  | zero => simp [DOAMLift.gp_zero,DOAMLift.one]
  | succ n ih => simp [DOAMLift.gp_succ,ih,DOAMLift.mul,Int.pow_succ]

def split5 (I : Int) (n : Nat) : Int :=
  readout ⟨8-I,0⟩ ⟨-4-7*I,0⟩ 34 0 (4-I) 0 n

def split13 (I : Int) (n : Nat) : Int :=
  readout ⟨8-I,0⟩ ⟨-4+7*I,0⟩ 34 0 (4+I) 0 n

theorem trace_projection (I M : Int) (hi : M ∣ I*I+1) (n : Nat) :
    M ∣ GlobalSeparation.hard n-((n:Int)+34*(8+I)^n+34*(8-I)^n+
        (4+I)*(-4+7*I)^n+(4-I)*(-4-7*I)^n) := by
  let A : GlobalSeparation.G := ⟨8,1⟩
  let B : GlobalSeparation.G := ⟨-4,7⟩
  obtain ⟨a,ha⟩ := DOAMJointAxis.proj_power I M hi A n
  obtain ⟨b,hb⟩ := DOAMJointAxis.proj_power I M hi (GlobalSeparation.conj A) n
  obtain ⟨c,hc⟩ := DOAMJointAxis.proj_power I M hi B n
  obtain ⟨d,hd⟩ := DOAMJointAxis.proj_power I M hi (GlobalSeparation.conj B) n
  obtain ⟨z,hz⟩ := hi
  rw [GlobalSeparation.gp_conj_g] at hb hd
  refine ⟨34*a+34*b+(4+I)*c+(4-I)*d-2*z*(GlobalSeparation.gp B n).im,?_⟩
  simp [DOAMJointAxis.ph,A,B,GlobalSeparation.conj] at ha hb hc hd
  rw [show 8 + -I=8-I by omega] at hb
  rw [show -4+I*7=-4+7*I by omega] at hc
  rw [show -4+I*(-7)=-4-7*I by omega] at hd
  rw [Int.mul_neg] at hb hd
  have E1 : (8+I)^n=(GlobalSeparation.gp ⟨8,1⟩ n).re+I*(GlobalSeparation.gp ⟨8,1⟩ n).im-M*a := by omega
  have E2 : (8-I)^n=(GlobalSeparation.gp ⟨8,1⟩ n).re-I*(GlobalSeparation.gp ⟨8,1⟩ n).im-M*b := by omega
  have E3 : (-4+7*I)^n=(GlobalSeparation.gp ⟨-4,7⟩ n).re+I*(GlobalSeparation.gp ⟨-4,7⟩ n).im-M*c := by omega
  have E4 : (-4-7*I)^n=(GlobalSeparation.gp ⟨-4,7⟩ n).re-I*(GlobalSeparation.gp ⟨-4,7⟩ n).im-M*d := by omega
  rw [E1,E2,E3,E4]
  simp [GlobalSeparation.hard,GlobalSeparation.mul]
  clear ha hb hc hd E1 E2 E3 E4
  grind

theorem killed_power (p x : Int) (e n : Nat) (hn : e≤n) (hx : p∣x) :
    p^e ∣ x^n := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨t,ht⟩ : ∃ t : Nat, n=e+t := ⟨n-e,by omega⟩
  refine ⟨p^t*z^n,?_⟩
  rw [hz,Int.mul_pow]
  conv => lhs; lhs; rw [ht,Int.pow_add]
  ac_rfl

theorem projection5 (I : Int) (e n : Nat) (hn : e≤n)
    (hi : (5:Int)^e∣I*I+1) (hb : (5:Int)∣I-2) :
    (5:Int)^e∣GlobalSeparation.hard n-split5 I n := by
  obtain ⟨t,ht⟩ := hb
  obtain ⟨a,ha⟩ := killed_power 5 (8+I) e n hn ⟨2+t,by grind⟩
  obtain ⟨b,hb⟩ := killed_power 5 (-4+7*I) e n hn ⟨2+7*t,by grind⟩
  obtain ⟨z,hz⟩ := trace_projection I (5^e) hi n
  refine ⟨z+34*a+(4+I)*b,?_⟩
  simp [split5,readout,scalar_gp]
  grind

theorem projection13 (I : Int) (e n : Nat) (hn : e≤n)
    (hi : (13:Int)^e∣I*I+1) (hb : (13:Int)∣I-5) :
    (13:Int)^e∣GlobalSeparation.hard n-split13 I n := by
  obtain ⟨t,ht⟩ := hb
  obtain ⟨a,ha⟩ := killed_power 13 (8+I) e n hn ⟨1+t,by grind⟩
  obtain ⟨b,hb⟩ := killed_power 13 (-4-7*I) e n hn ⟨-3-7*t,by grind⟩
  obtain ⟨z,hz⟩ := trace_projection I (13^e) hi n
  refine ⟨z+34*a+(4-I)*b,?_⟩
  simp [split13,readout,scalar_gp]
  grind

theorem scalar_seed (p a b : Int) (h : p∣a-b) (hb : p∣b^48-1) :
    DOAMLift.Cong p (DOAMLift.gp ⟨a,0⟩ 48) DOAMLift.one := by
  obtain ⟨x,hx⟩ := DOAMNeighborAxis.pow_cong p a b h 48
  obtain ⟨y,hy⟩ := hb
  refine ⟨x+y,0,?_,?_⟩
  · rw [scalar_gp]
    simp [DOAMLift.one]
    grind
  · rw [scalar_gp]; simp [DOAMLift.one]

theorem split5_unique (I : Int) (n r : Nat) (hn : 4096≤n)
    (hg : n%48=r%48) (hi : (5:Int)^4096∣I*I+1)
    (hb : (5:Int)∣I-2) (hz : GlobalSeparation.hard n=0)
    (hr : (5:Int)^4096∣split5 I r) :
    n%5^4096=r%5^4096 := by
  obtain ⟨t,ht⟩ := hb
  have sa := scalar_seed 5 (8-I) 6 ⟨-t,by grind⟩ (by decide)
  have sb := scalar_seed 5 (-4-7*I) (-18) ⟨-7*t,by grind⟩ (by decide)
  obtain ⟨x,hx⟩ := projection5 I 4096 n hn hi ⟨t,ht⟩
  have h : (5:Int)^4096∣split5 I n := ⟨-x,by grind⟩
  exact pair_mod 5 0 48 4096 (by decide) (by decide) (by decide)
    _ _ 34 0 (4-I) 0 sa sb n r hg h hr

theorem split13_unique (I : Int) (n r : Nat) (hn : 4096≤n)
    (hg : n%48=r%48) (hi : (13:Int)^4096∣I*I+1)
    (hb : (13:Int)∣I-5) (hz : GlobalSeparation.hard n=0)
    (hr : (13:Int)^4096∣split13 I r) :
    n%13^4096=r%13^4096 := by
  obtain ⟨t,ht⟩ := hb
  have sa := scalar_seed 13 (8-I) 3 ⟨-t,by grind⟩ (by decide)
  have sb := scalar_seed 13 (-4+7*I) 31 ⟨7*t,by grind⟩ (by decide)
  obtain ⟨x,hx⟩ := projection13 I 4096 n hn hi ⟨t,ht⟩
  have h : (13:Int)^4096∣split13 I n := ⟨-x,by grind⟩
  exact pair_mod 13 0 48 4096 (by decide) (by decide) (by decide)
    _ _ 34 0 (4+I) 0 sa sb n r hg h hr

end DOAMArchiveCRT
#print axioms DOAMArchiveCRT.pair_mod
#print axioms DOAMArchiveCRT.trace_projection
#print axioms DOAMArchiveCRT.split5_unique
#print axioms DOAMArchiveCRT.split13_unique
