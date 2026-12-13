import HardABCBridge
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

theorem gp_add (a : G) (m n : Nat) : gp a (m+n)=mul (gp a m) (gp a n) := by
  induction n with
  | zero => apply geq <;> simp [gp,mul]
  | succ n ih => rw [Nat.add_succ]; simp only [gp,ih]; exact mul_assoc_g _ _ _

def close (p : Int) (a : G) : Prop := p ∣ a.re-1 ∧ p ∣ a.im

theorem period_step (p : Int) (L n : Nat)
    (hl : p ∣ (L:Int)) (ha : close p (gp ⟨8,1⟩ L))
    (hb : close p (gp ⟨-4,7⟩ L)) :
    p ∣ hard (n+L)-hard n := by
  obtain ⟨x,hx⟩ := hl
  obtain ⟨⟨a,ha⟩,⟨b,hb1⟩⟩ := ha
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := hb
  refine ⟨x+68*((gp ⟨8,1⟩ n).re*a-(gp ⟨8,1⟩ n).im*b)+
    8*((gp ⟨-4,7⟩ n).re*c-(gp ⟨-4,7⟩ n).im*d)-
    2*((gp ⟨-4,7⟩ n).re*d+(gp ⟨-4,7⟩ n).im*c),?_⟩
  simp only [hard,gp_add,mul]
  push_cast
  grind

theorem period_all (p : Int) (L r t : Nat)
    (hl : p ∣ (L:Int)) (ha : close p (gp ⟨8,1⟩ L))
    (hb : close p (gp ⟨-4,7⟩ L)) :
    p ∣ hard (r+t*L)-hard r := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨a,ha1⟩ := ih
    obtain ⟨b,hb1⟩ := period_step p L (r+t*L) hl ha hb
    refine ⟨a+b,?_⟩
    rw [Nat.succ_mul,← Nat.add_assoc]
    grind

theorem period_reduce_zero (p : Int) (L n : Nat)
    (hl : p ∣ (L:Int)) (ha : close p (gp ⟨8,1⟩ L))
    (hb : close p (gp ⟨-4,7⟩ L)) (hz : hard n=0) :
    mhard p (n%L)=0 := by
  have H := period_all p L (n%L) (n/L) hl ha hb
  have E : n%L+n/L*L=n := by rw [Nat.mul_comm]; exact Nat.mod_add_div n L
  rw [E,hz] at H
  obtain ⟨t,ht⟩ := H
  rw [mhard_correct]
  exact Int.emod_eq_zero_of_dvd ⟨-t,by grind⟩

theorem close_of_mod (p : Int) (a : G) (n : Nat) (h : mgp p a n=⟨1,0⟩) (hp : (1:Int)%p=1) :
    close p (gp a n) := by
  rw [mgp_correct] at h
  have hr := congrArg G.re h
  have hi := congrArg G.im h
  change (gp a n).re%p=1 at hr
  change (gp a n).im%p=0 at hi
  constructor
  · exact Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hr.trans hp.symm))
  · exact Int.dvd_iff_emod_eq_zero.mpr hi

theorem table256 : ∀ j : Fin 256,
    mhard 11 ((100+240*j.val)%264) ≠ 0 ∨
    mhard 17 ((20+256*j.val)%272) ≠ 0 ∨
    mhard 19 ((1204+1920*j.val)%2280) ≠ 0 := by decide +kernel

theorem exclude256 (r M j : Nat) (hj : j<256)
    (r11 : r%264=100) (m11 : M%264=240)
    (r17 : r%272=20) (m17 : M%272=256)
    (r19 : r%2280=1204) (m19 : M%2280=1920) :
    hard (r+j*M)≠0 := by
  intro hz
  have H := table256 ⟨j,hj⟩
  have a := period_reduce_zero 11 264 (r+j*M) (by decide) (close_of_mod 11 _ 264 (by decide +kernel) (by decide)) (close_of_mod 11 _ 264 (by decide +kernel) (by decide)) hz
  have b := period_reduce_zero 17 272 (r+j*M) (by decide) (close_of_mod 17 _ 272 (by decide +kernel) (by decide)) (close_of_mod 17 _ 272 (by decide +kernel) (by decide)) hz
  have c := period_reduce_zero 19 2280 (r+j*M) (by decide) (close_of_mod 19 _ 2280 (by decide +kernel) (by decide)) (close_of_mod 19 _ 2280 (by decide +kernel) (by decide)) hz
  have E1 : (r+j*M)%264=(100+240*j)%264 := by
    calc
      _ = (r%264+(j%264)*(M%264)%264)%264 := by rw [Nat.add_mod,Nat.mul_mod]
      _ = _ := by rw [r11,m11,Nat.mod_eq_of_lt (show j<264 by omega),Nat.mul_comm j 240]; omega
  have E2 : (r+j*M)%272=(20+256*j)%272 := by
    calc
      _ = (r%272+(j%272)*(M%272)%272)%272 := by rw [Nat.add_mod,Nat.mul_mod]
      _ = _ := by rw [r17,m17,Nat.mod_eq_of_lt (show j<272 by omega),Nat.mul_comm j 256]; omega
  have E3 : (r+j*M)%2280=(1204+1920*j)%2280 := by
    calc
      _ = (r%2280+(j%2280)*(M%2280)%2280)%2280 := by rw [Nat.add_mod,Nat.mul_mod]
      _ = _ := by rw [r19,m19,Nat.mod_eq_of_lt (show j<2280 by omega),Nat.mul_comm j 1920]; omega
  rw [E1] at a
  rw [E2] at b
  rw [E3] at c
  rcases H with h|h|h
  · exact h a
  · exact h b
  · exact h c

end DOAMFinitePrefix
#print axioms DOAMFinitePrefix.table256
#print axioms DOAMFinitePrefix.exclude256
