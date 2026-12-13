import Lean

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace Orbital

structure G where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def mul (a b : G) : G := ⟨a.re*b.re-a.im*b.im, a.re*b.im+a.im*b.re⟩
def conj (a : G) : G := ⟨a.re,-a.im⟩
def norm (a : G) : Int := a.re*a.re+a.im*a.im
def one : G := ⟨1,0⟩
def gp (a : G) : Nat → G
  | 0 => one
  | n+1 => mul (gp a n) a

theorem geq (a b : G) (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a
  cases b
  simp_all

@[simp] theorem gp_zero (a : G) : gp a 0 = one := rfl
@[simp] theorem gp_succ (a : G) (n : Nat) : gp a (n+1) = mul (gp a n) a := rfl

theorem mul_one (a : G) : mul a one = a := by
  apply geq <;> simp [mul, one]
theorem mul_assoc (a b c : G) : mul (mul a b) c = mul a (mul b c) := by
  apply geq <;> simp [mul] <;> grind
theorem mul_shuffle (a b c d : G) : mul (mul a b) (mul c d) = mul (mul a c) (mul b d) := by
  apply geq <;> simp [mul] <;> grind
theorem gp_add (a : G) (n m : Nat) : gp a (n+m) = mul (gp a n) (gp a m) := by
  induction m with
  | zero => simp [mul_one]
  | succ m ih => simp only [Nat.add_succ, gp_succ, ih, mul_assoc]
theorem gp_product (a b : G) (n : Nat) : gp (mul a b) n = mul (gp a n) (gp b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gp_succ, ih]
    exact mul_shuffle _ _ _ _
theorem gp_multiple (a : G) (n m : Nat) : gp a (n*m) = gp (gp a n) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, gp_add, ih, gp_succ]
theorem conj_mul (a b : G) : conj (mul a b) = mul (conj a) (conj b) := by
  apply geq <;> simp [conj, mul] <;> grind
theorem gp_conj (a : G) (n : Nat) : gp (conj a) n = conj (gp a n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [gp_succ, ih, conj_mul]
theorem norm_mul (a b : G) : norm (mul a b) = norm a * norm b := by
  simp [norm, mul]
  grind
theorem norm_gp (a : G) (n : Nat) : norm (gp a n) = norm a ^ n := by
  induction n with
  | zero => simp [norm,one]
  | succ n ih => simp [gp_succ, norm_mul, ih, Int.pow_succ]

def A : G := ⟨8,1⟩
def B : G := ⟨-4,7⟩
def U : G := ⟨2,-1⟩
def V : G := ⟨3,2⟩
def former (n : Nat) : Int := 8*(gp A n).re+4*(gp B n).re+(n:Int)
def newer (n : Nat) : Int := 68*(gp A n).re+8*(gp B n).re-2*(gp B n).im+(n:Int)

-- Method I: discrete axial synchronization. Exact finite phase facts.
theorem axial23 :
    (gp A 12).re % 23 = 0 ∧ (gp B 12).re % 23 = 0 ∧
    (gp A 12).im % 23 = 21 ∧ (gp B 12).im % 23 = 21 ∧
    (gp A 24).im % 23 = 0 ∧ (gp B 24).im % 23 = 0 := by decide

-- Method II: joint orbit, exact geometric intersection.
theorem factorA (n : Nat) : gp A n = mul (gp U n) (gp V n) := by
  rw [← gp_product]
  rfl
theorem factorB_even (k : Nat) : gp B (2*k) = mul (gp U (2*k)) (conj (gp V (2*k))) := by
  rw [← gp_conj, ← gp_product, gp_multiple B 2 k, gp_multiple (mul U (conj V)) 2 k]
  rfl
def dot (a b : G) : Int := a.re*b.re+a.im*b.im
def cross (a b : G) : Int := a.re*b.im-a.im*b.re
def weighted (a : G) : G := ⟨38*a.re-a.im,a.re-30*a.im⟩
theorem lagrange (a b : G) : dot a b * dot a b + cross a b * cross a b = norm a * norm b := by
  simp [dot,cross,norm]
  grind
theorem joint (k : Nat) :
    newer (2*k) = 2*dot (weighted (gp U (2*k))) (gp V (2*k)) + ((2*k:Nat):Int) := by
  unfold newer
  rw [factorA, factorB_even]
  simp [mul,conj,dot,weighted]
  grind
theorem necessary_square (k : Nat) (hz : newer (2*k) = 0) :
    ∃ K : Int, K*K = norm (weighted (gp U (2*k))) * (13:Int)^(2*k) - (k:Int)*(k:Int) := by
  have hd : dot (weighted (gp U (2*k))) (gp V (2*k)) = -(k:Int) := by
    rw [joint] at hz
    omega
  have hn : norm (gp V (2*k)) = (13:Int)^(2*k) := by
    rw [norm_gp]
    rfl
  have h := lagrange (weighted (gp U (2*k))) (gp V (2*k))
  rw [hd, hn] at h
  refine ⟨cross (weighted (gp U (2*k))) (gp V (2*k)), ?_⟩
  grind

-- Method III: exact reflection and local linear remainder.
theorem reverse_minus (x z w q n : Int) :
    (68*x+8*z-2*w+n)-(68*x+8*z+2*w-n*q) = n*(q+1)-4*w := by grind

def Close (m : Int) (a : G) : Prop :=
  ∃ x y : Int, a.re = 1+m*x ∧ a.im = m*y

-- All exponents, no enumeration: first-order expansion modulo m^2.
theorem pow_linear (m u v : Int) (n : Nat) :
    ∃ r s : Int,
      (gp ⟨1+m*u,m*v⟩ n).re = 1+(n:Int)*m*u+m*m*r ∧
      (gp ⟨1+m*u,m*v⟩ n).im = (n:Int)*m*v+m*m*s := by
  induction n with
  | zero =>
    exact ⟨0,0,by simp [one],by simp [one]⟩
  | succ n ih =>
    obtain ⟨r,s,hr,hs⟩ := ih
    refine ⟨(n:Int)*(u*u-v*v)+r+m*(r*u-s*v),
      (n:Int)*(2*u*v)+s+m*(r*v+s*u), ?_, ?_⟩
    all_goals
      simp only [gp_succ, mul, hr, hs]
      have hcast : ((n+1:Nat):Int) = (n:Int)+1 := by omega
      rw [hcast]
      grind

theorem close_pow (m : Int) (a : G) (ha : Close m a) (n : Nat) : Close m (gp a n) := by
  obtain ⟨u,v,hu,hv⟩ := ha
  have he : a = ⟨1+m*u,m*v⟩ := geq _ _ hu hv
  rw [he]
  obtain ⟨r,s,hr,hs⟩ := pow_linear m u v n
  exact ⟨(n:Int)*u+m*r,(n:Int)*v+m*s,by rw [hr]; grind,by rw [hs]; grind⟩

theorem close_raise7 (m : Int) (a : G) (ha : Close m a) (t : Int) (hm : m = 7*t) :
    Close (7*m) (gp a 7) := by
  obtain ⟨u,v,hu,hv⟩ := ha
  have he : a = ⟨1+m*u,m*v⟩ := geq _ _ hu hv
  rw [he]
  obtain ⟨r,s,hr,hs⟩ := pow_linear m u v 7
  refine ⟨u+t*r,v+t*s,?_,?_⟩
  · rw [hr,hm]; grind
  · rw [hs,hm]; grind

theorem closeA7 : Close 7 (gp A 48) := by
  exact ⟨((gp A 48).re-1)/7,(gp A 48).im/7,by decide,by decide⟩
theorem closeB7 : Close 7 (gp B 48) := by
  exact ⟨((gp B 48).re-1)/7,(gp B 48).im/7,by decide,by decide⟩
theorem closeA48 : Close 48 (gp A 48) := by
  exact ⟨((gp A 48).re-1)/48,(gp A 48).im/48,by decide,by decide⟩
theorem closeB48 : Close 48 (gp B 48) := by
  exact ⟨((gp B 48).re-1)/48,(gp B 48).im/48,by decide,by decide⟩

-- A generic exact step certificate for the new sequence.
theorem step_delta (n h : Nat) (m : Int)
    (ha : Close m (gp A h)) (hb : Close m (gp B h)) :
    ∃ q : Int, newer (n+h)-newer n = (h:Int)+m*q := by
  obtain ⟨u,v,hu,hv⟩ := ha
  obtain ⟨r,s,hr,hs⟩ := hb
  refine ⟨68*((gp A n).re*u-(gp A n).im*v) +
      8*((gp B n).re*r-(gp B n).im*s) -
      2*((gp B n).re*s+(gp B n).im*r),?_⟩
  simp only [newer,gp_add,mul,hu,hv,hr,hs]
  have hc : ((n+h:Nat):Int) = (n:Int)+(h:Int) := by omega
  rw [hc]
  grind

theorem finite_new_gate : ∀ i : Fin 48, newer i.val % 48 = 0 → i.val = 4 := by decide
theorem finite_former_gate : ∀ i : Fin 48, former i.val % 48 = 0 → i.val = 36 := by decide

theorem new_gate (n : Nat) (hz : newer n = 0) : n % 48 = 4 := by
  have ha := close_pow 48 _ closeA48 (n/48)
  have hb := close_pow 48 _ closeB48 (n/48)
  rw [←gp_multiple] at ha hb
  obtain ⟨q,hq⟩ := step_delta (n%48) (48*(n/48)) 48 ha hb
  have hn : n%48+48*(n/48) = n := by omega
  rw [hn,hz] at hq
  have hm : newer (n%48) % 48 = 0 := by omega
  exact finite_new_gate ⟨n%48,by omega⟩ hm


-- All-index separator for a nonzero step 48*k, adapting to its 7-adic depth.
theorem step_separator (k : Nat) (hk : 0 < k) :
    ∃ d : Int, (∃ t : Int, d = 7*t) ∧
      Close d (gp A (48*k)) ∧ Close d (gp B (48*k)) ∧
      ¬ (∃ q : Int, ((48*k : Nat):Int) = d*q) := by
  by_cases hp : k % 7 = 0
  · let m := k / 7
    have hkm : k = m*7 := by dsimp [m]; omega
    have hm : 0 < m := by omega
    have hlt : m < k := by omega
    obtain ⟨d,⟨t,ht⟩,ha,hb,hnd⟩ := step_separator m hm
    have ha' := close_raise7 d _ ha t ht
    have hb' := close_raise7 d _ hb t ht
    rw [← gp_multiple] at ha' hb'
    have hidx : 48*m*7 = 48*k := by omega
    rw [hidx] at ha' hb'
    refine ⟨7*d,⟨d,rfl⟩,ha',hb',?_⟩
    rintro ⟨q,hq⟩
    apply hnd
    refine ⟨q,?_⟩
    have hc : ((48*k : Nat):Int) = 7*((48*m : Nat):Int) := by omega
    rw [hc,Int.mul_assoc] at hq
    omega
  · have ha := close_pow 7 _ closeA7 k
    have hb := close_pow 7 _ closeB7 k
    rw [← gp_multiple] at ha hb
    refine ⟨7,⟨1,by decide⟩,ha,hb,?_⟩
    rintro ⟨q,hq⟩
    omega
termination_by k

theorem unequal_step (n k : Nat) (hk : 0 < k) :
    newer (n+48*k) ≠ newer n := by
  intro he
  obtain ⟨d,_,ha,hb,hnd⟩ := step_separator k hk
  obtain ⟨q,hq⟩ := step_delta n (48*k) d ha hb
  rw [he] at hq
  apply hnd
  refine ⟨-q,?_⟩
  rw [Int.mul_neg]
  omega

theorem ordered_zeros (n m : Nat) (hn : newer n = 0)
    (hm : newer m = 0) (hlt : n < m) : False := by
  have gn := new_gate n hn
  have gm := new_gate m hm
  let k := (m-n)/48
  have hk : 0 < k := by dsimp [k]; omega
  have he : n+48*k = m := by dsimp [k]; omega
  apply unequal_step n k hk
  rw [he,hm,hn]

theorem at_most_one_zero (n m : Nat)
    (hn : newer n = 0) (hm : newer m = 0) : n = m := by
  by_cases h : n = m
  · exact h
  · have hl : n < m ∨ m < n := by omega
    rcases hl with hlt | hlt
    · exact False.elim (ordered_zeros n m hn hm hlt)
    · exact False.elim (ordered_zeros m n hm hn hlt)

-- Isolate the open joint-orbit statement rather than admitting it.
def Remaining : Prop :=
  ∀ k : Nat, k % 24 = 2 →
    dot (weighted (gp U (2*k))) (gp V (2*k)) ≠ -(k:Int)

theorem global_iff_remaining :
    (∀ n : Nat, newer n ≠ 0) ↔ Remaining := by
  constructor
  · intro h k _ hd
    apply h (2*k)
    rw [joint,hd]
    omega
  · intro h n hz
    have hg := new_gate n hz
    let k := n/2
    have he : n = 2*k := by dsimp [k]; omega
    have hk : k % 24 = 2 := by dsimp [k]; omega
    rw [he,joint] at hz
    apply h k hk
    omega

theorem zero_certificate (n : Nat) (hz : newer n = 0) :
    n % 48 = 4 ∧
    (∀ m : Nat, newer m = 0 → m = n) ∧
    (∃ k : Nat, n = 2*k ∧ k % 24 = 2 ∧
      dot (weighted (gp U (2*k))) (gp V (2*k)) = -(k:Int) ∧
      ∃ K : Int, K*K = norm (weighted (gp U (2*k))) * (13:Int)^(2*k) - (k:Int)*(k:Int)) := by
  have hg := new_gate n hz
  let k := n/2
  have he : n = 2*k := by dsimp [k]; omega
  have hk : k % 24 = 2 := by dsimp [k]; omega
  have hz' : newer (2*k) = 0 := by rw [←he]; exact hz
  have hd := hz'
  rw [joint] at hd
  refine ⟨hg,fun m hm => at_most_one_zero m n hm hz, k,he,hk,?_,necessary_square k hz'⟩
  omega


-- Exact Gaussian divisibility forced by a hypothetical zero on the original gate.
def gadd (a b : G) : G := ⟨a.re+b.re,a.im+b.im⟩
def gscale (c : Int) (a : G) : G := ⟨c*a.re,c*a.im⟩
def splitTerm (n : Nat) : G :=
  gadd ⟨(n:Int),0⟩
    (gadd (gscale 34 (conj (gp A n))) (mul ⟨4,1⟩ (gp B n)))

theorem split_contact (k : Nat) (hz : newer (2*k) = 0) :
    ∃ c : G, splitTerm (2*k) = mul (gp V (2*k)) c := by
  let u := gp U (2*k)
  let v := gp V (2*k)
  refine ⟨gscale (-1) (gadd (gscale 34 u) (mul ⟨4,-1⟩ (conj u))),?_⟩
  have ha : gp A (2*k) = mul u v := factorA _
  have hb : gp B (2*k) = mul u (conj v) := factorB_even _
  simp only [newer,ha,hb,mul,conj] at hz
  apply geq <;> simp only [splitTerm,gadd,gscale,ha,hb,mul,conj]
  · grind
  · grind

theorem new_initial :
    newer 0=76 ∧ newer 1=499 ∧ newer 2=4134 ∧ newer 3=37393 ∧
    newer 4=228720 ∧ newer 5=1799543 := by decide



-- Modular phase propagation, including nonunit orbit bases.
def Cong (p : Int) (a b : G) : Prop :=
  ∃ x y : Int, a.re = b.re+p*x ∧ a.im = b.im+p*y

theorem cong_mul_right (p : Int) (a b c : G) (h : Cong p a b) :
    Cong p (mul a c) (mul b c) := by
  obtain ⟨x,y,hx,hy⟩ := h
  refine ⟨x*c.re-y*c.im,x*c.im+y*c.re,?_,?_⟩
  all_goals simp only [mul,hx,hy]; grind

theorem cong_trans (p : Int) (a b c : G) (h : Cong p a b) (j : Cong p b c) :
    Cong p a c := by
  obtain ⟨x,y,hx,hy⟩ := h
  obtain ⟨r,s,hr,hs⟩ := j
  refine ⟨x+r,y+s,?_,?_⟩
  all_goals grind

theorem phase_repeat (p : Int) (a : G) (h : Cong p (gp a 52) (gp a 4)) (k : Nat) :
    Cong p (gp a (4+48*k)) (gp a 4) := by
  induction k with
  | zero => exact ⟨0,0,by simp,by simp⟩
  | succ k ih =>
    have he : 4+48*(k+1) = (4+48*k)+48 := by omega
    rw [he,gp_add]
    apply cong_trans p _ (mul (gp a 4) (gp a 48)) _
    · exact cong_mul_right p _ _ _ ih
    · rw [←gp_add]
      exact h

theorem phaseA5 (k : Nat) : Cong 5 (gp A (4+48*k)) (gp A 4) :=
  phase_repeat 5 A ⟨((gp A 52).re-(gp A 4).re)/5,((gp A 52).im-(gp A 4).im)/5,by decide,by decide⟩ k
theorem phaseB5 (k : Nat) : Cong 5 (gp B (4+48*k)) (gp B 4) :=
  phase_repeat 5 B ⟨((gp B 52).re-(gp B 4).re)/5,((gp B 52).im-(gp B 4).im)/5,by decide,by decide⟩ k
theorem phaseA13 (k : Nat) : Cong 13 (gp A (4+48*k)) (gp A 4) :=
  phase_repeat 13 A ⟨((gp A 52).re-(gp A 4).re)/13,((gp A 52).im-(gp A 4).im)/13,by decide,by decide⟩ k
theorem phaseB13 (k : Nat) : Cong 13 (gp B (4+48*k)) (gp B 4) :=
  phase_repeat 13 B ⟨((gp B 52).re-(gp B 4).re)/13,((gp B 52).im-(gp B 4).im)/13,by decide,by decide⟩ k

theorem split_gates (n : Nat) (hz : newer n = 0) : n % 5 = 4 ∧ n % 13 = 6 := by
  have hg := new_gate n hz
  let k := n/48
  have he : n = 4+48*k := by dsimp [k]; omega
  have hz' := hz
  rw [he] at hz'
  have ha4 : (gp A 4).re=3713 := by decide
  have hb4 : (gp B 4).re=-2047 := by decide
  have hb4i : (gp B 4).im=3696 := by decide
  constructor
  · obtain ⟨a,b,ha,hb⟩ := phaseA5 k
    obtain ⟨c,d,hc,hd⟩ := phaseB5 k
    simp only [newer,ha,hc,hd,ha4,hb4,hb4i] at hz'
    rw [he]
    omega
  · obtain ⟨a,b,ha,hb⟩ := phaseA13 k
    obtain ⟨c,d,hc,hd⟩ := phaseB13 k
    simp only [newer,ha,hc,hd,ha4,hb4,hb4i] at hz'
    rw [he]
    omega

theorem gate_bundle (n : Nat) (hz : newer n = 0) :
    n % 48 = 4 ∧ n % 5 = 4 ∧ n % 13 = 6 ∧
    (∀ m : Nat, newer m = 0 → m = n) :=
  ⟨new_gate n hz,(split_gates n hz).1,(split_gates n hz).2,
    fun m hm => at_most_one_zero m n hm hz⟩


theorem new_recurrence (n : Nat) :
    newer (n+6) = 10*newer (n+5)-19*newer (n+4)+532*newer (n+3)
      -5267*newer (n+2)+8970*newer (n+1)-4225*newer n := by
  simp only [newer,gp_add,mul]
  have h1 : (gp A 1).re=8 ∧ (gp A 1).im=1 := by decide
  have h2 : (gp A 2).re=63 ∧ (gp A 2).im=16 := by decide
  have h3 : (gp A 3).re=488 ∧ (gp A 3).im=191 := by decide
  have h4 : (gp A 4).re=3713 ∧ (gp A 4).im=2016 := by decide
  have h5 : (gp A 5).re=27688 ∧ (gp A 5).im=19841 := by decide
  have h6 : (gp A 6).re=201663 ∧ (gp A 6).im=186416 := by decide
  have hb1 : (gp B 1).re=-4 ∧ (gp B 1).im=7 := by decide
  have hb2 : (gp B 2).re=-33 ∧ (gp B 2).im=-56 := by decide
  have hb3 : (gp B 3).re=524 ∧ (gp B 3).im=-7 := by decide
  have hb4 : (gp B 4).re=-2047 ∧ (gp B 4).im=3696 := by decide
  have hb5 : (gp B 5).re=-17684 ∧ (gp B 5).im=-29113 := by decide
  have hb6 : (gp B 6).re=274527 ∧ (gp B 6).im=-7336 := by decide
  simp only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,
    hb1.1,hb1.2,hb2.1,hb2.2,hb3.1,hb3.2,hb4.1,hb4.2,hb5.1,hb5.2,hb6.1,hb6.2,
    Int.natCast_add]
  grind

theorem recurrence_equal (u : Nat → Int)
    (hi : u 0=76 ∧ u 1=499 ∧ u 2=4134 ∧ u 3=37393 ∧ u 4=228720 ∧ u 5=1799543)
    (hr : ∀ n : Nat, u (n+6) = 10*u (n+5)-19*u (n+4)+532*u (n+3)
      -5267*u (n+2)+8970*u (n+1)-4225*u n) (n : Nat) : u n = newer n := by
  by_cases h : n < 6
  · have hh : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
    rcases hh with h0|h1|h2|h3|h4|h5 <;> subst n <;> grind [new_initial]
  · let m := n-6
    have hm : n=m+6 := by dsimp [m]; omega
    have e0 := recurrence_equal u hi hr m
    have e1 := recurrence_equal u hi hr (m+1)
    have e2 := recurrence_equal u hi hr (m+2)
    have e3 := recurrence_equal u hi hr (m+3)
    have e4 := recurrence_equal u hi hr (m+4)
    have e5 := recurrence_equal u hi hr (m+5)
    rw [hm,hr,new_recurrence,e0,e1,e2,e3,e4,e5]
termination_by n
decreasing_by all_goals omega



-- Collapse the three exact phase gates by CRT.
theorem crt_gate (n : Nat) (hz : newer n = 0) : n % 3120 = 2164 := by
  have h := gate_bundle n hz
  omega

-- Width of the reflected rectangle: use squared signed width to avoid radicals.
def signedWidth (n : Nat) : Int :=
  68*(gp A n).re+8*(gp B n).re-2*(gp B n).im

theorem width_relation (n : Nat) : newer n = signedWidth n + (n:Int) := rfl

theorem gate_mod48 (n : Nat) (h : n % 48 = 4) : newer n % 48 = 0 := by
  have ha := close_pow 48 _ closeA48 (n/48)
  have hb := close_pow 48 _ closeB48 (n/48)
  rw [←gp_multiple] at ha hb
  obtain ⟨q,hq⟩ := step_delta 4 (48*(n/48)) 48 ha hb
  have he : 4+48*(n/48) = n := by omega
  rw [he] at hq
  have h4 : newer 4 = 228720 := by decide
  omega

theorem rectangle_iff (n : Nat) (hg : n % 48 = 4) :
    signedWidth n * signedWidth n = (n:Int)*(n:Int) ↔ newer n = 0 := by
  constructor
  · intro hs
    have hprod : (signedWidth n-(n:Int))*(signedWidth n+(n:Int)) = 0 := by grind
    have hcases : signedWidth n-(n:Int) = 0 ∨ signedWidth n+(n:Int) = 0 :=
      Int.mul_eq_zero.mp hprod
    have hmod := gate_mod48 n hg
    rw [width_relation] at hmod ⊢
    rcases hcases with h | h <;> omega
  · intro hz
    rw [width_relation] at hz
    have he : signedWidth n = -(n:Int) := by omega
    rw [he]
    grind

-- The remaining statement is explicit and is NOT declared an axiom or a theorem.
def RemainingCRT : Prop :=
  ∀ j : Nat,
    dot (weighted (gp U (2*(1082+1560*j)))) (gp V (2*(1082+1560*j)))
      ≠ -((1082+1560*j:Nat):Int)

theorem global_iff_remaining_crt :
    (∀ n : Nat, newer n ≠ 0) ↔ RemainingCRT := by
  constructor
  · intro h j hd
    apply h (2*(1082+1560*j))
    rw [joint,hd]
    omega
  · intro h n hz
    have hg := crt_gate n hz
    let j := n/3120
    have he : n = 2*(1082+1560*j) := by dsimp [j]; omega
    rw [he,joint] at hz
    apply h j
    omega

-- Connect the remaining statement to the original recurrence, for ALL indices.
theorem recurrence_global_iff (u : Nat → Int)
    (hi : u 0=76 ∧ u 1=499 ∧ u 2=4134 ∧ u 3=37393 ∧ u 4=228720 ∧ u 5=1799543)
    (hr : ∀ n : Nat, u (n+6) = 10*u (n+5)-19*u (n+4)+532*u (n+3)
      -5267*u (n+2)+8970*u (n+1)-4225*u n) :
    (∀ n : Nat, u n ≠ 0) ↔ RemainingCRT := by
  constructor
  · intro h
    apply global_iff_remaining_crt.mp
    intro n hz
    apply h n
    rw [recurrence_equal u hi hr n,hz]
  · intro h n
    rw [recurrence_equal u hi hr n]
    exact global_iff_remaining_crt.mpr h n


end Orbital
#print axioms Orbital.step_separator
#print axioms Orbital.at_most_one_zero
#print axioms Orbital.global_iff_remaining
#print axioms Orbital.zero_certificate

#print axioms Orbital.split_contact
#print axioms Orbital.new_initial

#print axioms Orbital.split_gates
#print axioms Orbital.gate_bundle
#print axioms Orbital.new_recurrence
#print axioms Orbital.recurrence_equal

#print axioms Orbital.crt_gate
#print axioms Orbital.rectangle_iff
#print axioms Orbital.global_iff_remaining_crt
#print axioms Orbital.recurrence_global_iff
