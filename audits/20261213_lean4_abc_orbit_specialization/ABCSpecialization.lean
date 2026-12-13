import Lean

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace ArcLattice

def OnArc (a T X Y q : Int) : Prop :=
  0 < q ∧ 0 < Y ∧ X*X+Y*Y+2*T*Y*q=a*a*q*q

theorem sq_nonneg (x : Int) : 0 ≤ x*x := by
  simpa [Int.pow_succ] using Int.sq_nonneg x

theorem denominator (a T X Y q : Int) (hT : 0<T)
    (h : OnArc a T X Y q) : 2*T<a*a*q := by
  rcases h with ⟨hq,hY,he⟩
  have hX := sq_nonneg X
  have hY2 := Int.mul_pos hY hY
  have hTq : 0≤2*T*q := Int.mul_nonneg (by omega) (by omega)
  have hy : 1≤Y := by omega
  have hmul := Int.mul_le_mul_of_nonneg_left hy hTq
  have hid : (2*T*q)*Y=2*T*Y*q := by grind
  have hlt : 2*T*q < a*a*q*q := by omega
  by_cases hh : 2*T<a*a*q
  · exact hh
  · have hle : a*a*q≤2*T := by omega
    have hh' := Int.mul_le_mul_of_nonneg_right hle (show 0≤q by omega)
    omega

theorem no_lattice_point (a T X Y : Int) (hT : 0<T)
    (ha : a*a≤2*T) (hY : 0<Y) :
    X*X+Y*Y+2*T*Y≠a*a := by
  intro he
  have hh : OnArc a T X Y 1 := ⟨by decide,hY,by simpa using he⟩
  have h := denominator a T X Y 1 hT hh
  simp at h
  omega

theorem secant_identity (a T k : Int) :
    let q := k*k+1
    let Y := 2*(a*k-T)
    let X := -a*q+k*Y
    X*X+Y*Y+2*T*Y*q=a*a*q*q := by
  dsimp
  grind

theorem secant (a T k : Int) (ha : 0<a) (hT : 0<T)
    (hk : 0<k) (hak : T<a*k) :
    ∃ X Y q : Int, OnArc a T X Y q ∧ -a*q<X ∧ X<a*q := by
  let q := k*k+1
  let Y := 2*(a*k-T)
  let X := -a*q+k*Y
  have hk2 := sq_nonneg k
  have hq : 0<q := by dsimp [q]; omega
  have hy : 0<Y := by dsimp [Y]; omega
  have hky := Int.mul_pos hk hy
  have hkt := Int.mul_pos hk hT
  have hid : 2*a*q-k*Y=2*a+2*k*T := by dsimp [q,Y]; grind
  refine ⟨X,Y,q,⟨hq,hy,?_⟩,?_,?_⟩
  · exact secant_identity a T k
  · change -a*q < -a*q+k*Y; omega
  · change -a*q+k*Y < a*q
    have h2 : 2*a*q = a*q+a*q := by grind
    rw [Int.neg_mul]
    have ht2 : 2*k*T = 2*(k*T) := by grind
    omega

theorem rational_exists (a T : Int) (ha : 0<a) (hT : 0<T) :
    ∃ X Y q : Int, OnArc a T X Y q ∧ -a*q<X ∧ X<a*q := by
  have hk : 0<T+1 := by omega
  have h := Int.mul_le_mul_of_nonneg_right (show 1≤a by omega) (show 0≤T+1 by omega)
  exact secant a T (T+1) ha hT hk (by omega)

-- Arbitrarily large required denominators, even for one fixed chord.
theorem arbitrarily_large_denominator (a M : Int) (ha : 0<a) (hM : 0<M) :
    ∃ T : Int, 0<T ∧
      (∃ X Y q : Int, OnArc a T X Y q ∧ -a*q<X ∧ X<a*q) ∧
      (∀ X Y q : Int, OnArc a T X Y q → M<q) := by
  let T := a*a*M
  have ha2 := Int.mul_pos ha ha
  have hT : 0<T := Int.mul_pos ha2 hM
  refine ⟨T,hT,rational_exists a T ha hT,?_⟩
  intro X Y q h
  have hden := denominator a T X Y q hT h
  by_cases hq : M<q
  · exact hq
  · have hh := Int.mul_le_mul_of_nonneg_left (show q≤M by omega) (sq_nonneg a)
    change 2*(a*a*M)<a*a*q at hden
    have ht : 0<a*a*M := hT
    omega

end ArcLattice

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



-- Integer cancellation with an explicit inverse modulo the base.
theorem cancel_int_power (p b inv a : Int) (hp : p ≠ 0)
    (hi : b*inv=1+p*a) (k : Nat) (c t : Int)
    (h : c*b=p^k*t) : ∃ q : Int, c=p^k*q := by
  induction k generalizing c t with
  | zero => exact ⟨c,by simp⟩
  | succ k ih =>
    let q := p^k*t*inv-c*a
    have hc : c=p*q := by
      dsimp [q]
      rw [Int.pow_succ] at h
      grind
    have hq : q*b=p^k*t := by
      rw [hc,Int.pow_succ] at h
      apply Int.eq_of_mul_eq_mul_left hp
      grind
    obtain ⟨r,hr⟩ := ih q t hq
    refine ⟨r,?_⟩
    rw [hc,hr,Int.pow_succ]
    grind

theorem sq_nonneg_mul (x : Int) : 0 ≤ x*x := by
  simpa [Int.pow_succ] using Int.sq_nonneg x

theorem norm_nonneg (a : G) : 0 ≤ norm a := by
  unfold norm
  have hr := sq_nonneg_mul a.re
  have hi := sq_nonneg_mul a.im
  omega

theorem norm_pos (a : G) (h : a ≠ ⟨0,0⟩) : 0 < norm a := by
  have hn := norm_nonneg a
  by_cases hz : norm a=0
  · unfold norm at hz
    have hr := sq_nonneg_mul a.re
    have hi := sq_nonneg_mul a.im
    have hr0 : a.re*a.re=0 := by omega
    have hi0 : a.im*a.im=0 := by omega
    have hre : a.re=0 := (Int.mul_eq_zero.mp hr0).elim id id
    have hie : a.im=0 := (Int.mul_eq_zero.mp hi0).elim id id
    exact False.elim (h (geq _ _ hre hie))
  · omega

theorem norm_conj (a : G) : norm (conj a) = norm a := by
  simp [norm,conj]
  grind

theorem mul_comm (a b : G) : mul a b = mul b a := by
  apply geq <;> simp [mul] <;> grind

theorem mul_gadd (a b c : G) : mul a (gadd b c)=gadd (mul a b) (mul a c) := by
  apply geq <;> simp [mul,gadd] <;> grind

theorem mul_scale (a b : G) (c : Int) : mul a (gscale c b)=gscale c (mul a b) := by
  apply geq <;> simp [mul,gscale] <;> grind

theorem mul_cancel_left (a b c : G) (ha : a ≠ ⟨0,0⟩)
    (h : mul a b=mul a c) : b=c := by
  have hn := norm_pos a ha
  have he : mul (conj a) a = ⟨norm a,0⟩ := by
    apply geq <;> simp [mul,conj,norm] <;> grind
  have hh := congrArg (mul (conj a)) h
  rw [←mul_assoc,←mul_assoc,he] at hh
  have hr := congrArg G.re hh
  have hi := congrArg G.im hh
  simp only [mul] at hr hi
  apply geq
  · apply Int.eq_of_mul_eq_mul_left (show norm a ≠ 0 by omega)
    grind
  · apply Int.eq_of_mul_eq_mul_left (show norm a ≠ 0 by omega)
    grind

-- Gaussian cancellation via an explicit Bezout witness, no UFD axiom.
theorem gaussian_cancel_power (p b inv a : G) (hp : p ≠ ⟨0,0⟩)
    (hi : mul b inv=gadd one (mul p a)) (k : Nat) (c t : G)
    (h : mul c b=mul (gp p k) t) : ∃ q : G, c=mul (gp p k) q := by
  induction k generalizing c t with
  | zero =>
    exact ⟨c,by rw [gp_zero,mul_comm, mul_one]⟩
  | succ k ih =>
    let q := gadd (mul (mul (gp p k) t) inv) (gscale (-1) (mul c a))
    have hc : c=mul p q := by
      have hh := congrArg (mul (c)) hi
      rw [←mul_assoc,h,gp_succ] at hh
      have h1 : mul (mul (mul (gp p k) p) t) inv =
          mul p (mul (mul (gp p k) t) inv) := by
        rw [mul_comm (gp p k) p]
        simp only [mul_assoc]
      have h2 : mul c (mul p a)=mul p (mul c a) := by
        rw [←mul_assoc,mul_comm c p,mul_assoc]
      rw [h1,mul_gadd,mul_one,h2] at hh
      dsimp [q]
      rw [mul_gadd,mul_scale]
      apply geq
      · have hh' := congrArg G.re hh
        simp only [gadd,gscale] at hh' ⊢
        grind
      · have hh' := congrArg G.im hh
        simp only [gadd,gscale] at hh' ⊢
        grind
    have hq : mul q b=mul (gp p k) t := by
      apply mul_cancel_left p _ _ hp
      rw [←mul_assoc,←hc,h,gp_succ,mul_comm (gp p k) p,mul_assoc]
    obtain ⟨r,hr⟩ := ih q t hq
    refine ⟨r,?_⟩
    rw [hc,hr,gp_succ,mul_comm (gp p k) p,mul_assoc]

-- An inverse for every power of the conjugate of U modulo U.
theorem conjU_inverse (n : Nat) :
    ∃ a : G, mul (gp (conj U) n) (gp ⟨-1,0⟩ n)=gadd one (mul U a) := by
  induction n with
  | zero => exact ⟨⟨0,0⟩,by decide⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨gadd (gadd a ⟨-1,-1⟩) (mul U (mul a ⟨-1,-1⟩)),?_⟩
    change mul (mul (gp (conj U) n) (conj U)) (mul (gp ⟨-1,0⟩ n) ⟨-1,0⟩) = _
    rw [mul_shuffle,ha]
    change mul (gadd one (mul U a)) ⟨-2,-1⟩ = _
    apply geq <;> simp [mul,gadd,one,U] <;> grind

theorem U_relation_height (n : Nat) (d e : G) (hd : d ≠ ⟨0,0⟩)
    (h : mul d (gp (conj U) n)=mul (gp U n) e) :
    (5:Int)^n ≤ norm d := by
  obtain ⟨a,ha⟩ := conjU_inverse n
  obtain ⟨q,hq⟩ := gaussian_cancel_power U (gp (conj U) n)
    (gp ⟨-1,0⟩ n) a (by decide) ha n d e h
  have hn : norm d=(5:Int)^n*norm q := by
    rw [hq,norm_mul,norm_gp]
    rfl
  have hpos := norm_pos d hd
  exact Int.le_of_dvd hpos ⟨norm q,hn⟩

theorem pow5_le13 (n : Nat) : (5:Int)^n ≤ (13:Int)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Int.pow_succ,Int.pow_succ]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ih (by decide))
      (Int.mul_le_mul_of_nonneg_left (by decide) (Int.pow_nonneg (by decide)))

-- Norm inequality for arbitrary nonzero coefficients of the split vector.
theorem split_relation_norm_bound (n : Nat) (hn : n % 13 = 6)
    (he : n % 2 = 0) (c d e : G)
    (hne : c ≠ ⟨0,0⟩ ∨ d ≠ ⟨0,0⟩ ∨ e ≠ ⟨0,0⟩)
    (hr : gadd (gscale (n:Int) c)
          (gadd (mul d (conj (gp A n))) (mul e (gp B n)))=⟨0,0⟩) :
    (5:Int)^n ≤ norm c ∨ (5:Int)^n ≤ norm d ∨ (5:Int)^n ≤ norm e := by
  let k := n/2
  have hk : n=2*k := by dsimp [k]; omega
  have ha : conj (gp A n)=mul (gp (conj U) n) (gp (conj V) n) := by
    rw [factorA,conj_mul,gp_conj,gp_conj]
  have hb : gp B n=mul (gp U n) (gp (conj V) n) := by
    rw [hk,factorB_even,gp_conj]
  let q := gadd (mul d (gp (conj U) n)) (mul e (gp U n))
  have hf : gscale (n:Int) c=mul (gp (conj V) n) (gscale (-1) q) := by
    rw [ha,hb] at hr
    have hrr := congrArg G.re hr
    have hri := congrArg G.im hr
    dsimp [q]
    apply geq <;> simp [mul,gadd,gscale] at hrr hri ⊢ <;> grind
  by_cases hc : c=⟨0,0⟩
  · have hv : gp (conj V) n ≠ ⟨0,0⟩ := by
      intro hzero
      have hnorm : norm (gp (conj V) n)=(13:Int)^n := by rw [norm_gp]; rfl
      rw [hzero] at hnorm
      have hp : 0<(13:Int)^n := Int.pow_pos (by decide)
      simp [norm] at hnorm
      omega
    have hq : q=⟨0,0⟩ := by
      apply mul_cancel_left (gp (conj V) n) _ _ hv
      have hh := hf
      rw [hc] at hh
      apply geq <;> have h1 := congrArg G.re hh <;> have h2 := congrArg G.im hh <;>
        simp [mul,gscale] at h1 h2 ⊢ <;> grind
    have hd : d ≠ ⟨0,0⟩ := by
      intro hzero
      have he0 : e ≠ ⟨0,0⟩ := by grind
      have hpow : gp U n ≠ ⟨0,0⟩ := by
        intro h0
        have hnorm : norm (gp U n)=(5:Int)^n := by rw [norm_gp]; rfl
        rw [h0] at hnorm
        have hp : 0<(5:Int)^n := Int.pow_pos (by decide)
        simp [norm] at hnorm
        omega
      apply he0
      apply mul_cancel_left (gp U n) _ _ hpow
      rw [mul_comm (gp U n) e]
      have h1 := congrArg G.re hq
      have h2 := congrArg G.im hq
      dsimp [q] at h1 h2
      rw [hzero] at h1 h2
      apply geq <;> simp [gadd,mul] at h1 h2 ⊢ <;> grind
    have hrel : mul d (gp (conj U) n)=mul (gp U n) (gscale (-1) e) := by
      have h1 := congrArg G.re hq
      have h2 := congrArg G.im hq
      dsimp [q] at h1 h2
      apply geq <;> simp [gadd,mul,gscale] at h1 h2 ⊢ <;> grind
    exact Or.inr (Or.inl (U_relation_height n d _ hd hrel))
  · have hnorm := congrArg norm hf
    have hs (r : Int) (a : G) : norm (gscale r a)=r*r*norm a := by
      simp [norm,gscale]
      grind
    rw [hs,norm_mul,norm_gp] at hnorm
    have hV : norm (conj V)=13 := by decide
    rw [hV] at hnorm
    have hn' : ((n:Int) % 13)=6 := by omega
    have hres : ((n:Int)*(n:Int))%13=10 := by
      rw [Int.mul_emod,hn']
      decide
    have hres' : (((n:Int)*(n:Int))*4)%13=1 := by
      rw [Int.mul_emod,hres]
      decide
    have hi : ((n:Int)*(n:Int))*4 = 1+13*((((n:Int)*(n:Int))*4)/13) := by
      have hdiv := Int.emod_add_mul_ediv (((n:Int)*(n:Int))*4) 13
      rw [hres'] at hdiv
      omega
    have hh : norm c * ((n:Int)*(n:Int)) = (13:Int)^n*norm (gscale (-1) q) := by grind
    obtain ⟨r,hr⟩ := cancel_int_power 13 ((n:Int)*(n:Int)) 4 _ (by decide) hi n (norm c) _ hh
    have hbound := Int.le_of_dvd (norm_pos c hc) (show (13:Int)^n ∣ norm c from ⟨r,hr⟩)
    exact Or.inl (Int.le_trans (pow5_le13 n) hbound)



-- The second split contact, now at the Gaussian prime U above 5.
def splitTerm5 (n : Nat) : G :=
  gadd ⟨(n:Int),0⟩
    (gadd (gscale 34 (conj (gp A n))) (mul ⟨4,-1⟩ (conj (gp B n))))

theorem split_contact5 (k : Nat) (hz : newer (2*k) = 0) :
    ∃ c : G, splitTerm5 (2*k) = mul (gp U (2*k)) c := by
  let u := gp U (2*k)
  let v := gp V (2*k)
  refine ⟨gscale (-1) (gadd (gscale 34 v) (mul ⟨4,1⟩ (conj v))),?_⟩
  have ha : gp A (2*k) = mul u v := factorA _
  have hb : gp B (2*k) = mul u (conj v) := factorB_even _
  simp only [newer,ha,hb,mul,conj] at hz
  apply geq <;> simp only [splitTerm5,gadd,gscale,ha,hb,mul,conj] <;> grind

-- An exact comparison, not a floating-point exponential estimate.
theorem n_sq_lt_five (n : Nat) : (n:Int)*(n:Int) < (5:Int)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hz : n=0
    · subst n
      decide
    · have hp : 0 < (n:Int) := by omega
      have ha : (n:Int)+1 ≤ 2*(n:Int) := by omega
      have hb : 0 ≤ (n:Int)+1 := by omega
      have hc : 0 ≤ 2*(n:Int) := by omega
      have h1 := Int.mul_le_mul_of_nonneg_right ha hb
      have h2 := Int.mul_le_mul_of_nonneg_left ha hc
      have h3 : ((n:Int)+1)*((n:Int)+1) ≤ 4*((n:Int)*(n:Int)) := by
        have h4 : (2*(n:Int))*(2*(n:Int))=4*((n:Int)*(n:Int)) := by grind
        omega
      have hpos : 0 < (5:Int)^n := Int.pow_pos (by decide)
      have hs : ((n+1:Nat):Int)=(n:Int)+1 := by omega
      rw [hs,Int.pow_succ]
      omega

def SmallRelation (n : Nat) : Prop :=
  ∃ c d e : G,
    (c ≠ ⟨0,0⟩ ∨ d ≠ ⟨0,0⟩ ∨ e ≠ ⟨0,0⟩) ∧
    norm c ≤ (n:Int)*(n:Int) ∧ norm d ≤ (n:Int)*(n:Int) ∧
    norm e ≤ (n:Int)*(n:Int) ∧
    gadd (gscale (n:Int) c)
          (gadd (mul d (conj (gp A n))) (mul e (gp B n)))=⟨0,0⟩

theorem no_small_relation_on_gate (n : Nat) (h13 : n%13=6)
    (he : n%2=0) : ¬ SmallRelation n := by
  rintro ⟨c,d,e,hne,hc,hd,hf,hr⟩
  have h := split_relation_norm_bound n h13 he c d e hne hr
  have hlt := n_sq_lt_five n
  rcases h with h | h | h <;> omega

theorem zero_no_small_relation (n : Nat) (hz : newer n=0) :
    ¬ SmallRelation n := by
  have hg := new_gate n hz
  exact no_small_relation_on_gate n (split_gates n hz).2 (by omega)

theorem rectangle_no_small_relation (n : Nat) (hg : n%48=4)
    (hrect : signedWidth n*signedWidth n=(n:Int)*(n:Int)) :
    ¬ SmallRelation n :=
  zero_no_small_relation n ((rectangle_iff n hg).mp hrect)

theorem both_split_contacts (n : Nat) (hz : newer n=0) :
    (∃ c : G, splitTerm5 n=mul (gp U n) c) ∧
    (∃ c : G, splitTerm n=mul (gp V n) c) := by
  have hg := new_gate n hz
  let k := n/2
  have he : n=2*k := by dsimp [k]; omega
  rw [he] at hz ⊢
  exact ⟨split_contact5 k hz,split_contact k hz⟩

-- Conditional bridge: to close the global proof it suffices to construct
-- this independent small relation from the rectangular zero condition.
-- The construction is NOT assumed in any preceding theorem.
theorem global_of_rectangle_relation
    (bridge : ∀ n : Nat, n%3120=2164 →
      signedWidth n*signedWidth n=(n:Int)*(n:Int) → SmallRelation n) :
    ∀ n : Nat, newer n ≠ 0 := by
  intro n hz
  have hg := new_gate n hz
  have hr := (rectangle_iff n hg).mpr hz
  exact rectangle_no_small_relation n hg hr (bridge n (crt_gate n hz) hr)



set_option maxHeartbeats 100000
-- Reflected rectangle: all coordinates remain integer, without radicals.
def Pcoord (n : Nat) : G := gscale 34 (gp A n)
def Qcoord (n : Nat) : G := mul ⟨4,1⟩ (gp B n)
def chord (n : Nat) : Int := (Pcoord n).re+(Qcoord n).re
def vertMinus (n : Nat) : Int := (Pcoord n).im-(Qcoord n).im
def vertPlus (n : Nat) : Int := (Pcoord n).im+(Qcoord n).im

theorem chord_width (n : Nat) : signedWidth n=2*chord n := by
  simp [signedWidth,chord,Pcoord,Qcoord,gscale,mul]
  grind

theorem reflected_norms (n : Nat) :
    norm (Pcoord n)=1156*(65:Int)^n ∧ norm (Qcoord n)=17*(65:Int)^n := by
  have ha : norm (gp A n)=(65:Int)^n := by rw [norm_gp]; rfl
  have hb : norm (gp B n)=(65:Int)^n := by rw [norm_gp]; rfl
  constructor
  · have hs : norm (Pcoord n)=1156*norm (gp A n) := by
      simp [norm,Pcoord,gscale]
      grind
    rw [hs,ha]
  · unfold Qcoord
    rw [norm_mul,hb]
    rfl

theorem reflected_squares (n : Nat) :
    vertPlus n*vertPlus n-vertMinus n*vertMinus n=
      4*(Pcoord n).im*(Qcoord n).im := by
  simp [vertMinus,vertPlus]
  grind

theorem reflected_circle_sum (n : Nat) :
    (chord n*chord n+vertMinus n*vertMinus n)+
      (chord n*chord n+vertPlus n*vertPlus n)=
      2346*(65:Int)^n+4*(Pcoord n).re*(Qcoord n).re := by
  have h := reflected_norms n
  rcases h with ⟨h1,h2⟩
  simp only [norm] at h1 h2
  simp only [chord,vertMinus,vertPlus]
  grind

-- Uniform growth bound. n^4 < 65^n, since n^2 < 5^n.
theorem pow25_le65 (n : Nat) : (25:Int)^n ≤ (65:Int)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Int.pow_succ,Int.pow_succ]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ih (by decide))
      (Int.mul_le_mul_of_nonneg_left (by decide) (Int.pow_nonneg (by decide)))

theorem power_square (b : Int) (n : Nat) : b^n*b^n=(b*b)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Int.pow_succ]
    rw [←ih]
    grind

theorem square_lt_of_nonneg (a b : Int) (ha : 0≤a) (hab : a<b) :
    a*a<b*b := by
  have hdiff : 0<b-a := by omega
  have hsum : 0<b+a := by omega
  have h := Int.mul_pos hdiff hsum
  have he : (b-a)*(b+a)=b*b-a*a := by grind
  omega

theorem square_le_of_nonneg (a b : Int) (ha : 0≤a) (hab : a≤b) :
    a*a≤b*b := by
  by_cases h : a=b
  · rw [h]
    omega
  · exact Int.le_of_lt (square_lt_of_nonneg a b ha (by omega))

theorem n_fourth_lt65 (n : Nat) :
    ((n:Int)*(n:Int))*((n:Int)*(n:Int)) < (65:Int)^n := by
  have h := square_lt_of_nonneg ((n:Int)*(n:Int)) ((5:Int)^n)
      (sq_nonneg_mul (n:Int)) (n_sq_lt_five n)
  rw [power_square] at h
  exact Int.lt_of_lt_of_le h (pow25_le65 n)

-- Isolate algebraic identities before using linear inequalities.
theorem chord_balance (x v n : Int) (h : 2*(x+v)+n=0) :
    4*x*x+(2*x+4*v)*(2*x+4*v)=2*n*n+8*v*v := by grind

theorem ordinate_balance (y w : Int) :
    7*((y+w)*(y+w))=6*y*y-42*w*w+(y+7*w)*(y+7*w) ∧
    7*((y-w)*(y-w))=6*y*y-42*w*w+(y-7*w)*(y-7*w) := by
  constructor <;> grind

-- At a zero the first ordinate dominates the second. Work with squared
-- quantities, thus no real-number or square-root library is needed.
theorem zero_vertical_dominates (n : Nat) (hz : newer n=0) :
    784*(65:Int)^n < vertMinus n*vertMinus n ∧
    784*(65:Int)^n < vertPlus n*vertPlus n := by
  let R : Int := (65:Int)^n
  let x := (Pcoord n).re
  let y := (Pcoord n).im
  let v := (Qcoord n).re
  let w := (Qcoord n).im
  have hR : 0 < R := Int.pow_pos (by decide)
  have h4 := n_fourth_lt65 n
  change ((n:Int)*(n:Int))*((n:Int)*(n:Int)) < R at h4
  have hg := new_gate n hz
  have hn : 0 < (n:Int) := by omega
  have hn2 : 1 ≤ (n:Int)*(n:Int) := by
    have hh := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (n:Int) by omega) (show 0 ≤ (n:Int) by omega)
    omega
  have hnR : (n:Int)*(n:Int) < R := by
    have h := Int.mul_le_mul_of_nonneg_left hn2 (sq_nonneg_mul (n:Int))
    omega
  have hnrm := reflected_norms n
  rcases hnrm with ⟨hP,hQ⟩
  change x*x+y*y=1156*R at hP
  change v*v+w*w=17*R at hQ
  have hwidth := chord_width n
  have hwid := width_relation n
  rw [hz,hwidth] at hwid
  change 0=2*(x+v)+(n:Int) at hwid
  have hv := sq_nonneg_mul v
  have hw := sq_nonneg_mul w
  have hvR : v*v≤17*R := by omega
  have hh := sq_nonneg_mul (2*x+4*v)
  have hb := chord_balance x v (n:Int) (by omega)
  simp only [Int.mul_assoc] at hb
  have hx : x*x≤36*R := by omega
  have hy : 1120*R≤y*y := by omega
  have hwy : w*w≤17*R := by omega
  have hmix1 := sq_nonneg_mul (y+7*w)
  have hmix2 := sq_nonneg_mul (y-7*w)
  have ho := ordinate_balance y w
  simp only [Int.mul_assoc] at ho
  change 784*R<(y-w)*(y-w) ∧ 784*R<(y+w)*(y+w)
  omega

-- Exact original half-chord, not an independently chosen width.
theorem zero_chord (n : Nat) (hz : newer n=0) :
    2*chord n=-(n:Int) := by
  have h := width_relation n
  rw [hz,chord_width] at h
  omega

theorem zero_arc_scale (n : Nat) (hz : newer n=0)
    (T : Int) (hT : 0<T)
    (ht : T*T=vertMinus n*vertMinus n ∨
          T*T=vertPlus n*vertPlus n) :
    28*(65:Int)^(n/2)<T := by
  have hgate := new_gate n hz
  have hN : n=2*(n/2) := by omega
  have hr := zero_vertical_dominates n hz
  have hs : 784*(65:Int)^n<T*T := by
    rcases ht with ht|ht <;> rw [ht] <;> omega
  let r : Int := (65:Int)^(n/2)
  have hp : 0<r := Int.pow_pos (by decide)
  have he : r*r=(65:Int)^n := by
    dsimp [r]
    rw [←Int.pow_add]
    congr 1
    omega
  by_cases h : 28*r<T
  · exact h
  · have hh := square_le_of_nonneg T (28*r) (by omega) (by omega)
    have hscale : (28*r)*(28*r)=784*(r*r) := by grind
    omega

theorem zero_arc_denominator (n : Nat) (hz : newer n=0)
    (T X Y q : Int) (hT : 0<T)
    (ht : T*T=vertMinus n*vertMinus n ∨
          T*T=vertPlus n*vertPlus n)
    (harc : ArcLattice.OnArc (-(chord n)) T X Y q) :
    224*(65:Int)^(n/2)<(n:Int)*(n:Int)*q := by
  have hscale := zero_arc_scale n hz T hT ht
  have hden := ArcLattice.denominator _ _ _ _ _ hT harc
  have hc := zero_chord n hz
  have hsq : (n:Int)*(n:Int)=4*(-chord n)*(-chord n) := by grind
  have hprod : (n:Int)*(n:Int)*q=4*((-chord n)*(-chord n)*q) := by
    rw [hsq]
    grind
  omega


-- A small rational denominator is impossible at a zero of the original recurrence.
theorem zero_arc_no_small_q (n : Nat) (hz : newer n=0)
    (T X Y q : Int) (hT : 0<T)
    (ht : T*T=vertMinus n*vertMinus n ∨ T*T=vertPlus n*vertPlus n)
    (harc : ArcLattice.OnArc (-(chord n)) T X Y q) :
    (n:Int)*(n:Int)<q := by
  have hg := new_gate n hz
  let k := n/2
  have he : (n:Int)=2*(k:Int) := by dsimp [k]; omega
  have hk := n_fourth_lt65 k
  have hp : 0<(65:Int)^k := Int.pow_pos (by decide)
  have hn4 : ((n:Int)*(n:Int))*((n:Int)*(n:Int)) =
      16*((k:Int)*(k:Int)*((k:Int)*(k:Int))) := by rw [he]; grind
  have hden := zero_arc_denominator n hz T X Y q hT ht harc
  change 224*(65:Int)^k<(n:Int)*(n:Int)*q at hden
  by_cases hh : (n:Int)*(n:Int)<q
  · exact hh
  · have hq : q≤(n:Int)*(n:Int) := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hq (sq_nonneg_mul (n:Int))
    omega

theorem zero_arc_rational_exists (n : Nat) (hz : newer n=0) (T : Int) (hT : 0<T) :
    ∃ X Y q : Int, ArcLattice.OnArc (-(chord n)) T X Y q ∧
      -(-(chord n))*q<X ∧ X<(-(chord n))*q := by
  have hc := zero_chord n hz
  have hg := new_gate n hz
  exact ArcLattice.rational_exists _ T (by omega) hT

-- Conditional closing bridge, no new assumption in any preceding theorem.
theorem global_of_small_arc
    (bridge : ∀ n : Nat, n%3120=2164 →
      signedWidth n*signedWidth n=(n:Int)*(n:Int) →
      ∃ T X Y q : Int, 0<T ∧
        (T*T=vertMinus n*vertMinus n ∨ T*T=vertPlus n*vertPlus n) ∧
        ArcLattice.OnArc (-(chord n)) T X Y q ∧ q≤(n:Int)*(n:Int)) :
    ∀ n : Nat, newer n≠0 := by
  intro n hz
  have hgate := new_gate n hz
  have hrect := (rectangle_iff n hgate).mpr hz
  obtain ⟨T,X,Y,q,hT,ht,harc,hq⟩ := bridge n (crt_gate n hz) hrect
  have h := zero_arc_no_small_q n hz T X Y q hT ht harc
  omega


-- General finite phase propagation for arbitrary starting exponent and period.
theorem phase_general (p : Int) (a : G) (r L : Nat)
    (h : Cong p (gp a (r+L)) (gp a r)) (k : Nat) :
    Cong p (gp a (r+L*k)) (gp a r) := by
  induction k with
  | zero => exact ⟨0,0,by simp,by simp⟩
  | succ k ih =>
    have he : r+L*(k+1) = (r+L*k)+L := by
      rw [Nat.mul_succ,Nat.add_assoc]
    rw [he,gp_add]
    apply cong_trans p _ (mul (gp a r) (gp a L)) _
    · exact cong_mul_right p _ _ _ ih
    · rw [←gp_add]
      exact h

theorem cong_add (p : Int) (a b c d : G) (ha : Cong p a b) (hc : Cong p c d) :
    Cong p (gadd a c) (gadd b d) := by
  obtain ⟨x,y,hx,hy⟩ := ha
  obtain ⟨r,s,hr,hs⟩ := hc
  refine ⟨x+r,y+s,?_,?_⟩ <;> simp [gadd,hx,hy] <;> grind

theorem cong_scale (p l : Int) (a b : G) (h : Cong p a b) :
    Cong p (gscale l a) (gscale l b) := by
  obtain ⟨x,y,hx,hy⟩ := h
  refine ⟨l*x,l*y,?_,?_⟩ <;> simp [gscale,hx,hy] <;> grind

theorem cong_mul_left (p : Int) (a b c : G) (h : Cong p a b) :
    Cong p (mul c a) (mul c b) := by
  rw [mul_comm c a,mul_comm c b]
  exact cong_mul_right p a b c h

theorem cong_norm (p : Int) (a b : G) (h : Cong p a b) :
    ∃ q : Int, norm a=norm b+p*q := by
  obtain ⟨x,y,hx,hy⟩ := h
  refine ⟨2*b.re*x+2*b.im*y+p*(x*x+y*y),?_⟩
  simp only [norm,hx,hy]
  grind

def bracket5 (n : Nat) : G :=
  gadd (gscale 34 (gp V n)) (mul ⟨4,1⟩ (gp (conj V) n))
def bracket13 (n : Nat) : G :=
  gadd (gscale 34 (gp U n)) (mul ⟨4,-1⟩ (gp (conj U) n))

theorem V25 (k : Nat) : Cong 25 (gp V (4+20*k)) (gp V 4) :=
  phase_general 25 V 4 20
    ⟨((gp V 24).re-(gp V 4).re)/25,((gp V 24).im-(gp V 4).im)/25,by decide,by decide⟩ k
theorem Vbar25 (k : Nat) : Cong 25 (gp (conj V) (4+20*k)) (gp (conj V) 4) :=
  phase_general 25 (conj V) 4 20
    ⟨((gp (conj V) 24).re-(gp (conj V) 4).re)/25,((gp (conj V) 24).im-(gp (conj V) 4).im)/25,by decide,by decide⟩ k
theorem U13 (k : Nat) : Cong 13 (gp U (4+12*k)) (gp U 4) :=
  phase_general 13 U 4 12
    ⟨((gp U 16).re-(gp U 4).re)/13,((gp U 16).im-(gp U 4).im)/13,by decide,by decide⟩ k
theorem Ubar13 (k : Nat) : Cong 13 (gp (conj U) (4+12*k)) (gp (conj U) 4) :=
  phase_general 13 (conj U) 4 12
    ⟨((gp (conj U) 16).re-(gp (conj U) 4).re)/13,((gp (conj U) 16).im-(gp (conj U) 4).im)/13,by decide,by decide⟩ k

theorem bracket5_norm_residue (n : Nat) (hg : n%20=4) :
    norm (bracket5 n)%25=15 := by
  have he : n=4+20*(n/20) := by omega
  rw [he]
  have hc : Cong 25 (bracket5 (4+20*(n/20))) (bracket5 4) :=
    cong_add 25 _ _ _ _ (cong_scale 25 34 _ _ (V25 (n/20)))
      (cong_mul_left 25 _ _ ⟨4,1⟩ (Vbar25 (n/20)))
  obtain ⟨q,hq⟩ := cong_norm 25 _ _ hc
  have hb : norm (bracket5 4)%25=15 := by decide
  omega

theorem bracket13_norm_residue (n : Nat) (hg : n%12=4) :
    norm (bracket13 n)%13=3 := by
  have he : n=4+12*(n/12) := by omega
  rw [he]
  have hc : Cong 13 (bracket13 (4+12*(n/12))) (bracket13 4) :=
    cong_add 13 _ _ _ _ (cong_scale 13 34 _ _ (U13 (n/12)))
      (cong_mul_left 13 _ _ ⟨4,-1⟩ (Ubar13 (n/12)))
  obtain ⟨q,hq⟩ := cong_norm 13 _ _ hc
  have hb : norm (bracket13 4)%13=3 := by decide
  omega

-- Exact reflected identities with explicit quotients, rather than mere divisibility.
theorem contact5_identity (k : Nat) (hz : newer (2*k)=0) :
    splitTerm5 (2*k)=mul (gp U (2*k)) (gscale (-1) (bracket5 (2*k))) := by
  let u := gp U (2*k)
  let v := gp V (2*k)
  have ha : gp A (2*k) = mul u v := factorA _
  have hb : gp B (2*k) = mul u (conj v) := factorB_even _
  simp only [newer,ha,hb,mul,conj] at hz
  simp only [bracket5,gp_conj]
  apply geq <;> simp only [splitTerm5,gadd,gscale,ha,hb,mul,conj] <;> grind

theorem contact13_identity (k : Nat) (hz : newer (2*k)=0) :
    splitTerm (2*k)=mul (gp V (2*k)) (gscale (-1) (bracket13 (2*k))) := by
  let u := gp U (2*k)
  let v := gp V (2*k)
  have ha : gp A (2*k) = mul u v := factorA _
  have hb : gp B (2*k) = mul u (conj v) := factorB_even _
  simp only [newer,ha,hb,mul,conj] at hz
  simp only [bracket13,gp_conj]
  apply geq <;> simp only [splitTerm,gadd,gscale,ha,hb,mul,conj] <;> grind

theorem norm_neg_scale (a : G) : norm (gscale (-1) a)=norm a := by
  simp [norm,gscale]
  grind

-- Norm contact orders exactly n+1 and n, with the remaining unit explicit.
theorem exact_norm_contacts (n : Nat) (hz : newer n=0) :
    (∃ q : Int, norm (splitTerm5 n)=(5:Int)^(n+1)*q ∧ q%5=3) ∧
    (∃ q : Int, norm (splitTerm n)=(13:Int)^n*q ∧ q%13=3) := by
  have hg := new_gate n hz
  have hs := split_gates n hz
  have h20 : n%20=4 := by omega
  have h12 : n%12=4 := by omega
  have he : n=2*(n/2) := by omega
  have hz' : newer (2*(n/2))=0 := by rw [←he]; exact hz
  have h5 := contact5_identity (n/2) hz'
  have h13 := contact13_identity (n/2) hz'
  rw [←he] at h5 h13
  have h5norm : norm (splitTerm5 n)=(5:Int)^n*norm (bracket5 n) := by
    rw [h5,norm_mul,norm_gp,norm_neg_scale]
    rfl
  have h13norm : norm (splitTerm n)=(13:Int)^n*norm (bracket13 n) := by
    rw [h13,norm_mul,norm_gp,norm_neg_scale]
    rfl
  have hres5 := bracket5_norm_residue n h20
  have hres13 := bracket13_norm_residue n h12
  let q := norm (bracket5 n)/5
  have hq : norm (bracket5 n)=5*q ∧ q%5=3 := by dsimp [q]; omega
  constructor
  · refine ⟨q,?_,hq.2⟩
    rw [h5norm,hq.1,Int.pow_succ]
    grind
  · exact ⟨norm (bracket13 n),h13norm,hres13⟩

-- Explicit nondivisibility at the next power (no definition of infinite valuation needed).
theorem not_next_power (p u : Int) (_hp : p≠0) (k : Nat)
    (hpow : p^k≠0) (hu : u%p≠0) :
    ¬ (p^(k+1) ∣ p^k*u) := by
  rintro ⟨q,hq⟩
  rw [Int.pow_succ,Int.mul_assoc] at hq
  have he := Int.eq_of_mul_eq_mul_left hpow hq
  apply hu
  rw [he,Int.mul_emod]
  simp

theorem exact_norm_not_next (n : Nat) (hz : newer n=0) :
    ¬ ((5:Int)^(n+2) ∣ norm (splitTerm5 n)) ∧
    ¬ ((13:Int)^(n+1) ∣ norm (splitTerm n)) := by
  obtain ⟨⟨q,hq,hqmod⟩,⟨r,hr,hrmod⟩⟩ := exact_norm_contacts n hz
  constructor
  · rw [hq]
    exact not_next_power 5 q (by decide) (n+1)
      (by have h : 0<(5:Int)^(n+1) := Int.pow_pos (by decide); omega) (by omega)
  · rw [hr]
    exact not_next_power 13 r (by decide) n
      (by have h : 0<(13:Int)^n := Int.pow_pos (by decide); omega) (by omega)


set_option maxHeartbeats 150000

-- Negative-index numerator (the true extension is reverseN j / 65^j - j).
def reverseN (j : Nat) : Int :=
  68*(gp A j).re+8*(gp B j).re+2*(gp B j).im

theorem tail_phase (p : Int) (a : G) (L j : Nat) (hj : 0<j)
    (h : Cong p (gp a (1+L)) (gp a 1)) :
    Cong p (gp a j) (gp a (1+(j-1)%L)) := by
  let k := (j-1)/L
  let r := (j-1)%L
  have he : j=(1+L*k)+r := by
    have hh := Nat.mod_add_div (j-1) L
    dsimp [k,r]
    omega
  have hc := phase_general p a 1 L h k
  have hd := cong_mul_right p _ _ (gp a r) hc
  rw [←gp_add,←gp_add,←he] at hd
  exact hd

theorem reverse_mod5 (j : Nat) (hj : 0<j) (hz : reverseN j%5=0) :
    j%4=0 := by
  have ha := tail_phase 5 A 4 j hj
    ⟨((gp A 5).re-(gp A 1).re)/5,((gp A 5).im-(gp A 1).im)/5,by decide,by decide⟩
  have hb := tail_phase 5 B 4 j hj
    ⟨((gp B 5).re-(gp B 1).re)/5,((gp B 5).im-(gp B 1).im)/5,by decide,by decide⟩
  obtain ⟨x,y,hx,hy⟩ := ha
  obtain ⟨z,w,hz1,hw⟩ := hb
  have h : reverseN (1+(j-1)%4)%5=0 := by
    simp only [reverseN,hx,hz1,hw] at hz
    unfold reverseN
    omega
  have table : ∀ r : Fin 4, reverseN (1+r.val)%5=0 → r.val=3 := by decide
  have hr := table ⟨(j-1)%4,by omega⟩ h
  change (j-1)%4=3 at hr
  omega

theorem reverse_mod13 (j : Nat) (hj : 0<j) (hz : reverseN j%13=0) :
    j%12=3 := by
  have ha := tail_phase 13 A 12 j hj
    ⟨((gp A 13).re-(gp A 1).re)/13,((gp A 13).im-(gp A 1).im)/13,by decide,by decide⟩
  have hb := tail_phase 13 B 12 j hj
    ⟨((gp B 13).re-(gp B 1).re)/13,((gp B 13).im-(gp B 1).im)/13,by decide,by decide⟩
  obtain ⟨x,y,hx,hy⟩ := ha
  obtain ⟨z,w,hz1,hw⟩ := hb
  have h : reverseN (1+(j-1)%12)%13=0 := by
    simp only [reverseN,hx,hz1,hw] at hz
    unfold reverseN
    omega
  have table : ∀ r : Fin 12, reverseN (1+r.val)%13=0 → r.val=2 := by decide
  have hr := table ⟨(j-1)%12,by omega⟩ h
  change (j-1)%12=2 at hr
  omega

theorem reverse_no_common_factor (j : Nat) (hj : 0<j) :
    ¬ (reverseN j%5=0 ∧ reverseN j%13=0) := by
  rintro ⟨h5,h13⟩
  have a := reverse_mod5 j hj h5
  have b := reverse_mod13 j hj h13
  omega

theorem negative_no_zero (j : Nat) (hj : 0<j) :
    reverseN j ≠ (j:Int)*(65:Int)^j := by
  intro hz
  apply reverse_no_common_factor j hj
  cases j with
  | zero => omega
  | succ k =>
    rw [hz,Int.pow_succ]
    constructor
    · rw [Int.mul_emod,Int.mul_emod ((65:Int)^k) 65 5]
      simp
    · rw [Int.mul_emod,Int.mul_emod ((65:Int)^k) 65 13]
      simp

-- The two split contacts are precisely the reflected radii at a zero.
theorem contact_geometry (n : Nat) (hz : newer n=0) :
    norm (splitTerm5 n)=chord n*chord n+vertPlus n*vertPlus n ∧
    norm (splitTerm n)=chord n*chord n+vertMinus n*vertMinus n := by
  have hc := zero_chord n hz
  simp only [chord,Pcoord,Qcoord,gscale,mul] at hc
  constructor <;> simp [norm,splitTerm5,splitTerm,gadd,gscale,conj,mul,
    chord,vertPlus,vertMinus,Pcoord,Qcoord] <;> grind

-- Arithmetic contact conditions on the reflected squared radii, with exact units.
theorem reflected_exact_contacts (n : Nat) (hz : newer n=0) :
    (∃ q : Int, chord n*chord n+vertPlus n*vertPlus n=(5:Int)^(n+1)*q ∧ q%5=3) ∧
    (∃ r : Int, chord n*chord n+vertMinus n*vertMinus n=(13:Int)^n*r ∧ r%13=3) := by
  have hg := contact_geometry n hz
  have h := exact_norm_contacts n hz
  rw [hg.1,hg.2] at h
  exact h

theorem reverse_difference (n : Nat) :
    reverseN n+(n:Int)-newer n=4*(gp B n).im := by
  simp [reverseN,newer]
  omega

theorem zero_reverse_readout (n : Nat) (hz : newer n=0) :
    reverseN n=4*(gp B n).im-(n:Int) := by
  have h := reverse_difference n
  rw [hz] at h
  omega


-- Exact signed residues of the original orbit on the forward gate.
theorem forward_phase13 (n : Nat) (hg : n%48=4) :
    (gp A n).im%13=1 ∧ (gp B n).re%13=7 ∧
    (gp B n).im%13=4 := by
  let k := n/48
  have he : n=4+48*k := by dsimp [k]; omega
  rw [he]
  obtain ⟨a,b,ha,hb⟩ := phaseA13 k
  obtain ⟨c,d,hc,hd⟩ := phaseB13 k
  have hA : (gp A 4).im=2016 := by decide
  have hB : (gp B 4).re=-2047 := by decide
  have hBi : (gp B 4).im=3696 := by decide
  rw [hb,hc,hd,hA,hB,hBi]
  omega

theorem reverse_unit_at_zero (n : Nat) (hz : newer n=0) :
    reverseN n%13=10 := by
  have h := zero_reverse_readout n hz
  have hp := forward_phase13 n (new_gate n hz)
  have hn := (split_gates n hz).2
  rw [h]
  omega

-- Recover signs of an integer square root by a nonzero residue.
theorem square_residue_unique (x y r : Int)
    (hx : x%13=r) (hy : y%13=r) (hr : 0<r) (_hr' : r<13)
    (hs : x*x=y*y) : x=y := by
  have hp : (x-y)*(x+y)=0 := by grind
  rcases Int.mul_eq_zero.mp hp with h|h
  · omega
  · omega

-- Inverse readout: the reflected observation and n determine the two
-- original Gaussian powers uniquely, provided the forward zero condition
-- and phase residues hold. This does not construct an independent observation.
theorem inverse_reflection_unique (n : Nat) (hz : newer n=0)
    (a b c d : Int)
    (hA : a*a+b*b=(65:Int)^n)
    (hB : c*c+d*d=(65:Int)^n)
    (hF : 68*a+8*c-2*d+(n:Int)=0)
    (hR : 68*a+8*c+2*d=reverseN n)
    (hc : c%13=7) (hb : b%13=1) :
    a=(gp A n).re ∧ b=(gp A n).im ∧
    c=(gp B n).re ∧ d=(gp B n).im := by
  have hp := forward_phase13 n (new_gate n hz)
  have hrev := zero_reverse_readout n hz
  have hd : d=(gp B n).im := by omega
  have haN : norm (gp A n)=(65:Int)^n := by rw [norm_gp]; rfl
  have hbN : norm (gp B n)=(65:Int)^n := by rw [norm_gp]; rfl
  unfold norm at haN hbN
  rw [hd] at hB
  have hcs : c*c=(gp B n).re*(gp B n).re := by omega
  have hce := square_residue_unique c (gp B n).re 7 hc hp.2.1 (by decide) (by decide) hcs
  have hf := hz
  unfold newer at hf
  rw [hd,hce] at hF
  have hae : a=(gp A n).re := by omega
  rw [hae] at hA
  have hbs : b*b=(gp A n).im*(gp A n).im := by omega
  have hbe := square_residue_unique b (gp A n).im 1 hb hp.1 (by decide) (by decide) hbs
  exact ⟨hae,hbe,hce,hd⟩

-- A genuine reverse zero would require a 13-divisible numerator, whereas
-- every reflected numerator on the positive zero gate is a 13-adic unit.
theorem reverse_transfer_obstruction (n : Nat) (hz : newer n=0)
    (k l : Int) (hk : k%13≠0) :
    k*reverseN n+13*l≠0 := by
  intro h
  have hu := reverse_unit_at_zero n hz
  have he : (k*reverseN n)%13=0 := by omega
  rw [Int.mul_emod,hu] at he
  omega


-- Exponential scale of the imaginary coordinate at a hypothetical zero.
-- On the gate the radius is integral. Its nonzero imaginary coordinate
-- cannot have modulus <= n, even though the forward weighted sum is -n.
theorem zero_imaginary_large (n : Nat) (hz : newer n=0) :
    (gp B n).im < -(n:Int) ∨ (n:Int)<(gp B n).im := by
  let k := n/2
  let R : Int := (65:Int)^k
  let c := (gp B n).re
  let d := (gp B n).im
  have hg := new_gate n hz
  have he : n=2*k := by dsimp [k]; omega
  have hidx := crt_gate n hz
  have hk : 1082≤k := by dsimp [k]; omega
  have hpos : 0<R := Int.pow_pos (by decide)
  have hN : c*c+d*d=R*R := by
    have h : norm (gp B n)=(65:Int)^n := by rw [norm_gp]; rfl
    change c*c+d*d=(65:Int)^n at h
    rw [he] at h
    rw [show 2*k=k+k by omega,Int.pow_add] at h
    exact h
  have hd0 : d≠0 := by
    have h := (forward_phase13 n hg).2.2
    change d%13=4 at h
    omega
  have hdpos : 0<d*d := by
    have h := sq_nonneg_mul d
    have hn : d*d≠0 := by
      intro hh
      exact hd0 ((Int.mul_eq_zero.mp hh).elim id id)
    omega
  have hc : -R<c ∧ c<R := by
    constructor
    · by_cases h : -R<c
      · exact h
      · have hh := square_le_of_nonneg R (-c) (by omega) (by omega)
        have hsq : (-c)*(-c)=c*c := by grind
        omega
    · by_cases h : c<R
      · exact h
      · have hh := square_le_of_nonneg R c (by omega) (by omega)
        omega
  have hc2 : c*c≤(R-1)*(R-1) := by
    by_cases h : 0≤c
    · exact square_le_of_nonneg c (R-1) h (by omega)
    · have hh := square_le_of_nonneg (-c) (R-1) (by omega) (by omega)
      have hsq : (-c)*(-c)=c*c := by grind
      omega
  have hR : (n:Int)*(n:Int)<R := by
    have h4 := n_fourth_lt65 k
    change ((k:Int)*(k:Int))*((k:Int)*(k:Int))<R at h4
    have hk' : (2:Int)≤(k:Int) := by omega
    have h2 := square_le_of_nonneg 2 (k:Int) (by decide) hk'
    have h4' := Int.mul_le_mul_of_nonneg_right h2 (sq_nonneg_mul (k:Int))
    have hn : (n:Int)*(n:Int)=4*((k:Int)*(k:Int)) := by rw [he]; simp only [Int.natCast_mul]; grind
    omega
  have hdiff : (R-1)*(R-1)=R*R-2*R+1 := by grind
  have hdlarge : (n:Int)*(n:Int)<d*d := by omega
  by_cases h : d < -(n:Int)
  · exact Or.inl h
  · right
    by_cases h' : (n:Int)<d
    · exact h'
    · have hh : d*d≤(n:Int)*(n:Int) := by
        by_cases hd : 0≤d
        · exact square_le_of_nonneg d (n:Int) hd (by omega)
        · have hh := square_le_of_nonneg (-d) (n:Int) (by omega) (by omega)
          have hsq : (-d)*(-d)=d*d := by grind
          omega
      omega

theorem reverse_far_at_zero (n : Nat) (hz : newer n=0) :
    reverseN n < -5*(n:Int) ∨ 3*(n:Int)<reverseN n := by
  have h := zero_reverse_readout n hz
  rcases zero_imaginary_large n hz with h'|h'
  · left; omega
  · right; omega


-- Reflected observation after h forward rotation steps, as a linear form
-- in the original four integer coordinates.
def shiftedReverse (h : Nat) (a b c d : Int) : Int :=
  let p := gp A h
  let q := gp B h
  68*(a*p.re-b*p.im)+8*(c*q.re-d*q.im)+2*(c*q.im+d*q.re)

theorem shifted_reverse_eval (n h : Nat) :
    reverseN (n+h)=shiftedReverse h (gp A n).re (gp A n).im
      (gp B n).re (gp B n).im := by
  simp [reverseN,gp_add,mul,shiftedReverse]

-- Exact rational shift-polynomial readout of the original forward observation.
theorem inverse_shift_linear (a b c d : Int) :
    80600*shiftedReverse 0 a b c d+
    3593*shiftedReverse 1 a b c d-
    332*shiftedReverse 2 a b c d+
    9*shiftedReverse 3 a b c d =
      92820*(68*a+8*c-2*d) := by
  simp [shiftedReverse,gp,mul,one,A,B]
  grind

theorem inverse_shift_operator (n : Nat) :
    80600*reverseN n+3593*reverseN (n+1)-332*reverseN (n+2)+
      9*reverseN (n+3)+92820*(n:Int)=92820*newer n := by
  have hh := inverse_shift_linear (gp A n).re (gp A n).im (gp B n).re (gp B n).im
  rw [←shifted_reverse_eval n 0,←shifted_reverse_eval n 1,
      ←shifted_reverse_eval n 2,←shifted_reverse_eval n 3] at hh
  simp only [Nat.add_zero] at hh
  unfold newer
  omega

theorem inverse_shift_zero_iff (n : Nat) :
    newer n=0 ↔
      80600*reverseN n+3593*reverseN (n+1)-332*reverseN (n+2)+
        9*reverseN (n+3) = -92820*(n:Int) := by
  have h := inverse_shift_operator n
  omega

-- A^h is an idempotent nonreal Gaussian residue modulo 5 for every h>0.
theorem A_im_mod5_positive (h : Nat) (hp : 0<h) :
    (gp A h).im%5=1 := by
  have hphase := tail_phase 5 A 1 h hp
    ⟨((gp A 2).re-(gp A 1).re)/5,((gp A 2).im-(gp A 1).im)/5,by decide,by decide⟩
  obtain ⟨x,y,hx,hy⟩ := hphase
  have hmod : (h-1)%1=0 := by omega
  rw [hmod] at hy
  have hbase : (gp A (1+0)).im=1 := by decide
  rw [hbase] at hy
  omega

-- No single forward shift of the reflection, with nonzero scaling and
-- a correction independent of the four coordinates, maps the entire
-- forward-zero hyperplane to zero. This statement does not assert
-- impossibility on the actual orbit alone.
theorem no_single_shift_transfer (h : Nat) (m scale corr : Int)
    (hs : scale≠0) :
    ¬ (∀ a b c d : Int, 68*a+8*c-2*d+2*m=0 →
      scale*shiftedReverse h a b c d+corr=0) := by
  intro H
  by_cases hh : h=0
  · subst h
    have H1 := H 0 0 0 m (by omega)
    have H2 := H 0 0 1 (m+4) (by omega)
    simp [shiftedReverse,gp,one] at H1 H2
    have hdiff : scale*16=0 := by grind
    exact hs ((Int.mul_eq_zero.mp hdiff).resolve_right (by decide))
  · have H1 := H 0 0 0 m (by omega)
    have H2 := H 0 1 0 m (by omega)
    have hd : shiftedReverse h 0 1 0 m-shiftedReverse h 0 0 0 m =
        -68*(gp A h).im := by simp [shiftedReverse]; grind
    have he : scale*(-68*(gp A h).im)=0 := by grind
    have him : (gp A h).im=0 := by
      have hh' := (Int.mul_eq_zero.mp he).resolve_left hs
      exact (Int.mul_eq_zero.mp hh').resolve_left (by decide)
    have hp := A_im_mod5_positive h (by omega)
    rw [him] at hp
    omega


-- Uniqueness of the integer readout, tested on all four coordinate basis vectors.
theorem inverse_shift_coefficients (p q r s scale : Int)
    (H : ∀ a b c d : Int,
      p*shiftedReverse 0 a b c d+q*shiftedReverse 1 a b c d+
      r*shiftedReverse 2 a b c d+s*shiftedReverse 3 a b c d =
        scale*(68*a+8*c-2*d)) :
    ∃ k : Int, p=80600*k ∧ q=3593*k ∧ r=(-332)*k ∧ s=9*k ∧ scale=92820*k := by
  have ha := H 1 0 0 0
  have hb := H 0 1 0 0
  have hc := H 0 0 1 0
  have hd := H 0 0 0 1
  simp [shiftedReverse,gp,mul,one,A,B] at ha hb hc hd
  have hq : 92820*q=3593*scale := by omega
  let k := 37097*q-1436*scale
  have hk : scale=92820*k := by dsimp [k]; omega
  refine ⟨k,?_,?_,?_,?_,hk⟩ <;> omega

theorem no_three_shift_readout (p q r scale : Int) (hs : scale≠0) :
    ¬ (∀ a b c d : Int,
      p*shiftedReverse 0 a b c d+q*shiftedReverse 1 a b c d+
      r*shiftedReverse 2 a b c d=scale*(68*a+8*c-2*d)) := by
  intro H
  have hh (a b c d : Int) :
      p*shiftedReverse 0 a b c d+q*shiftedReverse 1 a b c d+
      r*shiftedReverse 2 a b c d+0*shiftedReverse 3 a b c d=
        scale*(68*a+8*c-2*d) := by simpa using H a b c d
  obtain ⟨k,_,_,_,hk,hscale⟩ := inverse_shift_coefficients p q r 0 scale hh
  apply hs
  omega


-- A linear correction preserving every integer point of the original
-- forward-zero hyperplane cannot give an independent relation.
-- This does not exclude nonlinear or orbit-specific arguments.
theorem affine_zero_preservation_rigidity (m P Q R S C : Int)
    (H : ∀ a b c d : Int, 68*a+8*c-2*d+2*m=0 →
      P*a+Q*b+R*c+S*d+C=0) :
    Q=0 ∧ P= -34*S ∧ R= -4*S ∧ C= -m*S ∧
    (∀ a b c d : Int, 2*(P*a+Q*b+R*c+S*d+C)=
      -S*(68*a+8*c-2*d+2*m)) := by
  have H0 := H 0 0 0 m (by omega)
  have H1 := H 1 0 0 (m+34) (by omega)
  have H2 := H 0 1 0 m (by omega)
  have H3 := H 0 0 1 (m+4) (by omega)
  simp at H0 H1 H2 H3
  have hQ : Q=0 := by omega
  have hP : P= -34*S := by grind
  have hR : R= -4*S := by grind
  have hC : C= -m*S := by grind
  refine ⟨hQ,hP,hR,hC,?_⟩
  intro a b c d
  rw [hQ,hP,hR,hC]
  grind


set_option maxHeartbeats 150000

-- Product elimination for the two reflected squared radii.
def radPlus (n : Nat) : Int := chord n*chord n+vertPlus n*vertPlus n
def radMinus (n : Nat) : Int := chord n*chord n+vertMinus n*vertMinus n
def reduced5 (n : Nat) : Int := norm (bracket5 n)
def reduced13 (n : Nat) : Int := norm (bracket13 n)

theorem radius_product_algebra (s y w : Int) :
    (s*s+(y+w)*(y+w))*(s*s+(y-w)*(y-w)) =
    (s*s-y*y+w*w)*(s*s-y*y+w*w)+(2*s*y)*(2*s*y) := by
  grind

theorem radius_product_at_zero (n : Nat) (hz : newer n=0) :
    radPlus n*radMinus n=(65:Int)^n*
      (1297321*(65:Int)^n+1156*(n:Int)*(n:Int)+2278*(n:Int)*(Pcoord n).re) := by
  let R : Int := (65:Int)^n
  let x := (Pcoord n).re
  let y := (Pcoord n).im
  let v := (Qcoord n).re
  let w := (Qcoord n).im
  let s := chord n
  have hs : s=x+v := rfl
  have hn := zero_chord n hz
  change 2*s=-(n:Int) at hn
  obtain ⟨hP,hQ⟩ := reflected_norms n
  change x*x+y*y=1156*R at hP
  change v*v+w*w=17*R at hQ
  have hreal : s*s-y*y+w*w=2*s*x-1139*R := by grind
  have hr : s*s-y*y+w*w= -(n:Int)*x-1139*R := by rw [hreal,hn]
  have hi : 2*s*y= -(n:Int)*y := by rw [hn]
  change (s*s+(y+w)*(y+w))*(s*s+(y-w)*(y-w)) =
    R*(1297321*R+1156*(n:Int)*(n:Int)+2278*(n:Int)*x)
  rw [radius_product_algebra,hr,hi]
  calc
    _ = (n:Int)*(n:Int)*(x*x+y*y)+2278*(n:Int)*x*R+1297321*R*R := by grind
    _ = _ := by rw [hP]; grind

theorem norm_factor_product (n : Nat) (hz : newer n=0) :
    radPlus n=(5:Int)^n*reduced5 n ∧ radMinus n=(13:Int)^n*reduced13 n := by
  have he : n=2*(n/2) := by have hg := new_gate n hz; omega
  have hz' : newer (2*(n/2))=0 := by rw [←he]; exact hz
  have h5 := contact5_identity (n/2) hz'
  have h13 := contact13_identity (n/2) hz'
  rw [←he] at h5 h13
  have hg := contact_geometry n hz
  constructor
  · unfold radPlus reduced5
    rw [←hg.1,h5,norm_mul,norm_gp,norm_neg_scale]
    rfl
  · unfold radMinus reduced13
    rw [←hg.2,h13,norm_mul,norm_gp,norm_neg_scale]
    rfl

theorem power_five_thirteen (n : Nat) :
    (5:Int)^n*(13:Int)^n=(65:Int)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [Int.pow_succ]
    rw [←ih]
    grind

theorem reduced_product_at_zero (n : Nat) (hz : newer n=0) :
    reduced5 n*reduced13 n =
      1297321*(65:Int)^n+1156*(n:Int)*(n:Int)+2278*(n:Int)*(Pcoord n).re := by
  have h := radius_product_at_zero n hz
  obtain ⟨h5,h13⟩ := norm_factor_product n hz
  rw [h5,h13] at h
  have hmul :
      ((5:Int)^n*reduced5 n)*((13:Int)^n*reduced13 n) =
        ((5:Int)^n*(13:Int)^n)*(reduced5 n*reduced13 n) := by grind
  rw [hmul,power_five_thirteen] at h
  have hp : 0<(65:Int)^n := Int.pow_pos (by decide)
  exact Int.eq_of_mul_eq_mul_left (by omega) h

-- A polynomial elimination certificate, valid independently of orbit size.
theorem common_norm_elimination (n R x : Int) :
    (2278*n)*(2278*n)*(2346*R-2*n*x-4*x*x)+
      19652*(n*n-76313*R)*(4*n*n-4489*R) =
    (1297321*R+1156*n*n+2278*n*x)*(5189284*R+68*n*n-9112*n*x) := by
  grind

theorem radius_sum_at_zero (n : Nat) (hz : newer n=0) :
    radPlus n+radMinus n =
      2346*(65:Int)^n-2*(n:Int)*(Pcoord n).re-4*(Pcoord n).re*(Pcoord n).re := by
  have h := reflected_circle_sum n
  have hc := zero_chord n hz
  unfold chord at hc
  unfold radPlus radMinus
  grind

-- Any common divisor of the reduced norms divides the explicit resultant.
-- This is a necessary condition, not an upper bound on the index.
theorem common_reduced_divisor (n : Nat) (hz : newer n=0)
    (d : Int) (h5 : d ∣ reduced5 n) (h13 : d ∣ reduced13 n) :
    d ∣ 19652*((n:Int)*(n:Int)-76313*(65:Int)^n)*
      (4*(n:Int)*(n:Int)-4489*(65:Int)^n) := by
  obtain ⟨a,ha⟩ := h5
  obtain ⟨b,hb⟩ := h13
  let R : Int := (65:Int)^n
  let x := (Pcoord n).re
  let t := (5:Int)^n*a+(13:Int)^n*b
  let e := d*a*b
  have hsum := radius_sum_at_zero n hz
  obtain ⟨hf5,hf13⟩ := norm_factor_product n hz
  rw [hf5,hf13,ha,hb] at hsum
  have hs : 2346*R-2*(n:Int)*x-4*x*x=d*t := by
    dsimp [R,x,t]
    grind
  have hp := reduced_product_at_zero n hz
  rw [ha,hb] at hp
  have he : 1297321*R+1156*(n:Int)*(n:Int)+2278*(n:Int)*x=d*e := by
    dsimp [R,x,e]
    grind
  have h := common_norm_elimination (n:Int) R x
  rw [hs,he] at h
  refine ⟨e*(5189284*R+68*(n:Int)*(n:Int)-9112*(n:Int)*x)-
      (2278*(n:Int))*(2278*(n:Int))*t,?_⟩
  change 19652*((n:Int)*(n:Int)-76313*R)*(4*(n:Int)*(n:Int)-4489*R)=_
  grind

-- A divisor of both n and the reduced product must divide a fixed
-- exponential expression supported on 5,13,17,67.
theorem index_product_common_divisor (n : Nat) (hz : newer n=0)
    (d : Int) (hn : d ∣ (n:Int)) (hp : d ∣ reduced5 n*reduced13 n) :
    d ∣ 1297321*(65:Int)^n := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,hb⟩ := hp
  have h := reduced_product_at_zero n hz
  rw [hb] at h
  refine ⟨b-1156*a*(n:Int)-2278*a*(Pcoord n).re,?_⟩
  have h1 : (n:Int)*(n:Int)=d*a*(n:Int) := by rw [←ha]
  have h2 : (n:Int)*(Pcoord n).re=d*a*(Pcoord n).re := by rw [←ha]
  grind


-- Residue propagation through powers, with bounded modular arithmetic.
theorem cong_mul_pair (p : Int) (a b c d : G)
    (h1 : Cong p a b) (h2 : Cong p c d) :
    Cong p (mul a c) (mul b d) :=
  cong_trans p _ (mul b c) _ (cong_mul_right p a b c h1)
    (cong_mul_left p c d b h2)

theorem cong_refl (p : Int) (a : G) : Cong p a a :=
  ⟨0,0,by simp,by simp⟩

theorem cong_pow_general (p : Int) (a b : G) (h : Cong p a b) (k : Nat) :
    Cong p (gp a k) (gp b k) := by
  induction k with
  | zero => exact cong_refl p _
  | succ k ih => simp only [gp_succ]; exact cong_mul_pair p _ _ _ _ ih h

theorem scalar_gp (c : Int) (k : Nat) :
    gp ⟨c,0⟩ k=⟨c^k,0⟩ := by
  induction k with
  | zero => simp [gp,one]
  | succ k ih => rw [gp_succ,ih,Int.pow_succ]; simp [mul]

-- Compute the 816th powers via 48th powers, reduced before powering.
theorem A816mod67 : Cong 67 (gp A 816) ⟨9,0⟩ := by
  have h : Cong 67 (gp A 48) ⟨30,10⟩ :=
    ⟨((gp A 48).re-30)/67,((gp A 48).im-10)/67,by decide,by decide⟩
  have hh := cong_pow_general 67 _ _ h 17
  rw [←gp_multiple] at hh
  exact cong_trans 67 _ _ _ hh
    ⟨((gp ⟨30,10⟩ 17).re-9)/67,((gp ⟨30,10⟩ 17).im)/67,by decide,by decide⟩

theorem B816mod67 : Cong 67 (gp B 816) ⟨9,0⟩ := by
  have h : Cong 67 (gp B 48) ⟨31,21⟩ :=
    ⟨((gp B 48).re-31)/67,((gp B 48).im-21)/67,by decide,by decide⟩
  have hh := cong_pow_general 67 _ _ h 17
  rw [←gp_multiple] at hh
  exact cong_trans 67 _ _ _ hh
    ⟨((gp ⟨31,21⟩ 17).re-9)/67,((gp ⟨31,21⟩ 17).im)/67,by decide,by decide⟩

-- Use a modular power routine to check the 17 residual phases.
def gm (p : Int) (a : G) : G := ⟨a.re%p,a.im%p⟩
def gmp (p : Int) (a : G) : Nat → G
  | 0 => one
  | k+1 => gm p (mul (gmp p a k) a)

theorem mod_cong (p : Int) (a : G) : Cong p a (gm p a) := by
  refine ⟨a.re/p,a.im/p,?_,?_⟩
  · have h := Int.emod_add_mul_ediv a.re p
    simp [gm]; omega
  · have h := Int.emod_add_mul_ediv a.im p
    simp [gm]; omega

theorem gp_gmp_cong (p : Int) (a : G) (k : Nat) :
    Cong p (gp a k) (gmp p a k) := by
  induction k with
  | zero => exact cong_refl p _
  | succ k ih =>
    simp only [gp_succ,gmp]
    exact cong_trans p _ _ _ (cong_mul_right p _ _ a ih) (mod_cong p _)

def halfPhase (p : Int) (j : Nat) : Int :=
  34*(gmp p A j).re+4*(gmp p B j).re-(gmp p B j).im

theorem chord_mod_phase (p : Int) (n : Nat) :
    ∃ t : Int, chord n=halfPhase p n+p*t := by
  obtain ⟨a,b,ha,hb⟩ := gp_gmp_cong p A n
  obtain ⟨c,d,hc,hd⟩ := gp_gmp_cong p B n
  refine ⟨34*a+4*c-d,?_⟩
  simp [chord,Pcoord,Qcoord,gscale,mul,halfPhase,ha,hc,hd]
  grind

theorem chord67_small : ∀ j : Fin 17, halfPhase 67 (4+48*j.val)%67≠0 := by
  decide

theorem nine_power_unit (k : Nat) : ((9:Int)^k)%67≠0 := by
  have h : ∃ t : Int, (9:Int)^k*15^k=1+67*t := by
    induction k with
    | zero => exact ⟨0,by decide⟩
    | succ k ih =>
      obtain ⟨t,ht⟩ := ih
      refine ⟨2+135*t,?_⟩
      simp only [Int.pow_succ]
      grind
  obtain ⟨t,ht⟩ := h
  intro hz
  have he := Int.mul_emod ((9:Int)^k) ((15:Int)^k) 67
  rw [hz,ht] at he
  omega

theorem chord67_nonzero (n : Nat) (hg : n%48=4) : chord n%67≠0 := by
  let k := n/48
  let j := k%17
  let t := k/17
  let a := 4+48*j
  have hidx : n=a+816*t := by
    dsimp [a,j,t,k]
    have h := Nat.mod_add_div (n/48) 17
    omega
  have hA := cong_pow_general 67 _ _ A816mod67 t
  have hB := cong_pow_general 67 _ _ B816mod67 t
  rw [←gp_multiple,scalar_gp] at hA hB
  have ha := cong_mul_left 67 _ _ (gp A a) hA
  have hb := cong_mul_left 67 _ _ (gp B a) hB
  rw [←gp_add,←hidx] at ha hb
  obtain ⟨x,y,hx,hy⟩ := ha
  obtain ⟨z,w,hz,hw⟩ := hb
  have hch : chord n=(9:Int)^t*chord a+67*(34*x+4*z-w) := by
    simp [chord,Pcoord,Qcoord,gscale,mul,hx,hz,hw]
    grind
  have hsmall := chord67_small ⟨j,by dsimp [j]; omega⟩
  change halfPhase 67 a%67≠0 at hsmall
  obtain ⟨l,hl⟩ := chord_mod_phase 67 a
  have hunit : chord a%67≠0 := by omega
  intro hzero
  have hprod : ((9:Int)^t*chord a)%67=0 := by omega
  rw [Int.mul_emod] at hprod
  have ht := nine_power_unit t
  -- finite 67-by-67 unit multiplication table via Euclidean cancellation.
  have htable : ∀ u v : Fin 67, u.val≠0 → v.val≠0 → (u.val*v.val)%67≠0 := by decide
  let u : Fin 67 := ⟨((9:Int)^t%67).toNat,by omega⟩
  let v : Fin 67 := ⟨(chord a%67).toNat,by omega⟩
  have hu : u.val≠0 := by dsimp [u]; omega
  have hv : v.val≠0 := by dsimp [v]; omega
  have hc := htable u v hu hv
  have huc : (u.val:Int)=(9:Int)^t%67 := by dsimp [u]; omega
  have hvc : (v.val:Int)=chord a%67 := by dsimp [v]; omega
  have hzcast : ((u.val*v.val)%67:Int)=0 := by
    rw [huc,hvc]
    exact hprod
  exact hc (by omega)

theorem chord17_nonzero (n : Nat) (hg : n%48=4) : chord n%17≠0 := by
  let k := n/48
  have he : n=4+48*k := by dsimp [k]; omega
  have ha := phase_general 17 A 4 48
    ⟨((gp A 52).re-(gp A 4).re)/17,((gp A 52).im-(gp A 4).im)/17,by decide,by decide⟩ k
  have hb := phase_general 17 B 4 48
    ⟨((gp B 52).re-(gp B 4).re)/17,((gp B 52).im-(gp B 4).im)/17,by decide,by decide⟩ k
  rw [←he] at ha hb
  obtain ⟨a,b,ha1,ha2⟩ := ha
  obtain ⟨c,d,hb1,hb2⟩ := hb
  have h : chord n=chord 4+17*(34*a+4*c-d) := by
    simp [chord,Pcoord,Qcoord,gscale,mul,ha1,hb1,hb2]
    grind
  have h4 : chord 4%17=16 := by decide
  omega


theorem chord_index17 (n : Nat) (s : Int) (h : 2*s=-(n:Int)) (hs : s%17≠0) :
    n%17≠0 := by omega
theorem chord_index67 (n : Nat) (s : Int) (h : 2*s=-(n:Int)) (hs : s%67≠0) :
    n%67≠0 := by omega

theorem zero_index_coprime_constant (n : Nat) (hz : newer n=0) :
    Nat.Coprime n (1297321*65^n) := by
  have hg := new_gate n hz
  have hs := split_gates n hz
  have hc := zero_chord n hz
  have h17 := chord17_nonzero n hg
  have h67 := chord67_nonzero n hg
  have hn17 := chord_index17 n (chord n) hc h17
  have hn67 := chord_index67 n (chord n) hc h67
  have c5 : Nat.Coprime n 5 := by
    change n.gcd 5=1
    rw [Nat.gcd_comm n 5,Nat.gcd_rec,hs.1]
    decide
  have c13 : Nat.Coprime n 13 := by
    change n.gcd 13=1
    rw [Nat.gcd_comm n 13,Nat.gcd_rec,hs.2]
    decide
  have c17 : Nat.Coprime n 17 := by
    change n.gcd 17=1
    rw [Nat.gcd_comm n 17,Nat.gcd_rec]
    have tab : ∀ r : Fin 17, r.val≠0 → r.val.gcd 17=1 := by decide
    exact tab ⟨n%17,by omega⟩ hn17
  have c67 : Nat.Coprime n 67 := by
    change n.gcd 67=1
    rw [Nat.gcd_comm n 67,Nat.gcd_rec]
    have tab : ∀ r : Fin 67, r.val≠0 → r.val.gcd 67=1 := by decide
    exact tab ⟨n%67,by omega⟩ hn67
  change Nat.Coprime n ((17^2*67^2)*(5*13)^n)
  exact ( (c17.pow_right 2).mul_right (c67.pow_right 2)).mul_right
    ((c5.mul_right c13).pow_right n)

theorem index_product_coprime (n : Nat) (hz : newer n=0) :
    (n:Int).gcd (reduced5 n*reduced13 n)=1 := by
  let d : Nat := (n:Int).gcd (reduced5 n*reduced13 n)
  have hd1 : (d:Int) ∣ (n:Int) := Int.gcd_dvd_left _ _
  have hd2 : (d:Int) ∣ reduced5 n*reduced13 n := Int.gcd_dvd_right _ _
  have hd3 := index_product_common_divisor n hz (d:Int) hd1 hd2
  have h1 : d ∣ n := by simpa using Int.natAbs_dvd_natAbs.mpr hd1
  have h3 : d ∣ 1297321*65^n := by
    simpa [Int.natAbs_mul,Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hd3
  exact Nat.gcd_eq_one_iff.mp (zero_index_coprime_constant n hz).gcd_eq_one d h1 h3


set_option maxHeartbeats 200000

-- Joint norm formula valid on the entire even-index orbit, not just at zeros.
theorem norm_factor_all_even (k : Nat) :
    radPlus (2*k)=(5:Int)^(2*k)*reduced5 (2*k) ∧
    radMinus (2*k)=(13:Int)^(2*k)*reduced13 (2*k) := by
  let u := gp U (2*k)
  let v := gp V (2*k)
  have ha : gp A (2*k)=mul u v := factorA _
  have hb : gp B (2*k)=mul u (conj v) := factorB_even _
  have hplus : gadd (Pcoord (2*k)) (Qcoord (2*k))=mul u (bracket5 (2*k)) := by
    simp only [bracket5,gp_conj]
    apply geq <;> simp [Pcoord,Qcoord,ha,hb,gadd,gscale,mul,conj] <;> grind
  have hminus : gadd (Pcoord (2*k)) (conj (Qcoord (2*k)))=mul v (bracket13 (2*k)) := by
    simp only [bracket13,gp_conj]
    apply geq <;> simp [Pcoord,Qcoord,ha,hb,gadd,gscale,mul,conj] <;> grind
  constructor
  · have hh := congrArg norm hplus
    rw [norm_mul,norm_gp] at hh
    exact hh
  · have hh := congrArg norm hminus
    rw [norm_mul,norm_gp] at hh
    exact hh

theorem reduced_product_even (n : Nat) (he : n%2=0) :
    reduced5 n*reduced13 n=1297321*(65:Int)^n+
      4624*chord n*chord n-4556*chord n*(Pcoord n).re := by
  let R : Int := (65:Int)^n
  let x := (Pcoord n).re
  let y := (Pcoord n).im
  let v := (Qcoord n).re
  let w := (Qcoord n).im
  let s := chord n
  have hs : s=x+v := rfl
  obtain ⟨hP,hQ⟩ := reflected_norms n
  change x*x+y*y=1156*R at hP
  change v*v+w*w=17*R at hQ
  have hr : s*s-y*y+w*w=2*s*x-1139*R := by grind
  have hprod : radPlus n*radMinus n=R*(1297321*R+4624*s*s-4556*s*x) := by
    change (s*s+(y+w)*(y+w))*(s*s+(y-w)*(y-w))=_
    rw [radius_product_algebra,hr]
    calc
      _ = 4*s*s*(x*x+y*y)-4556*s*x*R+1297321*R*R := by grind
      _ = _ := by rw [hP]; grind
  have hn : n=2*(n/2) := by omega
  have hfac := norm_factor_all_even (n/2)
  rw [←hn] at hfac
  rw [hfac.1,hfac.2] at hprod
  have hmul :
      ((5:Int)^n*reduced5 n)*((13:Int)^n*reduced13 n)=
       ((5:Int)^n*(13:Int)^n)*(reduced5 n*reduced13 n) := by grind
  rw [hmul,power_five_thirteen] at hprod
  have hp : 0<(65:Int)^n := Int.pow_pos (by decide)
  exact Int.eq_of_mul_eq_mul_left (by omega) hprod

-- Eliminate the horizontal coordinate by a polynomial in the proposed index.
def jointPoly (n : Nat) : Int :=
  let t := (n:Int)*(n:Int)
  let R := (65:Int)^n
  let D := 1297321*R-reduced5 n*reduced13 n
  (4*D+2346*t)*(4*D+2346*t)-
    2278*2278*t*(t+4*(2346*R-radPlus n-radMinus n))

theorem joint_poly_algebra (t x v : Int) :
    (4*(-68*(x+v)*(x+68*v))+2346*t)*
      (4*(-68*(x+v)*(x+68*v))+2346*t)-
      2278*2278*t*(t-16*x*v)=
    (t-4*(x+v)*(x+v))*(314432*t-18496*(x+68*v)*(x+68*v)) := by
  grind

theorem joint_poly_factor (n : Nat) (he : n%2=0) :
    jointPoly n =
     ((n:Int)*(n:Int)-4*chord n*chord n)*
     (314432*(n:Int)*(n:Int)-18496*((Pcoord n).re+68*(Qcoord n).re)*
          ((Pcoord n).re+68*(Qcoord n).re)) := by
  let x := (Pcoord n).re
  let v := (Qcoord n).re
  let s := chord n
  have hs : s=x+v := rfl
  have hp := reduced_product_even n he
  change reduced5 n*reduced13 n=1297321*(65:Int)^n+4624*s*s-4556*s*x at hp
  have hD : 1297321*(65:Int)^n-reduced5 n*reduced13 n= -68*(x+v)*(x+68*v) := by grind
  have hsum := reflected_circle_sum n
  change radMinus n+radPlus n=2346*(65:Int)^n+4*x*v at hsum
  have hsum' : 4*(2346*(65:Int)^n-radPlus n-radMinus n)= -16*x*v := by grind
  unfold jointPoly
  dsimp only
  rw [hD,hsum']
  change _ = ((n:Int)*(n:Int)-4*s*s)*(314432*(n:Int)*(n:Int)-18496*(x+68*v)*(x+68*v))
  rw [hs]
  simpa [Int.mul_assoc,Int.sub_eq_add_neg,Int.neg_mul] using joint_poly_algebra ((n:Int)*(n:Int)) x v

-- A square with an odd 17-adic exponent is impossible; only a small
-- finite residue table is needed because any hypothetical index is a unit.
theorem branch17_excluded (n : Nat) (hunit : n%17≠0) (z : Int) :
    z*z≠17*(n:Int)*(n:Int) := by
  intro he
  have hz : (z*z)%17=0 := by
    rw [he,Int.mul_assoc,Int.mul_emod]
    simp
  rw [Int.mul_emod] at hz
  have table : ∀ a : Fin 17, (a.val*a.val)%17=0 → a.val=0 := by decide
  let a : Fin 17 := ⟨(z%17).toNat,by omega⟩
  have ha : (a.val:Int)=z%17 := by dsimp [a]; omega
  have hcast : ((a.val*a.val:Nat):Int)%17=0 := by
    rw [Int.natCast_mul,ha]
    exact hz
  have hzero : (a.val*a.val)%17=0 := by omega
  have h := table a hzero
  have hz0 : z%17=0 := by omega
  let k := z/17
  have hk : z=17*k := by dsimp [k]; omega
  rw [hk] at he
  have hrel : (n:Int)*(n:Int)=17*k*k := by
    have hh : 17*((n:Int)*(n:Int))=17*(17*k*k) := by grind
    exact Int.eq_of_mul_eq_mul_left (by decide) hh
  have hn : ((n:Int)*(n:Int))%17=0 := by
    rw [hrel,Int.mul_assoc,Int.mul_emod]
    simp
  rw [Int.mul_emod] at hn
  let b : Fin 17 := ⟨n%17,by omega⟩
  have hb : (b.val:Int)=(n:Int)%17 := by simp [b,Int.natCast_emod]
  have hbc : ((b.val*b.val:Nat):Int)%17=0 := by rw [Int.natCast_mul,hb]; exact hn
  have hb0 : (b.val*b.val)%17=0 := by omega
  exact hunit (table b hb0)

theorem joint_poly_iff (n : Nat) (hg : n%48=4)
    (h17 : n%17≠0) : jointPoly n=0 ↔ newer n=0 := by
  rw [joint_poly_factor n (by omega)]
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h | h
    · apply (rectangle_iff n hg).mp
      rw [chord_width]
      grind
    · have hsq : ((Pcoord n).re+68*(Qcoord n).re)*
          ((Pcoord n).re+68*(Qcoord n).re)=17*(n:Int)*(n:Int) := by grind
      exact False.elim (branch17_excluded n h17 _ hsq)
  · intro hz
    have hc := zero_chord n hz
    have h : (n:Int)*(n:Int)-4*chord n*chord n=0 := by grind
    rw [h,Int.zero_mul]

-- The two resultant branches cannot share a factor outside 67^3*65^n.
theorem resultant_branch_separation (n : Nat) (d : Int)
    (h1 : d ∣ ((n:Int)*(n:Int)-76313*(65:Int)^n))
    (h2 : d ∣ (4*(n:Int)*(n:Int)-4489*(65:Int)^n)) :
    d ∣ 300763*(65:Int)^n := by
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  refine ⟨b-4*a,?_⟩
  grind


-- The two resultant branches are in fact coprime at any hypothetical zero.
theorem resultant_branches_coprime (n : Nat) (hz : newer n=0) :
    (((n:Int)*(n:Int)-76313*(65:Int)^n)).gcd
      (4*(n:Int)*(n:Int)-4489*(65:Int)^n)=1 := by
  let F : Int := (n:Int)*(n:Int)-76313*(65:Int)^n
  let G : Int := 4*(n:Int)*(n:Int)-4489*(65:Int)^n
  let d : Nat := F.gcd G
  have hdF : (d:Int) ∣ F := Int.gcd_dvd_left _ _
  have hdG : (d:Int) ∣ G := Int.gcd_dvd_right _ _
  have hdC := resultant_branch_separation n (d:Int) hdF hdG
  have base := zero_index_coprime_constant n hz
  have h67 : 67 ∣ 1297321*65^n := by
    refine ⟨19363*65^n,?_⟩
    grind
  have hR : 65^n ∣ 1297321*65^n := Nat.dvd_mul_left _ _
  have hC : Nat.Coprime n (300763*65^n) := by
    change Nat.Coprime n (67^3*65^n)
    exact ((Nat.Coprime.coprime_dvd_right h67 base).pow_right 3).mul_right
      (Nat.Coprime.coprime_dvd_right hR base)
  have hdCn : d ∣ 300763*65^n := by
    simpa [Int.natAbs_mul,Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdC
  have hdn : Nat.Coprime d n := Nat.Coprime.coprime_dvd_left hdCn hC.symm
  have hdn2 : Nat.Coprime d (n*n) := hdn.mul_right hdn
  obtain ⟨a,ha⟩ := hdF
  obtain ⟨b,hb⟩ := hdC
  have h67n : (d:Int) ∣ 67*((n:Int)*(n:Int)) := by
    refine ⟨67*a+17*b,?_⟩
    dsimp [F] at ha
    grind
  have h67nn : d ∣ 67*(n*n) := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr h67n
  have hd67 := hdn2.dvd_of_dvd_mul_right h67nn
  have hd67i : (d:Int) ∣ (67:Int) := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa using hd67
  obtain ⟨c,hc⟩ := hd67i
  have hdnni : (d:Int) ∣ (n:Int)*(n:Int) := by
    refine ⟨a+1139*c*(65:Int)^n,?_⟩
    dsimp [F] at ha
    grind
  have hdnn : d ∣ n*n := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdnni
  exact Nat.gcd_eq_one_iff.mp hdn2.gcd_eq_one d (Nat.dvd_refl d) hdnn


set_option maxHeartbeats 200000

-- Factor the second resultant at every even index.
def halfRadius (n : Nat) : Int := (65:Int)^(n/2)
def linearMinus (n : Nat) : Int := 67*halfRadius n-2*(n:Int)
def linearPlus (n : Nat) : Int := 67*halfRadius n+2*(n:Int)

theorem halfRadius_square (n : Nat) (he : n%2=0) :
    halfRadius n*halfRadius n=(65:Int)^n := by
  unfold halfRadius
  rw [←Int.pow_add]
  congr 1
  omega

theorem linear_factorization (n : Nat) (he : n%2=0) :
    4*(n:Int)*(n:Int)-4489*(65:Int)^n =
      -(linearMinus n*linearPlus n) := by
  have h := halfRadius_square n he
  unfold linearMinus linearPlus
  grind

theorem linear_residue (n : Nat) (he : n%2=0) :
    linearMinus n%4=3 ∧ linearPlus n%4=3 := by
  have h : ∀ k : Nat, ((65:Int)^k)%4=1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [Int.pow_succ,Int.mul_emod,ih]; decide
  have hr : halfRadius n%4=1 := h _
  unfold linearMinus linearPlus
  omega

theorem linear_coprime (n : Nat) (hz : newer n=0) :
    (linearMinus n).gcd (linearPlus n)=1 := by
  let d : Nat := (linearMinus n).gcd (linearPlus n)
  have hd1 : (d:Int) ∣ linearMinus n := Int.gcd_dvd_left _ _
  have hd2 : (d:Int) ∣ linearPlus n := Int.gcd_dvd_right _ _
  obtain ⟨a,ha⟩ := hd1
  obtain ⟨b,hb⟩ := hd2
  have hdn : (d:Int) ∣ 4*(n:Int) := by
    refine ⟨b-a,?_⟩
    unfold linearMinus at ha
    unfold linearPlus at hb
    grind
  have hdr : (d:Int) ∣ 134*halfRadius n := by
    refine ⟨a+b,?_⟩
    unfold linearMinus at ha
    unfold linearPlus at hb
    grind
  have hg := new_gate n hz
  have he : n%2=0 := by omega
  have hr := linear_residue n he
  have hodd : d%2=1 := by
    have ha' : linearMinus n%2=1 := by omega
    by_cases h : d%2=0
    · have hcast : (d:Int)%2=0 := by omega
      rw [ha,Int.mul_emod,hcast] at ha'
      simp at ha'
    · omega
  have h4 : Nat.Coprime d 4 := by
    change d.gcd 4=1
    rw [Nat.gcd_comm d 4,Nat.gcd_rec]
    have tab : ∀ r : Fin 4, r.val%2=1 → r.val.gcd 4=1 := by decide
    exact tab ⟨d%4,by omega⟩ (by change d%4%2=1; omega)
  have hdn' : d ∣ 4*n := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdn
  have hdivn : d ∣ n := h4.dvd_of_dvd_mul_left hdn'
  have hbase := zero_index_coprime_constant n hz
  have h67 : 67 ∣ 1297321*65^n := by
    refine ⟨19363*65^n,?_⟩
    grind
  have h65 : 65 ∣ 1297321*65^n := by
    have hn : n≠0 := by omega
    obtain ⟨k,hk⟩ : ∃ k : Nat, n=k+1 := ⟨n-1,by omega⟩
    rw [hk,Nat.pow_succ]
    exact ⟨1297321*65^k,by grind⟩
  have hc : Nat.Coprime n (67*65^(n/2)) :=
    (Nat.Coprime.coprime_dvd_right h67 hbase).mul_right
      ((Nat.Coprime.coprime_dvd_right h65 hbase).pow_right _)
  have hdC : Nat.Coprime d (67*65^(n/2)) := Nat.Coprime.coprime_dvd_left hdivn hc
  have h2 : Nat.Coprime d 2 := by
    change d.gcd 2=1
    rw [Nat.gcd_comm d 2,Nat.gcd_rec,hodd]
    decide
  have hdr' : d ∣ 2*(67*65^(n/2)) := by
    have h : d ∣ 134*65^(n/2) := by
      simpa [halfRadius,Int.natAbs_mul,Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdr
    rw [←Nat.mul_assoc]; exact h
  have hdall := h2.mul_right hdC
  exact Nat.gcd_eq_one_iff.mp hdall.gcd_eq_one d (Nat.dvd_refl d) hdr'

-- Fixed Gaussian factor 4+i or 4-i; remove the obligatory norm 17.
def primitive5 (n : Nat) : G :=
  gadd (gscale 2 (mul ⟨4,-1⟩ (gp V n))) (gp (conj V) n)
def primitive13 (n : Nat) : G :=
  gadd (gscale 2 (mul ⟨4,1⟩ (gp U n))) (gp (conj U) n)

theorem bracket_factor17 (n : Nat) :
    reduced5 n=17*norm (primitive5 n) ∧ reduced13 n=17*norm (primitive13 n) := by
  have h5 : bracket5 n=mul ⟨4,1⟩ (primitive5 n) := by
    apply geq <;> simp [bracket5,primitive5,gadd,gscale,mul] <;> grind
  have h13 : bracket13 n=mul ⟨4,-1⟩ (primitive13 n) := by
    apply geq <;> simp [bracket13,primitive13,gadd,gscale,mul] <;> grind
  constructor
  · unfold reduced5
    rw [h5,norm_mul]
    rfl
  · unfold reduced13
    rw [h13,norm_mul]
    rfl

theorem primitive_norm17 (n : Nat) (hg : n%48=4) :
    norm (primitive5 n)%17=2 ∧ norm (primitive13 n)%17=12 := by
  let k := n/48
  have he : n=4+48*k := by dsimp [k]; omega
  have hV := phase_general 17 V 4 48
    ⟨((gp V 52).re-(gp V 4).re)/17,((gp V 52).im-(gp V 4).im)/17,by decide,by decide⟩ k
  have hVb := phase_general 17 (conj V) 4 48
    ⟨((gp (conj V) 52).re-(gp (conj V) 4).re)/17,((gp (conj V) 52).im-(gp (conj V) 4).im)/17,by decide,by decide⟩ k
  have hU := phase_general 17 U 4 48
    ⟨((gp U 52).re-(gp U 4).re)/17,((gp U 52).im-(gp U 4).im)/17,by decide,by decide⟩ k
  have hUb := phase_general 17 (conj U) 4 48
    ⟨((gp (conj U) 52).re-(gp (conj U) 4).re)/17,((gp (conj U) 52).im-(gp (conj U) 4).im)/17,by decide,by decide⟩ k
  rw [←he] at hV hVb hU hUb
  have h5 : Cong 17 (primitive5 n) (primitive5 4) :=
    cong_add 17 _ _ _ _ (cong_scale 17 2 _ _ (cong_mul_left 17 _ _ ⟨4,-1⟩ hV)) hVb
  have h13 : Cong 17 (primitive13 n) (primitive13 4) :=
    cong_add 17 _ _ _ _ (cong_scale 17 2 _ _ (cong_mul_left 17 _ _ ⟨4,1⟩ hU)) hUb
  obtain ⟨a,ha⟩ := cong_norm 17 _ _ h5
  obtain ⟨b,hb⟩ := cong_norm 17 _ _ h13
  have ha0 : norm (primitive5 4)%17=2 := by decide
  have hb0 : norm (primitive13 4)%17=12 := by decide
  omega

theorem reduced_exact17 (n : Nat) (hg : n%48=4) :
    (∃ q : Int, reduced5 n=17*q ∧ q%17=2) ∧
    (∃ q : Int, reduced13 n=17*q ∧ q%17=12) :=
  ⟨⟨_,(bracket_factor17 n).1,(primitive_norm17 n hg).1⟩,
   ⟨_,(bracket_factor17 n).2,(primitive_norm17 n hg).2⟩⟩


theorem no_gaussian_norm_mod4_three (z : Int) (hz : z%4=3) (a : G) :
    norm a≠z := by
  intro h
  have hh : (a.re*a.re+a.im*a.im)%4=3 := by
    change norm a%4=3
    rw [h]
    exact hz
  have hre := Int.mul_emod a.re a.re 4
  have him := Int.mul_emod a.im a.im 4
  rw [Int.add_emod,hre,him] at hh
  have tab : ∀ i j : Fin 4,
      (i.val*i.val+j.val*j.val)%4≠3 := by decide
  let i : Fin 4 := ⟨(a.re%4).toNat,by omega⟩
  let j : Fin 4 := ⟨(a.im%4).toNat,by omega⟩
  have hi : (i.val:Int)=a.re%4 := by dsimp [i]; omega
  have hj : (j.val:Int)=a.im%4 := by dsimp [j]; omega
  have hcast : ((i.val*i.val+j.val*j.val:Nat):Int)%4=3 := by
    rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul,hi,hj,Int.add_emod]
    exact hh
  exact tab i j (by omega)

theorem linear_factors_not_norm (n : Nat) (he : n%2=0) (a : G) :
    norm a≠linearMinus n ∧ norm a≠linearPlus n :=
  ⟨no_gaussian_norm_mod4_three _ (linear_residue n he).1 a,
    no_gaussian_norm_mod4_three _ (linear_residue n he).2 a⟩

theorem linear_pairwise_resultant (n : Nat) (hz : newer n=0) :
    ((n:Int)*(n:Int)-76313*(65:Int)^n).gcd (linearMinus n)=1 ∧
    ((n:Int)*(n:Int)-76313*(65:Int)^n).gcd (linearPlus n)=1 ∧
    (linearMinus n).gcd (linearPlus n)=1 := by
  have he : n%2=0 := by have hg := new_gate n hz; omega
  have h := resultant_branches_coprime n hz
  rw [linear_factorization n he] at h
  have hdiv1 : linearMinus n ∣ -(linearMinus n*linearPlus n) := by
    refine ⟨-linearPlus n,?_⟩
    grind
  have hdiv2 : linearPlus n ∣ -(linearMinus n*linearPlus n) := by
    refine ⟨-linearMinus n,?_⟩
    grind
  constructor
  · apply Int.gcd_eq_one_iff.mpr
    intro c h1 h2
    exact Int.gcd_eq_one_iff.mp h c h1 (Int.dvd_trans h2 hdiv1)
  · constructor
    · apply Int.gcd_eq_one_iff.mpr
      intro c h1 h2
      exact Int.gcd_eq_one_iff.mp h c h1 (Int.dvd_trans h2 hdiv2)
    · exact linear_coprime n hz


-- A divisor of both coordinates of a sum divides the norm difference.
theorem coord_divisor_normdiff (a b : G) (d : Int)
    (hr : d ∣ (gadd a b).re) (hi : d ∣ (gadd a b).im) :
    d ∣ norm a-norm b := by
  obtain ⟨r,hr⟩ := hr
  obtain ⟨s,hs⟩ := hi
  refine ⟨r*(a.re-b.re)+s*(a.im-b.im),?_⟩
  simp only [gadd] at hr hs
  unfold norm
  grind

theorem primitive_coord_support (n : Nat) (d : Int) :
    (d ∣ (primitive5 n).re → d ∣ (primitive5 n).im →
      d ∣ 67*(13:Int)^n) ∧
    (d ∣ (primitive13 n).re → d ∣ (primitive13 n).im →
      d ∣ 67*(5:Int)^n) := by
  constructor
  · intro h1 h2
    have hh := coord_divisor_normdiff (gscale 2 (mul ⟨4,-1⟩ (gp V n)))
      (gp (conj V) n) d h1 h2
    have hA : norm (gscale 2 (mul ⟨4,-1⟩ (gp V n)))=68*(13:Int)^n := by
      have hs (a : G) : norm (gscale 2 a)=4*norm a := by simp [norm,gscale]; grind
      rw [hs,norm_mul,norm_gp]
      change 4*(17*(13:Int)^n)=68*(13:Int)^n
      grind
    have hB : norm (gp (conj V) n)=(13:Int)^n := by rw [norm_gp]; rfl
    rw [hA,hB] at hh
    have he : 68*(13:Int)^n-(13:Int)^n=67*(13:Int)^n := by grind
    rwa [he] at hh
  · intro h1 h2
    have hh := coord_divisor_normdiff (gscale 2 (mul ⟨4,1⟩ (gp U n)))
      (gp (conj U) n) d h1 h2
    have hA : norm (gscale 2 (mul ⟨4,1⟩ (gp U n)))=68*(5:Int)^n := by
      have hs (a : G) : norm (gscale 2 a)=4*norm a := by simp [norm,gscale]; grind
      rw [hs,norm_mul,norm_gp]
      change 4*(17*(5:Int)^n)=68*(5:Int)^n
      grind
    have hB : norm (gp (conj U) n)=(5:Int)^n := by rw [norm_gp]; rfl
    rw [hA,hB] at hh
    have he : 68*(5:Int)^n-(5:Int)^n=67*(5:Int)^n := by grind
    rwa [he] at hh

theorem primitive_cross_residue (n : Nat) (hg : n%48=4) :
    norm (primitive5 n)%13=2 ∧ norm (primitive13 n)%5=4 := by
  let k := n/48
  have he : n=4+48*k := by dsimp [k]; omega
  have hV := phase_general 13 V 4 48
    ⟨((gp V 52).re-(gp V 4).re)/13,((gp V 52).im-(gp V 4).im)/13,by decide,by decide⟩ k
  have hVb := phase_general 13 (conj V) 4 48
    ⟨((gp (conj V) 52).re-(gp (conj V) 4).re)/13,((gp (conj V) 52).im-(gp (conj V) 4).im)/13,by decide,by decide⟩ k
  have hU := phase_general 5 U 4 48
    ⟨((gp U 52).re-(gp U 4).re)/5,((gp U 52).im-(gp U 4).im)/5,by decide,by decide⟩ k
  have hUb := phase_general 5 (conj U) 4 48
    ⟨((gp (conj U) 52).re-(gp (conj U) 4).re)/5,((gp (conj U) 52).im-(gp (conj U) 4).im)/5,by decide,by decide⟩ k
  rw [←he] at hV hVb hU hUb
  have h5 : Cong 13 (primitive5 n) (primitive5 4) :=
    cong_add 13 _ _ _ _ (cong_scale 13 2 _ _ (cong_mul_left 13 _ _ ⟨4,-1⟩ hV)) hVb
  have h13 : Cong 5 (primitive13 n) (primitive13 4) :=
    cong_add 5 _ _ _ _ (cong_scale 5 2 _ _ (cong_mul_left 5 _ _ ⟨4,1⟩ hU)) hUb
  obtain ⟨a,ha⟩ := cong_norm 13 _ _ h5
  obtain ⟨b,hb⟩ := cong_norm 5 _ _ h13
  have ha0 : norm (primitive5 4)%13=2 := by decide
  have hb0 : norm (primitive13 4)%5=4 := by decide
  omega

theorem reduced_product67_unit (n : Nat) (hz : newer n=0) :
    (reduced5 n*reduced13 n)%67≠0 := by
  have hp := reduced_product_at_zero n hz
  have hrel : 4*(reduced5 n*reduced13 n) =
    (n:Int)*(n:Int)+67*(77452*(65:Int)^n+69*(n:Int)*(n:Int)+136*(n:Int)*(Pcoord n).re) := by grind
  have hu := chord_index67 n (chord n) (zero_chord n hz)
    (chord67_nonzero n (new_gate n hz))
  intro hzero
  have h4 : (4*(reduced5 n*reduced13 n))%67=0 := by rw [Int.mul_emod,hzero]; decide
  have hn : ((n:Int)*(n:Int))%67=0 := by
    rw [hrel] at h4
    have hzero67 : (67*(77452*(65:Int)^n+69*(n:Int)*(n:Int)+136*(n:Int)*(Pcoord n).re))%67=0 := by
      rw [Int.mul_emod]
      simp
    rw [Int.add_emod,hzero67] at h4
    omega
  have tab : ∀ a : Fin 67, (a.val*a.val)%67=0 → a.val=0 := by decide
  let a : Fin 67 := ⟨n%67,by omega⟩
  have ha : (a.val:Int)=(n:Int)%67 := by simp [a,Int.natCast_emod]
  rw [Int.mul_emod] at hn
  have hac : ((a.val*a.val:Nat):Int)%67=0 := by rw [Int.natCast_mul,ha]; exact hn
  have haz : (a.val*a.val)%67=0 := by omega
  exact hu (tab a haz)

theorem primitive_norms67_unit (n : Nat) (hz : newer n=0) :
    norm (primitive5 n)%67≠0 ∧ norm (primitive13 n)%67≠0 := by
  have h := reduced_product67_unit n hz
  obtain ⟨h5,h13⟩ := bracket_factor17 n
  constructor
  · intro he
    apply h
    rw [Int.mul_emod,h5,Int.mul_emod (17:Int) (norm (primitive5 n)) 67,he]
    simp
  · intro he
    apply h
    rw [Int.mul_emod,h13,Int.mul_emod (17:Int) (norm (primitive13 n)) 67,he]
    simp


theorem coord_gcd_dvd_norm (a : G) : (↑(a.re.gcd a.im):Int) ∣ norm a := by
  obtain ⟨x,hx⟩ := Int.gcd_dvd_left a.re a.im
  obtain ⟨y,hy⟩ := Int.gcd_dvd_right a.re a.im
  refine ⟨x*a.re+y*a.im,?_⟩
  unfold norm
  grind

theorem divisor_unit_mod (d p : Nat) (z : Int) (hd : (d:Int) ∣ z)
    (hz : z%(p:Int)≠0) : d%p≠0 := by
  intro h
  obtain ⟨q,hq⟩ := hd
  have hc : (d:Int)%(p:Int)=0 := by rw [←Int.natCast_emod,h]; rfl
  apply hz
  rw [hq,Int.mul_emod,hc]
  simp

theorem coprime_67_of_unit (d : Nat) (h : d%67≠0) : Nat.Coprime d 67 := by
  change d.gcd 67=1
  rw [Nat.gcd_comm d 67,Nat.gcd_rec]
  have tab : ∀ r : Fin 67, r.val≠0 → r.val.gcd 67=1 := by decide
  exact tab ⟨d%67,by omega⟩ h

theorem coprime_13_of_unit (d : Nat) (h : d%13≠0) : Nat.Coprime d 13 := by
  change d.gcd 13=1
  rw [Nat.gcd_comm d 13,Nat.gcd_rec]
  have tab : ∀ r : Fin 13, r.val≠0 → r.val.gcd 13=1 := by decide
  exact tab ⟨d%13,by omega⟩ h

theorem coprime_5_of_unit (d : Nat) (h : d%5≠0) : Nat.Coprime d 5 := by
  change d.gcd 5=1
  rw [Nat.gcd_comm d 5,Nat.gcd_rec]
  have tab : ∀ r : Fin 5, r.val≠0 → r.val.gcd 5=1 := by decide
  exact tab ⟨d%5,by omega⟩ h

theorem primitive_coords_coprime (n : Nat) (hz : newer n=0) :
    (primitive5 n).re.gcd (primitive5 n).im=1 ∧
    (primitive13 n).re.gcd (primitive13 n).im=1 := by
  have hr := primitive_cross_residue n (new_gate n hz)
  have hu := primitive_norms67_unit n hz
  constructor
  · let a := primitive5 n
    let d := a.re.gcd a.im
    have hC := (primitive_coord_support n (d:Int)).1
      (Int.gcd_dvd_left a.re a.im) (Int.gcd_dvd_right a.re a.im)
    have hCd : d ∣ 67*13^n := by
      simpa [Int.natAbs_mul,Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hC
    have hn := coord_gcd_dvd_norm a
    have h67 := coprime_67_of_unit d (divisor_unit_mod d 67 (norm a) hn hu.1)
    have h13 := coprime_13_of_unit d (divisor_unit_mod d 13 (norm a) hn (by
      change norm (primitive5 n)%13≠0
      rw [hr.1]
      decide))
    exact Nat.gcd_eq_one_iff.mp (h67.mul_right (h13.pow_right n)).gcd_eq_one d (Nat.dvd_refl d) hCd
  · let a := primitive13 n
    let d := a.re.gcd a.im
    have hC := (primitive_coord_support n (d:Int)).2
      (Int.gcd_dvd_left a.re a.im) (Int.gcd_dvd_right a.re a.im)
    have hCd : d ∣ 67*5^n := by
      simpa [Int.natAbs_mul,Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hC
    have hn := coord_gcd_dvd_norm a
    have h67 := coprime_67_of_unit d (divisor_unit_mod d 67 (norm a) hn hu.2)
    have h5 := coprime_5_of_unit d (divisor_unit_mod d 5 (norm a) hn (by
      change norm (primitive13 n)%5≠0
      rw [hr.2]
      decide))
    exact Nat.gcd_eq_one_iff.mp (h67.mul_right (h5.pow_right n)).gcd_eq_one d (Nat.dvd_refl d) hCd


set_option maxHeartbeats 200000

-- Exact Gaussian product, retaining the orientation lost in the norms.
theorem primitive_product_identity (k : Nat) :
    mul (primitive5 (2*k)) (primitive13 (2*k)) =
    gadd (gscale 68 (gp A (2*k)))
      (gadd (conj (gp A (2*k))) ⟨4*(Qcoord (2*k)).re,0⟩) := by
  let u := gp U (2*k)
  let v := gp V (2*k)
  have ha : gp A (2*k)=mul u v := factorA _
  have hb : gp B (2*k)=mul u (conj v) := factorB_even _
  simp only [primitive5,primitive13,gp_conj]
  apply geq <;> simp [Qcoord,ha,hb,gadd,gscale,mul,conj] <;> grind

def productReadout (n : Nat) : G :=
  gadd (gscale 67 (conj (gp A n))) ⟨2*(n:Int),0⟩

theorem primitive_product_at_zero (n : Nat) (hz : newer n=0) :
    mul (primitive5 n) (primitive13 n)=gscale (-1) (productReadout n) := by
  have he : n=2*(n/2) := by have hg := new_gate n hz; omega
  have h := primitive_product_identity (n/2)
  rw [←he] at h
  rw [h]
  have hc := zero_chord n hz
  simp only [chord,Pcoord,gscale] at hc
  apply geq <;> simp [productReadout,gadd,gscale,conj] <;> grind

theorem primitive_product_norm (n : Nat) (hz : newer n=0) :
    norm (primitive5 n)*norm (primitive13 n)=norm (productReadout n) := by
  have h := congrArg norm (primitive_product_at_zero n hz)
  rw [norm_mul,norm_neg_scale] at h
  exact h

-- A common coordinate divisor of the readout belongs only to the
-- linear resultant branches, not to the quadratic branch F.
theorem readout_coordinate_support (n : Nat) (d : Int)
    (hr : d ∣ (productReadout n).re) (hi : d ∣ (productReadout n).im) :
    d ∣ 4*(n:Int)*(n:Int)-4489*(65:Int)^n := by
  obtain ⟨a,ha⟩ := hr
  obtain ⟨b,hb⟩ := hi
  let x := (gp A n).re
  let y := (gp A n).im
  have hnorm : x*x+y*y=(65:Int)^n := by
    have h : norm (gp A n)=(65:Int)^n := by rw [norm_gp]; rfl
    exact h
  change 67*x+2*(n:Int)=d*a at ha
  simp only [productReadout,gadd,gscale,conj,Int.add_zero] at hb
  change 67*(-y)=d*b at hb
  refine ⟨a*(2*(n:Int)-67*x)-b*(67*(-y)),?_⟩
  grind

theorem readout_gcd_excludes_F (n : Nat) (hz : newer n=0) :
    (((productReadout n).re.gcd (productReadout n).im : Nat):Int).gcd
      ((n:Int)*(n:Int)-76313*(65:Int)^n)=1 := by
  let z := productReadout n
  let d := z.re.gcd z.im
  have hd := readout_coordinate_support n (d:Int)
    (Int.gcd_dvd_left z.re z.im) (Int.gcd_dvd_right z.re z.im)
  have h := resultant_branches_coprime n hz
  apply Int.gcd_eq_one_iff.mpr
  intro c hc hf
  exact Int.gcd_eq_one_iff.mp h c hf (Int.dvd_trans hc hd)

-- A norm cannot be forced to have a forbidden factor merely because
-- it divides an integer that is 3 modulo 4. A concrete witness.
theorem nonnorm_divisor_counterexample :
    (15:Int)%4=3 ∧ (5:Int) ∣ 15 ∧ norm ⟨1,2⟩=5 ∧
    (15:Int).gcd 7=1 ∧ (5:Int).gcd 7=1 := by decide

-- Stronger local certificate: if a modulus forbids nontrivial sums of
-- squares equal to zero, it cannot divide either primitive norm.
theorem excluded_modulus_norm (n : Nat) (hz : newer n=0) (p : Int)
    (hp : 1<p)
    (H : ∀ a b : Int, p ∣ a*a+b*b → p ∣ a ∧ p ∣ b) :
    ¬ p ∣ norm (primitive5 n) ∧ ¬ p ∣ norm (primitive13 n) := by
  have h := primitive_coords_coprime n hz
  constructor
  · intro hn
    have hh := H (primitive5 n).re (primitive5 n).im hn
    have hd := Int.gcd_eq_one_iff.mp h.1 p hh.1 hh.2
    obtain ⟨q,hq⟩ := hd
    have hqpos : 0<q := by
      by_cases h : q≤0
      · have hh := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤p by omega) h
        omega
      · omega
    have hmul := Int.mul_le_mul_of_nonneg_left (show 1≤q by omega) (show 0≤p by omega)
    omega
  · intro hn
    have hh := H (primitive13 n).re (primitive13 n).im hn
    have hd := Int.gcd_eq_one_iff.mp h.2 p hh.1 hh.2
    obtain ⟨q,hq⟩ := hd
    have hqpos : 0<q := by
      by_cases h : q≤0
      · have hh := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤p by omega) h
        omega
      · omega
    have hmul := Int.mul_le_mul_of_nonneg_left (show 1≤q by omega) (show 0≤p by omega)
    omega


-- Actual sequence-specific obstruction to transferring inert primes
-- from resultant factors into Gaussian norms: the prime 3.
theorem primitive_norms_mod3 (n : Nat) (hg : n%48=4) :
    norm (primitive5 n)%3=1 ∧ norm (primitive13 n)%3=1 := by
  let k := n/48
  have he : n=4+48*k := by dsimp [k]; omega
  have hV := phase_general 3 V 4 48
    ⟨((gp V 52).re-(gp V 4).re)/3,((gp V 52).im-(gp V 4).im)/3,by decide,by decide⟩ k
  have hVb := phase_general 3 (conj V) 4 48
    ⟨((gp (conj V) 52).re-(gp (conj V) 4).re)/3,((gp (conj V) 52).im-(gp (conj V) 4).im)/3,by decide,by decide⟩ k
  have hU := phase_general 3 U 4 48
    ⟨((gp U 52).re-(gp U 4).re)/3,((gp U 52).im-(gp U 4).im)/3,by decide,by decide⟩ k
  have hUb := phase_general 3 (conj U) 4 48
    ⟨((gp (conj U) 52).re-(gp (conj U) 4).re)/3,((gp (conj U) 52).im-(gp (conj U) 4).im)/3,by decide,by decide⟩ k
  rw [←he] at hV hVb hU hUb
  have h5 : Cong 3 (primitive5 n) (primitive5 4) :=
    cong_add 3 _ _ _ _ (cong_scale 3 2 _ _ (cong_mul_left 3 _ _ ⟨4,-1⟩ hV)) hVb
  have h13 : Cong 3 (primitive13 n) (primitive13 4) :=
    cong_add 3 _ _ _ _ (cong_scale 3 2 _ _ (cong_mul_left 3 _ _ ⟨4,1⟩ hU)) hUb
  obtain ⟨a,ha⟩ := cong_norm 3 _ _ h5
  obtain ⟨b,hb⟩ := cong_norm 3 _ _ h13
  have ha0 : norm (primitive5 4)%3=1 := by decide
  have hb0 : norm (primitive13 4)%3=1 := by decide
  omega

theorem power65_even_mod3 (k : Nat) : ((65:Int)^(2*k))%3=1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega,Int.pow_add,Int.mul_emod,ih]
    decide

theorem inert_three_separation (n : Nat) (hg : n%48=4) :
    linearPlus n%3=0 ∧ linearMinus n%3=2 ∧
    norm (primitive5 n)%3=1 ∧ norm (primitive13 n)%3=1 := by
  have he : n/2=2*(n/4) := by omega
  have hr : halfRadius n%3=1 := by
    unfold halfRadius
    rw [he]
    exact power65_even_mod3 _
  have hn := primitive_norms_mod3 n hg
  unfold linearPlus linearMinus
  omega


set_option maxHeartbeats 300000

-- Gaussian divisibility with explicit witnesses. No unique factorization assumed.
def GDvd (d a : G) : Prop := ∃ q : G, a=mul d q

theorem gdvd_sub (d a b : G) (ha : GDvd d a) (hb : GDvd d b) :
    GDvd d (gadd a (gscale (-1) b)) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  refine ⟨gadd x (gscale (-1) y),?_⟩
  rw [hx,hy,mul_gadd,mul_scale]

theorem gdvd_mul (d a b : G) (ha : GDvd d a) : GDvd d (mul a b) := by
  obtain ⟨q,hq⟩ := ha
  exact ⟨mul q b,by rw [hq,mul_assoc]⟩

theorem gdvd_scale (d a : G) (k : Int) (ha : GDvd d a) :
    GDvd d (gscale k a) := by
  obtain ⟨q,hq⟩ := ha
  exact ⟨gscale k q,by rw [hq,mul_scale]⟩

-- The two orientations give different exact linear combinations.
theorem same_orientation_identity (n : Nat) :
    gadd (mul (primitive5 n) (conj (gp U n)))
      (gscale (-1) (mul (primitive13 n) (gscale 2 (mul ⟨4,-1⟩ (gp V n))))) =
    gadd (conj (gp A n)) (gscale (-68) (gp A n)) := by
  rw [factorA]
  simp only [primitive5,primitive13,gp_conj]
  apply geq <;> simp [mul,gscale,gadd,conj] <;> grind

theorem opposite_orientation_identity (n : Nat) :
    gadd (mul (primitive5 n) (conj (gp U n)))
      (gscale (-1) (mul (conj (primitive13 n)) (gp V n))) =
    gadd (conj (gp A n)) (gscale (-1) (gp A n)) := by
  rw [factorA]
  simp only [primitive5,primitive13,gp_conj]
  apply geq <;> simp [mul,gscale,gadd,conj] <;> grind

theorem orientation_readout (n : Nat) (hz : newer n=0) (d : G)
    (h : GDvd d (primitive5 n)) : GDvd d (productReadout n) := by
  have hh := gdvd_mul d _ (primitive13 n) h
  rw [primitive_product_at_zero n hz] at hh
  have h2 := gdvd_scale d _ (-1) hh
  have he (a : G) : gscale (-1) (gscale (-1) a)=a := by
    apply geq <;> simp [gscale]
  rwa [he] at h2

-- Algebraic elimination of a Gaussian phase relation with the readout.
theorem orientation_elimination (n : Nat) (d : G) (c : Int)
    (h1 : GDvd d (gadd (conj (gp A n)) (gscale (-c) (gp A n))))
    (h2 : GDvd d (productReadout n)) :
    GDvd d ⟨4*(n:Int)*(n:Int)-4489*c*(65:Int)^n,0⟩ := by
  let a := gp A n
  have hnorm : a.re*a.re+a.im*a.im=(65:Int)^n := by
    have hh : norm (gp A n)=(65:Int)^n := by rw [norm_gp]; rfl
    exact hh
  have h3 := gdvd_mul d _ (gadd ⟨2*(n:Int),0⟩ (gscale (-67) (conj a))) h2
  have h4 := gdvd_mul d _ (conj a) h1
  have h5 := gdvd_scale d _ (-4489) h4
  have hh := gdvd_sub d _ _ h3 h5
  have he :
      gadd (mul (productReadout n) (gadd ⟨2*(n:Int),0⟩ (gscale (-67) (conj a))))
        (gscale (-1) (gscale (-4489)
          (mul (gadd (conj (gp A n)) (gscale (-c) (gp A n))) (conj a)))) =
       ⟨4*(n:Int)*(n:Int)-4489*c*(65:Int)^n,0⟩ := by
    change gadd (mul (gadd (gscale 67 (conj a)) ⟨2*(n:Int),0⟩)
          (gadd ⟨2*(n:Int),0⟩ (gscale (-67) (conj a))))
        (gscale (-1) (gscale (-4489) (mul (gadd (conj a) (gscale (-c) a)) (conj a)))) = _
    apply geq <;> simp [mul,gscale,gadd,conj] <;> grind
  rwa [he] at hh

theorem same_orientation_resultant (n : Nat) (hz : newer n=0) (d : G)
    (h5 : GDvd d (primitive5 n)) (h13 : GDvd d (primitive13 n)) :
    GDvd d ⟨4*((n:Int)*(n:Int)-76313*(65:Int)^n),0⟩ := by
  have hh := gdvd_sub d _ _
    (gdvd_mul d _ (conj (gp U n)) h5)
    (gdvd_mul d _ (gscale 2 (mul ⟨4,-1⟩ (gp V n))) h13)
  rw [same_orientation_identity] at hh
  have h := orientation_elimination n d 68 hh (orientation_readout n hz d h5)
  have he : 4*(n:Int)*(n:Int)-4489*68*(65:Int)^n =
      4*((n:Int)*(n:Int)-76313*(65:Int)^n) := by grind
  rwa [he] at h

theorem opposite_orientation_resultant (n : Nat) (hz : newer n=0) (d : G)
    (h5 : GDvd d (primitive5 n)) (h13 : GDvd d (conj (primitive13 n))) :
    GDvd d ⟨4*(n:Int)*(n:Int)-4489*(65:Int)^n,0⟩ := by
  have hh := gdvd_sub d _ _
    (gdvd_mul d _ (conj (gp U n)) h5)
    (gdvd_mul d _ (gp V n) h13)
  rw [opposite_orientation_identity] at hh
  have h := orientation_elimination n d 1 hh (orientation_readout n hz d h5)
  simpa using h

-- Same orientation yields a square Gaussian divisor of the readout.
theorem same_orientation_square (n : Nat) (hz : newer n=0) (d : G)
    (h5 : GDvd d (primitive5 n)) (h13 : GDvd d (primitive13 n)) :
    GDvd (mul d d) (productReadout n) := by
  obtain ⟨a,ha⟩ := h5
  obtain ⟨b,hb⟩ := h13
  have h := primitive_product_at_zero n hz
  rw [ha,hb,mul_shuffle] at h
  refine ⟨gscale (-1) (mul a b),?_⟩
  rw [mul_scale,h]
  apply geq <;> simp [gscale]

-- Opposite orientation yields a rational divisor of the readout.
theorem opposite_orientation_rational (n : Nat) (hz : newer n=0) (d : G)
    (h5 : GDvd d (primitive5 n)) (h13 : GDvd d (conj (primitive13 n))) :
    GDvd ⟨norm d,0⟩ (productReadout n) := by
  obtain ⟨a,ha⟩ := h5
  obtain ⟨b,hb⟩ := h13
  have hb' := congrArg conj hb
  rw [conj_mul] at hb'
  have hc (z : G) : conj (conj z)=z := by apply geq <;> simp [conj]
  rw [hc] at hb'
  have h := primitive_product_at_zero n hz
  rw [ha,hb',mul_shuffle] at h
  have hd : mul d (conj d)=⟨norm d,0⟩ := by
    apply geq <;> simp [norm,mul,conj] <;> grind
  rw [hd] at h
  refine ⟨gscale (-1) (mul a (conj b)),?_⟩
  rw [mul_scale,h]
  apply geq <;> simp [gscale]


-- Divisibility in the Gaussian ring implies divisibility of norms.
theorem gdvd_norm (d a : G) (h : GDvd d a) : norm d ∣ norm a := by
  obtain ⟨q,hq⟩ := h
  exact ⟨norm q,by rw [hq,norm_mul]⟩

theorem primitive13_odd_norm (n : Nat) (hg : n%48=4) :
    norm (primitive13 n)%2=1 := by
  let k := n/48
  have he : n=4+48*k := by dsimp [k]; omega
  have hU := phase_general 2 U 4 48
    ⟨((gp U 52).re-(gp U 4).re)/2,((gp U 52).im-(gp U 4).im)/2,by decide,by decide⟩ k
  have hUb := phase_general 2 (conj U) 4 48
    ⟨((gp (conj U) 52).re-(gp (conj U) 4).re)/2,((gp (conj U) 52).im-(gp (conj U) 4).im)/2,by decide,by decide⟩ k
  rw [←he] at hU hUb
  have h : Cong 2 (primitive13 n) (primitive13 4) :=
    cong_add 2 _ _ _ _ (cong_scale 2 2 _ _ (cong_mul_left 2 _ _ ⟨4,1⟩ hU)) hUb
  obtain ⟨q,hq⟩ := cong_norm 2 _ _ h
  have h4 : norm (primitive13 4)%2=1 := by decide
  omega

theorem opposite_readout_norm_dvd_G (n : Nat) (hz : newer n=0) (d : G)
    (h5 : GDvd d (primitive5 n)) (h13 : GDvd d (conj (primitive13 n))) :
    norm d ∣ 4*(n:Int)*(n:Int)-4489*(65:Int)^n := by
  obtain ⟨q,hq⟩ := opposite_orientation_rational n hz d h5 h13
  have h1 : norm d ∣ (productReadout n).re := by
    refine ⟨q.re,?_⟩
    rw [hq]
    simp [mul]
  have h2 : norm d ∣ (productReadout n).im := by
    refine ⟨q.im,?_⟩
    rw [hq]
    simp [mul]
  exact readout_coordinate_support n (norm d) h1 h2

-- The same nonunit Gaussian divisor cannot occur in both orientations.
theorem both_orientations_unit (n : Nat) (hz : newer n=0) (d : G)
    (h5 : GDvd d (primitive5 n)) (h13 : GDvd d (primitive13 n))
    (h13c : GDvd d (conj (primitive13 n))) : norm d=1 := by
  let F : Int := (n:Int)*(n:Int)-76313*(65:Int)^n
  let G0 : Int := 4*(n:Int)*(n:Int)-4489*(65:Int)^n
  let m := (norm d).natAbs
  have hF := gdvd_norm d _ (same_orientation_resultant n hz d h5 h13)
  change norm d ∣ norm ⟨4*F,0⟩ at hF
  have hF' : norm d ∣ 16*F*F := by
    have hh : norm ⟨4*F,0⟩=16*F*F := by simp [norm]; grind
    rwa [hh] at hF
  have hG : norm d ∣ G0 := opposite_readout_norm_dvd_G n hz d h5 h13c
  have hodd := primitive13_odd_norm n (new_gate n hz)
  have hd := gdvd_norm d _ h13
  have hm : m%2≠0 := by
    apply divisor_unit_mod m 2 (norm (primitive13 n)) _ (by omega)
    have hn := norm_nonneg d
    have hcast : (m:Int)=norm d := by dsimp [m]; omega
    rwa [hcast]
  have hm2 : Nat.Coprime m 2 := by
    change m.gcd 2=1
    rw [Nat.gcd_comm m 2,Nat.gcd_rec,show m%2=1 by omega]
    decide
  have hm16 : Nat.Coprime m 16 := hm2.pow_right 4
  have hdF : m ∣ 16*F.natAbs*F.natAbs := by
    simpa [m,Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hF'
  have hdF2 : m ∣ F.natAbs*F.natAbs := by
    apply hm16.dvd_of_dvd_mul_left
    simpa [Nat.mul_assoc] using hdF
  have hdG : m ∣ G0.natAbs := Int.natAbs_dvd_natAbs.mpr hG
  have hcop := resultant_branches_coprime n hz
  change F.gcd G0=1 at hcop
  rw [Int.gcd_eq_natAbs_gcd_natAbs] at hcop
  have hc : Nat.Coprime F.natAbs G0.natAbs := hcop
  have hc2 : Nat.Coprime (F.natAbs*F.natAbs) G0.natAbs :=
    (hc.symm.mul_right hc.symm).symm
  have h1 := Nat.gcd_eq_one_iff.mp hc2.gcd_eq_one m hdF2 hdG
  have hnon := norm_nonneg d
  dsimp [m] at h1
  omega


set_option maxHeartbeats 200000

-- Exact norm identity for every index, without assuming a zero.
theorem norm_readout_all (n : Nat) :
    norm (splitTerm n)=radMinus n+(n:Int)*newer n ∧
    norm (splitTerm5 n)=radPlus n+(n:Int)*newer n := by
  constructor <;> simp [norm,splitTerm,splitTerm5,radMinus,radPlus,chord,
    vertMinus,vertPlus,Pcoord,Qcoord,gscale,gadd,mul,conj,newer] <;> grind

theorem norm_readout_even (n : Nat) (he : n%2=0) :
    norm (splitTerm n)=(13:Int)^n*reduced13 n+(n:Int)*newer n ∧
    norm (splitTerm5 n)=(5:Int)^n*reduced5 n+(n:Int)*newer n := by
  have hn : n=2*(n/2) := by omega
  have h := norm_factor_all_even (n/2)
  rw [←hn] at h
  have hh := norm_readout_all n
  rw [h.1] at hh
  rw [h.2] at hh
  exact hh

theorem int_pow_dvd_lower (p : Int) (k n : Nat) (h : k≤n) :
    p^k ∣ p^n := by
  refine ⟨p^(n-k),?_⟩
  rw [←Int.pow_add]
  congr 1
  omega

-- For every precision up to n, the norm contact and original recurrence
-- have identical divisibility, not merely at an actual zero.
theorem norm_contact13_iff (n k : Nat) (he : n%2=0) (hn : n%13=6)
    (hk : k≤n) :
    (13:Int)^k ∣ norm (splitTerm n) ↔ (13:Int)^k ∣ newer n := by
  have h := (norm_readout_even n he).1
  obtain ⟨q,hq⟩ := int_pow_dvd_lower 13 k n hk
  have hi : (n:Int)*11=1+13*(11*((n:Int)/13)+5) := by omega
  constructor
  · rintro ⟨t,ht⟩
    have hh : newer n*(n:Int)=(13:Int)^k*(t-q*reduced13 n) := by grind
    exact cancel_int_power 13 (n:Int) 11 _ (by decide) hi k _ _ hh
  · rintro ⟨t,ht⟩
    refine ⟨q*reduced13 n+(n:Int)*t,?_⟩
    grind

theorem norm_contact5_iff (n k : Nat) (he : n%2=0) (hn : n%5=4)
    (hk : k≤n) :
    (5:Int)^k ∣ norm (splitTerm5 n) ↔ (5:Int)^k ∣ newer n := by
  have h := (norm_readout_even n he).2
  obtain ⟨q,hq⟩ := int_pow_dvd_lower 5 k n hk
  have hi : (n:Int)*4=1+5*(4*((n:Int)/5)+3) := by omega
  constructor
  · rintro ⟨t,ht⟩
    have hh : newer n*(n:Int)=(5:Int)^k*(t-q*reduced5 n) := by grind
    exact cancel_int_power 5 (n:Int) 4 _ (by decide) hi k _ _ hh
  · rintro ⟨t,ht⟩
    refine ⟨q*reduced5 n+(n:Int)*t,?_⟩
    grind

-- Coordinate bound without real square roots.
theorem coordinate_bound (a b r : Int) (hr : 0<r)
    (h : a*a+b*b=r*r) : -r≤a ∧ a≤r ∧ -r≤b ∧ b≤r := by
  have ha := sq_nonneg_mul a
  have hb := sq_nonneg_mul b
  have hl (x : Int) (hx : x*x≤r*r) : -r≤x ∧ x≤r := by
    constructor
    · by_cases hh : -r≤x
      · exact hh
      · have hh' := square_lt_of_nonneg r (-x) (by omega) (by omega)
        have hsq : (-x)*(-x)=x*x := by grind
        omega
    · by_cases hh : x≤r
      · exact hh
      · have hh' := square_lt_of_nonneg r x (by omega) (by omega)
        omega
  exact ⟨(hl a (by omega)).1,(hl a (by omega)).2,
    (hl b (by omega)).1,(hl b (by omega)).2⟩

theorem power_five_le65 (k : Nat) : (5:Int)^k≤(65:Int)^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ,Int.pow_succ]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ih (by decide))
      (Int.mul_le_mul_of_nonneg_left (by decide) (Int.pow_nonneg (by decide)))

theorem recurrence_size_even (n : Nat) (he : n%2=0) (hn : 4≤n) :
    -(79*halfRadius n)<newer n ∧ newer n<79*halfRadius n := by
  let k := n/2
  let r := halfRadius n
  have hr : 0<r := Int.pow_pos (by decide)
  have hrs := halfRadius_square n he
  have ha : norm (gp A n)=(65:Int)^n := by rw [norm_gp]; rfl
  have hb : norm (gp B n)=(65:Int)^n := by rw [norm_gp]; rfl
  rw [←hrs] at ha hb
  have h1 := coordinate_bound (gp A n).re (gp A n).im r hr ha
  have h2 := coordinate_bound (gp B n).re (gp B n).im r hr hb
  have hk : 2≤k := by dsimp [k]; omega
  have hk2 : 2*(k:Int)≤(k:Int)*(k:Int) := by
    have hh := Int.mul_le_mul_of_nonneg_right (show (2:Int)≤(k:Int) by omega)
      (show 0≤(k:Int) by omega)
    omega
  have hlt := n_sq_lt_five k
  have hpow := power_five_le65 k
  have hn' : (n:Int)=2*(k:Int) := by dsimp [k]; omega
  have hr' : r=(65:Int)^k := rfl
  unfold newer
  omega

-- A sufficient precision 6+40j = ceil(5n/6)+2 on n=4+48j.
theorem contact_precision_growth (j : Nat) :
    79*(65:Int)^(2+24*j)<(13:Int)^(6+40*j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2+24*(j+1)=(2+24*j)+24 by omega,
      show 6+40*(j+1)=(6+40*j)+40 by omega,Int.pow_add,Int.pow_add]
    have h1 := Int.mul_lt_mul_of_pos_right ih (show (0:Int)<65^24 by decide)
    have h2 := Int.mul_le_mul_of_nonneg_left
      (show (65:Int)^24≤13^40 by decide)
      (Int.pow_nonneg (show (0:Int)≤13 by decide) : 0≤(13:Int)^(6+40*j))
    grind

theorem small_multiple_zero (a m : Int) (hm : 0<m)
    (h1 : -m<a) (h2 : a<m) (hd : m ∣ a) : a=0 := by
  obtain ⟨q,hq⟩ := hd
  by_cases h : q=0
  · rw [hq,h,Int.mul_zero]
  · by_cases hq' : 0<q
    · have hh := Int.mul_le_mul_of_nonneg_left (show 1≤q by omega) (show 0≤m by omega)
      omega
    · have hh := Int.mul_le_mul_of_nonneg_left (show q≤ -1 by omega) (show 0≤m by omega)
      omega

-- Finite, entirely integer version of the high-contact criterion.
theorem high_norm_contact13_iff (n : Nat) (hg : n%48=4)
    (h13 : n%13=6) (_hn : 52≤n) :
    (13:Int)^(6+40*(n/48)) ∣ norm (splitTerm n) ↔ newer n=0 := by
  let j := n/48
  have he : n%2=0 := by omega
  have hk : 6+40*(n/48)≤n := by omega
  rw [norm_contact13_iff n _ he h13 hk]
  constructor
  · intro hd
    have hsz := recurrence_size_even n he (by omega)
    have hr : n/2=2+24*j := by dsimp [j]; omega
    have hgrowth := contact_precision_growth j
    unfold halfRadius at hsz
    rw [hr] at hsz
    have hp : 0<(13:Int)^(6+40*(n/48)) := Int.pow_pos (by decide)
    dsimp [j] at hsz hgrowth
    exact small_multiple_zero _ _ hp (by have h := hsz.1; omega) (by have h := hsz.2; omega) hd
  · intro hz
    rw [hz]
    exact ⟨0,by simp⟩

-- For a nonzero index on the gate, contact cannot reach the threshold.
theorem nonzero_contact_excluded (n : Nat) (hg : n%48=4)
    (h13 : n%13=6) (hn : 52≤n) (hz : newer n≠0) :
    ¬ ((13:Int)^(6+40*(n/48)) ∣ norm (splitTerm n)) :=
  fun h => hz ((high_norm_contact13_iff n hg h13 hn).mp h)


set_option maxHeartbeats 150000

-- Two-dimensional compression of the split 13-adic contact.
def pairSecond (n : Nat) : G :=
  gadd (gscale 34 (conj (gp A n))) (mul ⟨4,1⟩ (gp B n))

theorem pairSecond_norm_bounds (n : Nat) :
    841*(65:Int)^n ≤ norm (pairSecond n) ∧
    norm (pairSecond n) ≤ 1521*(65:Int)^n := by
  let a := gscale 34 (conj (gp A n))
  let b := mul ⟨4,1⟩ (gp B n)
  let R : Int := (65:Int)^n
  have ha : norm a=1156*R := by
    have hs (c : G) : norm (gscale 34 (conj c))=1156*norm c := by
      simp [norm,gscale,conj]
      grind
    dsimp [a]
    rw [hs,norm_gp]
    rfl
  have hb : norm b=17*R := by
    dsimp [b]
    rw [norm_mul,norm_gp]
    rfl
  have hlo : 8*norm (gadd a b)=7*norm a-56*norm b+norm (gadd a (gscale 8 b)) := by
    simp [norm,gadd,gscale]
    grind
  have hhi : 8*norm (gadd a b)=9*norm a+72*norm b-norm (gadd a (gscale (-8) b)) := by
    simp [norm,gadd,gscale]
    grind
  rw [ha,hb] at hlo hhi
  have hl := norm_nonneg (gadd a (gscale 8 b))
  have hh := norm_nonneg (gadd a (gscale (-8) b))
  have hp : 0<R := Int.pow_pos (by decide)
  change 841*R≤norm (gadd a b) ∧ norm (gadd a b)≤1521*R
  omega

theorem pairSecond_factor (k : Nat) :
    GDvd (conj (gp V (2*k))) (pairSecond (2*k)) := by
  let u := gp U (2*k)
  let v := gp V (2*k)
  have ha : gp A (2*k)=mul u v := factorA _
  have hb : gp B (2*k)=mul u (conj v) := factorB_even _
  refine ⟨gadd (gscale 34 (conj u)) (mul ⟨4,1⟩ u),?_⟩
  apply geq <;> simp [pairSecond,ha,hb,mul,gadd,gscale,conj] <;> grind

theorem compressed_split_at_zero (n : Nat) (hz : newer n=0) :
    GDvd (conj (gp V n)) (pairSecond n) ∧
    GDvd (gp V n) (gadd ⟨(n:Int),0⟩ (pairSecond n)) ∧
    841*(65:Int)^n≤norm (pairSecond n) ∧
    norm (pairSecond n)≤1521*(65:Int)^n := by
  have hg := new_gate n hz
  have he : n=2*(n/2) := by omega
  have h := pairSecond_factor (n/2)
  rw [←he] at h
  have h2 := split_contact (n/2) (by rwa [←he])
  rw [←he] at h2
  exact ⟨h,h2,(pairSecond_norm_bounds n).1,(pairSecond_norm_bounds n).2⟩

-- The two Gaussian summands give a projective vector (n,z).
-- This identity is valid without the zero hypothesis.
theorem pairSecond_real_readout (n : Nat) :
    newer n=2*(pairSecond n).re+(n:Int) := by
  simp [newer,pairSecond,gadd,gscale,conj,mul]
  omega

-- At a zero the other contact is conjugate, with sign, not independent.
theorem pairSecond_conjugate_contact (n : Nat) (hz : newer n=0) :
    gadd ⟨(n:Int),0⟩ (pairSecond n)=gscale (-1) (conj (pairSecond n)) := by
  have h := pairSecond_real_readout n
  rw [hz] at h
  apply geq <;> simp [gadd,gscale,conj] <;> omega


set_option maxHeartbeats 150000

-- Special two-dimensional split-contact determinant argument.
def SplitPair (k : Nat) (a : Int) (z : G) : Prop :=
  GDvd (conj (gp V k)) z ∧ GDvd (gp V k) (gadd ⟨a,0⟩ z)

def pairDet (a b : Int) (z w : G) : G :=
  gadd (gscale a w) (gscale (-b) z)

theorem V_inverse_power (k : Nat) :
    ∃ c : G, mul (gp (conj V) k) (gp ⟨11,0⟩ k)=gadd one (mul V c) := by
  induction k with
  | zero => exact ⟨⟨0,0⟩,by decide⟩
  | succ k ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨gadd (gadd c ⟨4,-10⟩) (mul V (mul c ⟨4,-10⟩)),?_⟩
    change mul (mul (gp (conj V) k) (conj V)) (mul (gp ⟨11,0⟩ k) ⟨11,0⟩) = _
    rw [mul_shuffle,hc]
    change mul (gadd one (mul V c)) ⟨33,-22⟩ = _
    apply geq <;> simp [mul,gadd,one,V] <;> grind

theorem split_scalar_divisor (k : Nat) (z : G)
    (h1 : GDvd (conj (gp V k)) z) (h2 : GDvd (gp V k) z) :
    GDvd ⟨(13:Int)^k,0⟩ z := by
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  obtain ⟨c,hc⟩ := V_inverse_power k
  have hh : mul a (gp (conj V) k)=mul (gp V k) b := by
    rw [gp_conj,mul_comm a _,←ha,hb]
  obtain ⟨q,hq⟩ := gaussian_cancel_power V (gp (conj V) k) (gp ⟨11,0⟩ k)
      c (by decide) hc k a b hh
  refine ⟨q,?_⟩
  rw [ha,hq,←mul_assoc,←gp_conj,←gp_product]
  have hv : mul (conj V) V=⟨13,0⟩ := by decide
  rw [hv,scalar_gp]

theorem split_pair_det_divisor (k : Nat) (a b : Int) (z w : G)
    (hz : SplitPair k a z) (hw : SplitPair k b w) :
    GDvd ⟨(13:Int)^k,0⟩ (pairDet a b z w) := by
  apply split_scalar_divisor k
  · have h := gdvd_sub (conj (gp V k)) _ _
        (gdvd_scale _ _ a hw.1) (gdvd_scale _ _ b hz.1)
    have he : gadd (gscale a w) (gscale (-1) (gscale b z))=pairDet a b z w := by
      apply geq <;> simp [gadd,gscale,pairDet] <;> grind
    rwa [he] at h
  · have h := gdvd_sub (gp V k) _ _
        (gdvd_scale _ _ a hw.2) (gdvd_scale _ _ b hz.2)
    have he : gadd (gscale a (gadd ⟨b,0⟩ w))
        (gscale (-1) (gscale b (gadd ⟨a,0⟩ z)))=pairDet a b z w := by
      apply geq <;> simp [gadd,gscale,pairDet] <;> grind
    rwa [he] at h

theorem norm_scalar (a : Int) (z : G) : norm (gscale a z)=a*a*norm z := by
  simp [norm,gscale]
  grind

theorem pair_det_lower (k : Nat) (a b : Int) (z w : G)
    (hz : SplitPair k a z) (hw : SplitPair k b w)
    (hne : pairDet a b z w≠⟨0,0⟩) :
    (13:Int)^k*(13:Int)^k≤norm (pairDet a b z w) := by
  obtain ⟨q,hq⟩ := split_pair_det_divisor k a b z w hz hw
  have hqne : q≠⟨0,0⟩ := by
    intro h
    apply hne
    rw [hq,h]
    apply geq <;> simp [mul]
  have hn := norm_pos q hqne
  have hnorm : norm (pairDet a b z w)=((13:Int)^k*(13:Int)^k)*norm q := by
    rw [hq,norm_mul]
    simp [norm]
  have h := Int.mul_le_mul_of_nonneg_left (show 1≤norm q by omega)
    (sq_nonneg_mul ((13:Int)^k))
  omega

theorem pair_det_upper (a b : Int) (z w : G) :
    norm (pairDet a b z w) ≤ 2*(a*a*norm w+b*b*norm z) := by
  have hh : norm (pairDet a b z w)+norm (gadd (gscale a w) (gscale b z)) =
    2*(a*a*norm w+b*b*norm z) := by
    simp [pairDet,norm,gadd,gscale]
    grind
  have hn := norm_nonneg (gadd (gscale a w) (gscale b z))
  omega

theorem split_pair_gap (k : Nat) (a b : Int) (z w : G)
    (hz : SplitPair k a z) (hw : SplitPair k b w)
    (hsmall : 2*(a*a*norm w+b*b*norm z)<(13:Int)^k*(13:Int)^k) :
    pairDet a b z w=⟨0,0⟩ := by
  by_cases h : pairDet a b z w=⟨0,0⟩
  · exact h
  · have hlo := pair_det_lower k a b z w hz hw h
    have hhi := pair_det_upper a b z w
    omega

-- Application to the original orbit, with the remaining comparator hypothesis explicit.
theorem zero_pair (n : Nat) (hz : newer n=0) :
    SplitPair n (n:Int) (pairSecond n) := by
  have h := compressed_split_at_zero n hz
  exact ⟨h.1,h.2.1⟩

theorem comparator_exclusion (n : Nat) (hz : newer n=0)
    (b : Int) (w : G) (hw : SplitPair n b w)
    (hne : pairDet (n:Int) b (pairSecond n) w≠⟨0,0⟩) :
    (13:Int)^n*(13:Int)^n≤
      2*((n:Int)*(n:Int)*norm w+b*b*norm (pairSecond n)) := by
  exact Int.le_trans (pair_det_lower n _ _ _ _ (zero_pair n hz) hw hne)
    (pair_det_upper _ _ _ _)

-- Exact sharpness for the reflected sublattice: its determinant
-- can be 2*13^k. This is a lattice statement, not an actual orbit zero.
theorem reflected_lattice_pair (k : Nat) (q : G) :
    SplitPair k (-2*(mul (conj (gp V k)) q).re) (mul (conj (gp V k)) q) := by
  constructor
  · exact ⟨q,rfl⟩
  · refine ⟨gscale (-1) (conj q),?_⟩
    have h : conj (mul (conj (gp V k)) q)=mul (gp V k) (conj q) := by
      rw [conj_mul]
      congr 1
      apply geq <;> simp [conj]
    rw [mul_scale,←h]
    apply geq <;> simp [gadd,gscale,conj] <;> grind

theorem reflected_lattice_det (k : Nat) (q t : G) :
    pairDet (-2*(mul (conj (gp V k)) q).re)
      (-2*(mul (conj (gp V k)) t).re)
      (mul (conj (gp V k)) q) (mul (conj (gp V k)) t) =
       ⟨0,-2*(13:Int)^k*(q.re*t.im-q.im*t.re)⟩ := by
  have h : norm (conj (gp V k))=(13:Int)^k := by
    rw [norm_conj,norm_gp]
    rfl
  unfold norm at h
  apply geq <;> simp [pairDet,gadd,gscale,mul] <;> grind

theorem reflected_lattice_sharp (k : Nat) :
    ∃ a b : Int, ∃ z w : G, SplitPair k a z ∧ SplitPair k b w ∧
      pairDet a b z w=⟨0,-2*(13:Int)^k⟩ := by
  refine ⟨_,_,_,_,reflected_lattice_pair k ⟨1,0⟩,
      reflected_lattice_pair k ⟨0,1⟩,?_⟩
  rw [reflected_lattice_det]
  simp


-- All integer height inequalities used in the dimension-two reduction.
theorem pair_input_growth (m : Nat) :
    (256+m)^10*1521^11*15625^(256+m) ≤ 841^5*28561^(256+m) := by
  induction m with
  | zero => decide
  | succ m ih =>
    let n := 256+m
    change n^10*1521^11*15625^n ≤ 841^5*28561^n at ih
    change (n+1)^10*1521^11*15625^(n+1) ≤ 841^5*28561^(n+1)
    have h : 32*(n+1)≤33*n := by dsimp [n]; omega
    have hp := Nat.pow_le_pow_left h 10
    rw [Nat.mul_pow,Nat.mul_pow] at hp
    have hc : 33^10*15625≤32^10*28561 := by decide
    have hs : 32^10*((n+1)^10*1521^11*15625^(n+1)) ≤
        32^10*(841^5*28561^(n+1)) := by
      calc
        _ = (32^10*(n+1)^10)*(1521^11*15625^n)*15625 := by rw [Nat.pow_succ 15625 n]; ac_rfl
        _ ≤ (33^10*n^10)*(1521^11*15625^n)*15625 :=
          Nat.mul_le_mul (Nat.mul_le_mul hp (Nat.le_refl _)) (Nat.le_refl _)
        _ = (33^10*15625)*(n^10*1521^11*15625^n) := by ac_rfl
        _ ≤ (32^10*28561)*(841^5*28561^n) := Nat.mul_le_mul hc ih
        _ = _ := by rw [Nat.pow_succ 28561 n]; ac_rfl
    exact Nat.le_of_mul_le_mul_left hs (by decide)

-- Exponential lower bound for coefficients in an actual annihilating relation.
-- Does not assume the proposed effective subspace theorem.
theorem pair_relation_coefficient (n : Nat) (c d : G)
    (hd : d≠⟨0,0⟩)
    (hr : gadd (gscale (n:Int) c) (mul d (pairSecond n))=⟨0,0⟩) :
    841*(13:Int)^n<norm c := by
  have he : mul d (pairSecond n)=gscale (-(n:Int)) c := by
    have hre := congrArg G.re hr
    have him := congrArg G.im hr
    apply geq <;> simp [gadd,gscale,mul] at hre him ⊢ <;> grind
  have hh := congrArg norm he
  rw [norm_mul,norm_scalar] at hh
  have hsq : (-(n:Int))*(-(n:Int))=(n:Int)*(n:Int) := by grind
  rw [hsq] at hh
  have hn := norm_pos d hd
  have hz := norm_nonneg (pairSecond n)
  have hlo := (pairSecond_norm_bounds n).1
  have hm := Int.mul_le_mul_of_nonneg_right (show 1≤norm d by omega) hz
  have hb : 841*(65:Int)^n≤(n:Int)*(n:Int)*norm c := by omega
  by_cases h : 841*(13:Int)^n<norm c
  · exact h
  · have hle : norm c≤841*(13:Int)^n := by omega
    have hn2 := sq_nonneg_mul (n:Int)
    have h1 := Int.mul_le_mul_of_nonneg_left hle hn2
    have hp : 0<841*(13:Int)^n := Int.mul_pos (by decide) (Int.pow_pos (by decide))
    have h2 := Int.mul_lt_mul_of_pos_right (n_sq_lt_five n) hp
    have h3 : (5:Int)^n*(841*(13:Int)^n)=841*(65:Int)^n := by
      rw [←power_five_thirteen]
      ac_rfl
    omega

-- Explicit rank-one box bound, a one-level gap principle.
theorem contact_box_growth (m : Nat) :
    6084*(16+m)^2*65^(16+m)<169^(16+m) := by
  induction m with
  | zero => decide
  | succ m ih =>
    let n := 16+m
    change 6084*n^2*65^n<169^n at ih
    change 6084*(n+1)^2*65^(n+1)<169^(n+1)
    have hn : 3≤n := by dsimp [n]; omega
    have hn2 : (n+1)^2≤2*n^2 := by
      have h := Nat.mul_le_mul_left n hn
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
      grind
    calc
      _ = 6084*(n+1)^2*65^n*65 := by rw [Nat.pow_succ 65 n]; ac_rfl
      _ ≤ 6084*(2*n^2)*65^n*65 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl _) hn2) (Nat.le_refl _)) (Nat.le_refl _)
      _ = (6084*n^2*65^n)*130 := by change _ = (6084*n^2*65^n)*(2*65); ac_rfl
      _ < 169^n*130 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ 169^n*169 := Nat.mul_le_mul (Nat.le_refl _) (by decide)
      _ = _ := by rw [Nat.pow_succ]

theorem contact_box_rank_one (k : Nat) (hk : 16≤k)
    (a b : Int) (z w : G)
    (hz : SplitPair k a z) (hw : SplitPair k b w)
    (ha : a*a≤(k:Int)*(k:Int)) (hb : b*b≤(k:Int)*(k:Int))
    (hzn : norm z≤1521*(65:Int)^k) (hwn : norm w≤1521*(65:Int)^k) :
    pairDet a b z w=⟨0,0⟩ := by
  have hg := contact_box_growth (k-16)
  have he : 16+(k-16)=k := by omega
  rw [he] at hg
  have hgi : (6084:Int)*(k:Int)^2*(65:Int)^k<(169:Int)^k := by
    have hh : ((6084*k^2*65^k:Nat):Int)<((169^k:Nat):Int) := by omega
    simp only [Int.natCast_mul,Int.natCast_pow] at hh
    have hc1 : ((6084:Nat):Int)=6084 := by decide
    have hc2 : ((65:Nat):Int)=65 := by decide
    have hc3 : ((169:Nat):Int)=169 := by decide
    rw [hc1,hc2,hc3] at hh
    exact hh
  have h1 := Int.mul_le_mul_of_nonneg_right ha (norm_nonneg w)
  have h2 := Int.mul_le_mul_of_nonneg_left hwn (sq_nonneg_mul (k:Int))
  have h3 := Int.mul_le_mul_of_nonneg_right hb (norm_nonneg z)
  have h4 := Int.mul_le_mul_of_nonneg_left hzn (sq_nonneg_mul (k:Int))
  have h5 : 2*((k:Int)*(k:Int)*(1521*(65:Int)^k)+
          (k:Int)*(k:Int)*(1521*(65:Int)^k)) =
        6084*(k:Int)^2*(65:Int)^k := by simp [Int.pow_succ]; grind
  have hpow : (13:Int)^k*(13:Int)^k=(169:Int)^k := by rw [power_square]; rfl
  apply split_pair_gap k a b z w hz hw
  omega


set_option maxHeartbeats 200000

-- Monotonicity of the two divisibility contacts.
theorem gdvd_trans2 (a b c : G) (h1 : GDvd a b) (h2 : GDvd b c) :
    GDvd a c := by
  obtain ⟨x,hx⟩ := h1
  obtain ⟨y,hy⟩ := h2
  exact ⟨mul x y,by rw [hy,hx,mul_assoc]⟩

theorem gp_dvd_lower (a : G) (k m : Nat) (h : k≤m) :
    GDvd (gp a k) (gp a m) := by
  refine ⟨gp a (m-k),?_⟩
  rw [←gp_add,show k+(m-k)=m by omega]

theorem split_pair_descend (k m : Nat) (h : k≤m) (a : Int) (z : G)
    (hz : SplitPair m a z) : SplitPair k a z := by
  constructor
  · have hh := gp_dvd_lower (conj V) k m h
    rw [gp_conj,gp_conj] at hh
    exact gdvd_trans2 _ _ _ hh hz.1
  · exact gdvd_trans2 _ _ _ (gp_dvd_lower V k m h) hz.2

set_option exponentiation.threshold 1024
-- Overlapping boxes, with a 20 percent relative width.
theorem cross_block_growth (j : Nat) :
    6084*(6*(64+j)+4)^2*65^(6*(64+j)+4)<169^(5*(64+j)) := by
  induction j with
  | zero => decide
  | succ j ih =>
    let t := 64+j
    let x := 6*t+4
    change 6084*x^2*65^x<169^(5*t) at ih
    change 6084*(6*(64+(j+1))+4)^2*65^(6*(64+(j+1))+4)<169^(5*(64+(j+1)))
    rw [show 6*(64+(j+1))+4=x+6 by dsimp [x,t]; omega,
        show 5*(64+(j+1))=5*t+5 by dsimp [t]; omega,
        Nat.pow_add 65 x 6,Nat.pow_add 169 (5*t) 5]
    have h : 32*(x+6)≤33*x := by dsimp [x,t]; omega
    have hp := Nat.pow_le_pow_left h 2
    rw [Nat.mul_pow,Nat.mul_pow] at hp
    have hc : 33^2*65^6≤32^2*169^5 := by decide
    have hs : 32^2*(6084*(x+6)^2*(65^x*65^6)) <
        32^2*(169^(5*t)*169^5) := by
      calc
        _ = (32^2*(x+6)^2)*(6084*65^x)*65^6 := by ac_rfl
        _ ≤ (33^2*x^2)*(6084*65^x)*65^6 :=
          Nat.mul_le_mul (Nat.mul_le_mul hp (Nat.le_refl _)) (Nat.le_refl _)
        _ = (33^2*65^6)*(6084*x^2*65^x) := by ac_rfl
        _ < (33^2*65^6)*169^(5*t) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ ≤ (32^2*169^5)*169^(5*t) := Nat.mul_le_mul_right _ hc
        _ = _ := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_left hs

theorem cross_box_growth (k m : Nat) (hk : 320≤k)
    (hm : m≤k+k/5) : 6084*m^2*65^m<169^k := by
  let t := k/5
  have ht : 64≤t := by dsimp [t]; omega
  have hm' : m≤6*t+4 := by dsimp [t]; omega
  have hk' : 5*t≤k := by dsimp [t]; omega
  have hb := cross_block_growth (t-64)
  rw [show 64+(t-64)=t by omega] at hb
  have h1 := Nat.pow_le_pow_left hm' 2
  have h2 := Nat.pow_le_pow_right (show 0<65 by decide) hm'
  have h3 := Nat.pow_le_pow_right (show 0<169 by decide) hk'
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl _) h1) h2)
    (Nat.lt_of_lt_of_le hb h3)

theorem cross_box_rank_one_common (k m : Nat) (hk : 320≤k) (hkm : k≤m)
    (hm : m≤k+k/5) (a b : Int) (z w : G)
    (hz : SplitPair k a z) (hw : SplitPair k b w)
    (ha : a*a≤(k:Int)*(k:Int)) (hb : b*b≤(m:Int)*(m:Int))
    (hzn : norm z≤1521*(65:Int)^k) (hwn : norm w≤1521*(65:Int)^m) :
    pairDet a b z w=⟨0,0⟩ := by
  have hg := cross_box_growth k m hk hm
  have hgi : (6084:Int)*(m:Int)^2*(65:Int)^m<(169:Int)^k := by
    have hh : ((6084*m^2*65^m:Nat):Int)<((169^k:Nat):Int) := by omega
    simp only [Int.natCast_mul,Int.natCast_pow] at hh
    have hc1 : ((6084:Nat):Int)=6084 := by decide
    have hc2 : ((65:Nat):Int)=65 := by decide
    have hc3 : ((169:Nat):Int)=169 := by decide
    rw [hc1,hc2,hc3] at hh
    exact hh
  have hks : (k:Int)*(k:Int)≤(m:Int)*(m:Int) :=
    square_le_of_nonneg (k:Int) (m:Int) (by omega) (by omega)
  have hp0 := Nat.pow_le_pow_right (show 0<65 by decide) hkm
  have hp : (65:Int)^k≤(65:Int)^m := by
    have hh : ((65^k:Nat):Int)≤((65^m:Nat):Int) := by omega
    simpa only [Int.natCast_pow,show ((65:Nat):Int)=65 by decide] using hh
  have hpn := Int.mul_le_mul_of_nonneg_left hp (show (0:Int)≤1521 by decide)
  have hz' : norm z≤1521*(65:Int)^m := by omega
  have ha' : a*a≤(m:Int)*(m:Int) := by omega
  have h1 := Int.mul_le_mul_of_nonneg_right ha' (norm_nonneg w)
  have h2 := Int.mul_le_mul_of_nonneg_left hwn (sq_nonneg_mul (m:Int))
  have h3 := Int.mul_le_mul_of_nonneg_right hb (norm_nonneg z)
  have h4 := Int.mul_le_mul_of_nonneg_left hz' (sq_nonneg_mul (m:Int))
  have h5 : 2*((m:Int)*(m:Int)*(1521*(65:Int)^m)+
          (m:Int)*(m:Int)*(1521*(65:Int)^m)) =
        6084*(m:Int)^2*(65:Int)^m := by simp [Int.pow_succ]; grind
  have hpow : (13:Int)^k*(13:Int)^k=(169:Int)^k := by rw [power_square]; rfl
  apply split_pair_gap k a b z w hz hw
  omega


theorem cross_box_rank_one (k m : Nat) (hk : 320≤k) (hkm : k≤m)
    (hm : m≤k+k/5) (a b : Int) (z w : G)
    (hz : SplitPair k a z) (hw : SplitPair m b w)
    (ha : a*a≤(k:Int)*(k:Int)) (hb : b*b≤(m:Int)*(m:Int))
    (hzn : norm z≤1521*(65:Int)^k) (hwn : norm w≤1521*(65:Int)^m) :
    pairDet a b z w=⟨0,0⟩ :=
  cross_box_rank_one_common k m hk hkm hm a b z w hz
    (split_pair_descend k m hkm b w hw) ha hb hzn hwn

-- At an actual zero, the compressed coordinate has exact norm depth n.
theorem zero_pair_norm_exact (n : Nat) (hz : newer n=0) :
    ∃ r : Int, norm (pairSecond n)=(13:Int)^n*r ∧ r%13=3 := by
  obtain ⟨r,hr,hmod⟩ := (exact_norm_contacts n hz).2
  have h := pairSecond_conjugate_contact n hz
  change splitTerm n=gscale (-1) (conj (pairSecond n)) at h
  rw [h,norm_neg_scale,norm_conj] at hr
  exact ⟨r,hr,hmod⟩

theorem split_pair_norm_dvd (k : Nat) (a : Int) (z : G)
    (h : SplitPair k a z) : (13:Int)^k ∣ norm z := by
  have hh := gdvd_norm _ _ h.1
  rw [norm_conj,norm_gp] at hh
  exact hh

-- A proportional point that lifts a terminal line must have its
-- scalar coordinate divisible by 13. No primality axiom is used.
theorem terminal_line_lift (n m : Nat) (hz : newer n=0)
    (hm : n<m) (b : Int) (w : G) (hw : SplitPair m b w)
    (hdet : pairDet (n:Int) b (pairSecond n) w=⟨0,0⟩) :
    b%13=0 := by
  have he : gscale (n:Int) w=gscale b (pairSecond n) := by
    have hr := congrArg G.re hdet
    have hi := congrArg G.im hdet
    apply geq <;> simp [pairDet,gadd,gscale,Int.neg_mul] at hr hi ⊢ <;> omega
  have hn := congrArg norm he
  rw [norm_scalar,norm_scalar] at hn
  obtain ⟨r,hr,hmod⟩ := zero_pair_norm_exact n hz
  obtain ⟨s,hs⟩ := split_pair_norm_dvd (n+1) b w
    (split_pair_descend (n+1) m (by omega) b w hw)
  rw [hs,hr,Int.pow_succ] at hn
  have hcancel : (13:Int)^n*((n:Int)*(n:Int)*13*s)=
      (13:Int)^n*(b*b*r) := by grind
  have hp : 0<(13:Int)^n := Int.pow_pos (by decide)
  have h := Int.eq_of_mul_eq_mul_left (show (13:Int)^n≠0 by omega) hcancel
  have hdiv : (13:Int) ∣ b*b*r := ⟨(n:Int)*(n:Int)*s,by grind⟩
  obtain ⟨q,hq⟩ := hdiv
  have hrem : (b*b*r)%13=0 := by rw [hq,Int.mul_emod]; simp
  rw [Int.mul_emod (b*b) r 13,hmod,Int.mul_emod b b 13] at hrem
  let a : Fin 13 := ⟨(b%13).toNat,by omega⟩
  have ha : (a.val:Int)=b%13 := by dsimp [a]; omega
  have htab : ∀ a : Fin 13, (a.val*a.val*3)%13=0 → a.val=0 := by decide
  have hc : ((a.val*a.val*3:Nat):Int)%13=0 := by
    rw [Int.natCast_mul,Int.natCast_mul,ha]
    omega
  have hzero : (a.val*a.val*3)%13=0 := by omega
  have hh := htab a hzero
  omega

theorem terminal_window_empty (n m : Nat) (hz : newer n=0)
    (hm : n<m) (hwin : m≤n+n/5) (b : Int) (w : G)
    (hunit : b%13≠0) (hb : b*b≤(m:Int)*(m:Int))
    (hwn : norm w≤1521*(65:Int)^m) :
    ¬ SplitPair m b w := by
  intro hw
  have hg := crt_gate n hz
  have hn : 320≤n := by omega
  have hd := cross_box_rank_one n m hn (by omega) hwin (n:Int) b
    (pairSecond n) w (zero_pair n hz) hw (by omega) hb
    (pairSecond_norm_bounds n).2 hwn
  exact hunit (terminal_line_lift n m hz hm b w hw hd)


-- Scalar divisibility and conjugation, used to identify exactly which
-- nearby orbit points can be comparators.
theorem gdvd_add2 (d a b : G) (ha : GDvd d a) (hb : GDvd d b) :
    GDvd d (gadd a b) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  exact ⟨gadd x y,by rw [hx,hy,mul_gadd]⟩

theorem gdvd_conj2 (d a : G) (h : GDvd d a) :
    GDvd (conj d) (conj a) := by
  obtain ⟨q,hq⟩ := h
  exact ⟨conj q,by rw [hq,conj_mul]⟩

theorem scalar_contact_iff (k : Nat) (a : Int) :
    GDvd (gp V k) ⟨a,0⟩ ↔ (13:Int)^k ∣ a := by
  constructor
  · intro h
    have hh := gdvd_conj2 _ _ h
    have hc : conj (⟨a,0⟩:G)=⟨a,0⟩ := by apply geq <;> simp [conj]
    rw [hc] at hh
    obtain ⟨q,hq⟩ := split_scalar_divisor k _ hh h
    refine ⟨q.re,?_⟩
    have hr := congrArg G.re hq
    simpa [mul] using hr
  · rintro ⟨q,hq⟩
    have h1 : GDvd (gp V k) ⟨(13:Int)^k,0⟩ := by
      refine ⟨gp (conj V) k,?_⟩
      rw [←gp_product,show mul V (conj V)=⟨13,0⟩ by decide,scalar_gp]
    have h2 : GDvd ⟨(13:Int)^k,0⟩ ⟨a,0⟩ := by
      refine ⟨⟨q,0⟩,?_⟩
      apply geq <;> simp [mul,hq]
    exact gdvd_trans2 _ _ _ h1 h2

theorem orbit_contact_iff (k m : Nat) (hkm : k≤m) (he : m%2=0) :
    SplitPair k (m:Int) (pairSecond m) ↔ (13:Int)^k ∣ newer m := by
  let z := pairSecond m
  have hm : m=2*(m/2) := by omega
  have hfirst := pairSecond_factor (m/2)
  rw [←hm] at hfirst
  have hpow := gp_dvd_lower (conj V) k m hkm
  rw [gp_conj,gp_conj] at hpow
  have hz : GDvd (conj (gp V k)) z := gdvd_trans2 _ _ _ hpow hfirst
  have hc := gdvd_conj2 _ _ hz
  have hc0 : conj (conj (gp V k))=gp V k := by apply geq <;> simp [conj]
  rw [hc0] at hc
  have hread := pairSecond_real_readout m
  change newer m=2*z.re+(m:Int) at hread
  have hsum : gadd (gadd ⟨(m:Int),0⟩ z) (conj z)=⟨newer m,0⟩ := by
    apply geq <;> simp [gadd,conj] <;> omega
  constructor
  · intro h
    have hh := gdvd_add2 _ _ _ h.2 hc
    rw [hsum] at hh
    exact (scalar_contact_iff k _).mp hh
  · intro h
    have hh := gdvd_sub (gp V k) _ _ ((scalar_contact_iff k _).mpr h) hc
    have hid : gadd ⟨newer m,0⟩ (gscale (-1) (conj z))=gadd ⟨(m:Int),0⟩ z := by
      apply geq <;> simp [gadd,gscale,conj] <;> omega
    rw [hid] at hh
    exact ⟨hz,hh⟩

-- A distinct nearby orbital observation cannot supply the desired
-- comparator even at the original depth n, not just at its own depth m.
theorem nearby_orbit_contact_excluded (n m : Nat) (hz : newer n=0)
    (hm : n<m) (hwin : m≤n+n/5) (he : m%2=0) :
    ¬ ((13:Int)^n ∣ newer m) := by
  intro h
  have hw := (orbit_contact_iff n m (by omega) he).mpr h
  have hg := crt_gate n hz
  have hn : 320≤n := by omega
  have hd := cross_box_rank_one_common n m hn (by omega) hwin (n:Int) (m:Int)
    (pairSecond n) (pairSecond m) (zero_pair n hz) hw (by omega) (by omega)
    (pairSecond_norm_bounds n).2 (pairSecond_norm_bounds m).2
  have hr := congrArg G.re hd
  simp [pairDet,gadd,gscale,Int.neg_mul] at hr
  have h1 := pairSecond_real_readout n
  have h2 := pairSecond_real_readout m
  have hh : (n:Int)*newer m=(m:Int)*newer n := by grind
  rw [hz,Int.mul_zero] at hh
  have hmzero : newer m=0 := (Int.mul_eq_zero.mp hh).resolve_left (by omega)
  have heq := at_most_one_zero n m hz hmzero
  omega


set_option maxHeartbeats 200000

def invP (n : Nat) : Int := (gp (conj V) n).re
def invQ (n : Nat) : Int := (gp (conj V) n).im
def invM (n : Nat) : Int := (13:Int)^n
def invX (n : Nat) : Int := -((n/2:Nat):Int)

theorem inv_p_unit (n : Nat) (hg : n%48=4) : invP n%13=11 := by
  let k := n/48
  have he : n=4+48*k := by dsimp [k]; omega
  have h := phase_general 13 (conj V) 4 48
    ⟨((gp (conj V) 52).re-(gp (conj V) 4).re)/13,
     ((gp (conj V) 52).im-(gp (conj V) 4).im)/13,by decide,by decide⟩ k
  rw [←he] at h
  obtain ⟨a,b,ha,hb⟩ := h
  have h4 : (gp (conj V) 4).re= -119 := by decide
  unfold invP
  omega

def invSeries (t : Int) : Nat → Int
  | 0 => 0
  | k+1 => 1+t*invSeries t k

theorem inv_series_identity (t : Int) (k : Nat) :
    (1-t)*invSeries t k=1-t^k := by
  induction k with
  | zero => simp [invSeries]
  | succ k ih =>
    rw [invSeries,Int.pow_succ]
    grind

def inverseP (n : Nat) : Int :=
  6*invSeries (1-6*invP n) n

theorem inverse_p_certificate (n : Nat) (hg : n%48=4) :
    ∃ c : Int, invP n*inverseP n=1+invM n*c := by
  let t := (1-6*invP n)/13
  have hu := inv_p_unit n hg
  have ht : 1-6*invP n=13*t := by dsimp [t]; omega
  have h := inv_series_identity (1-6*invP n) n
  have hprod : invP n*inverseP n=1-(1-6*invP n)^n := by
    unfold inverseP
    grind
  refine ⟨-(t^n),?_⟩
  rw [hprod,ht,Int.mul_pow]
  unfold invM
  grind

theorem inverse_norm_pq (n : Nat) :
    invP n*invP n+invQ n*invQ n=invM n := by
  have h : norm (gp (conj V) n)=(13:Int)^n := by rw [norm_gp]; rfl
  exact h

theorem inverse_divisor_iff (n : Nat) (hg : n%48=4) (x y : Int) :
    GDvd (gp (conj V) n) ⟨x,y⟩ ↔ invM n ∣ invP n*y-invQ n*x := by
  let p := invP n
  let q := invQ n
  let M := invM n
  have hn := inverse_norm_pq n
  change p*p+q*q=M at hn
  obtain ⟨c,hc⟩ := inverse_p_certificate n hg
  change p*inverseP n=1+M*c at hc
  change GDvd ⟨p,q⟩ ⟨x,y⟩ ↔ M ∣ p*y-q*x
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w.im,?_⟩
    have hr := congrArg G.re hw
    have hi := congrArg G.im hw
    simp [mul] at hr hi
    grind
  · rintro ⟨b,hb⟩
    have hd : p*(p*x+q*y)=M*(x+q*b) := by grind
    let a := inverseP n*(x+q*b)-c*(p*x+q*y)
    have ha : p*x+q*y=M*a := by dsimp [a]; grind
    have hp : 0<M := Int.pow_pos (by decide)
    have hx : M*x=M*(p*a-q*b) := by grind
    have hy : M*y=M*(p*b+q*a) := by grind
    refine ⟨⟨a,b⟩,?_⟩
    apply geq
    · exact Int.eq_of_mul_eq_mul_left (by omega) hx
    · exact Int.eq_of_mul_eq_mul_left (by omega) hy

def inverseY (n : Nat) : Int :=
  let M := invM n
  let t := invX n*invQ n*inverseP n
  (t+M/2)%M-M/2

theorem inverse_y_class (n : Nat) (hg : n%48=4) :
    GDvd (gp (conj V) n) ⟨invX n,inverseY n⟩ := by
  let M := invM n
  let t := invX n*invQ n*inverseP n
  have hdiv := Int.emod_add_mul_ediv (t+M/2) M
  have hy : inverseY n=t-M*((t+M/2)/M) := by
    change (t+M/2)%M-M/2=_
    omega
  obtain ⟨c,hc⟩ := inverse_p_certificate n hg
  apply (inverse_divisor_iff n hg _ _).mpr
  refine ⟨invX n*invQ n*c-invP n*((t+M/2)/M),?_⟩
  change invP n*inverseY n-invQ n*invX n=M*_
  rw [hy]
  dsimp [t]
  change invP n*inverseP n=1+M*c at hc
  grind

theorem inverse_y_center (n : Nat) :
    -(invM n/2)≤inverseY n ∧ inverseY n<invM n-invM n/2 := by
  let M := invM n
  have hp : 0<M := Int.pow_pos (by decide)
  have hlo := Int.emod_nonneg (invX n*invQ n*inverseP n+M/2) (show M≠0 by omega)
  have hhi := Int.emod_lt_of_pos (invX n*invQ n*inverseP n+M/2) hp
  change -(M/2)≤_ ∧ _<M-M/2
  change -(M/2)≤(invX n*invQ n*inverseP n+M/2)%M-M/2 ∧ (invX n*invQ n*inverseP n+M/2)%M-M/2<M-M/2
  omega

theorem inverse_same_x_difference (n : Nat) (hg : n%48=4) (x y w : Int)
    (hy : GDvd (gp (conj V) n) ⟨x,y⟩)
    (hw : GDvd (gp (conj V) n) ⟨x,w⟩) :
    invM n ∣ y-w := by
  obtain ⟨a,ha⟩ := (inverse_divisor_iff n hg x y).mp hy
  obtain ⟨b,hb⟩ := (inverse_divisor_iff n hg x w).mp hw
  obtain ⟨c,hc⟩ := inverse_p_certificate n hg
  refine ⟨inverseP n*(a-b)-c*(y-w),?_⟩
  grind

theorem inverse_center_unique (n : Nat) (hg : n%48=4) (y : Int)
    (hy : GDvd (gp (conj V) n) ⟨invX n,y⟩)
    (hl : -(invM n/2)≤y) (hu : y<invM n-invM n/2) :
    y=inverseY n := by
  have hd := inverse_same_x_difference n hg _ _ _ hy (inverse_y_class n hg)
  have hc := inverse_y_center n
  have hp : 0<invM n := Int.pow_pos (by decide)
  have hh := small_multiple_zero (y-inverseY n) (invM n) hp (by omega) (by omega) hd
  omega

-- Recover the inverse linear map on the U orbit.
def compressedU (u : G) : G := gadd (gscale 34 (conj u)) (mul ⟨4,1⟩ u)

theorem compressedU_inverse (u : G) :
    gadd (gscale 34 (conj (compressedU u)))
      (gscale (-1) (mul ⟨4,-1⟩ (compressedU u))) = gscale 1139 u := by
  apply geq <;> simp [compressedU,mul,gadd,gscale,conj] <;> grind


-- Every hypothetical zero has its imaginary coordinate in the centered
-- modular interval: its archimedean radius is smaller than the modulus.
theorem inverse_orbit_center (n : Nat) (hz : newer n=0) :
    -(invM n/2)≤(pairSecond n).im ∧
    (pairSecond n).im<invM n-invM n/2 := by
  have hg := new_gate n hz
  have hn := crt_gate n hz
  let r := halfRadius n
  have hr : 0<r := Int.pow_pos (by decide)
  have hs := halfRadius_square n (by omega)
  have hnorm := (pairSecond_norm_bounds n).2
  rw [←hs] at hnorm
  have hsq : (39*r)*(39*r)=1521*(r*r) := by grind
  change norm (pairSecond n)≤1521*(r*r) at hnorm
  have hy : (pairSecond n).im*(pairSecond n).im≤(39*r)*(39*r) := by
    have h := sq_nonneg_mul (pairSecond n).re
    unfold norm at hnorm
    omega
  have hyb : -(39*r)≤(pairSecond n).im ∧ (pairSecond n).im≤39*r := by
    constructor
    · by_cases h : -(39*r)≤(pairSecond n).im
      · exact h
      · have hh := square_lt_of_nonneg (39*r) (-(pairSecond n).im) (by omega) (by omega)
        have hneg : (-(pairSecond n).im)*(-(pairSecond n).im)=(pairSecond n).im*(pairSecond n).im := by grind
        omega
    · by_cases h : (pairSecond n).im≤39*r
      · exact h
      · have hh := square_lt_of_nonneg (39*r) (pairSecond n).im (by omega) (by omega)
        omega
  let j := n/48
  have hk : 6+40*j≤n := by dsimp [j]; omega
  have hpow := Nat.pow_le_pow_right (show 0<13 by decide) hk
  have hpowi : (13:Int)^(6+40*j)≤invM n := by
    have hh : ((13^(6+40*j):Nat):Int)≤((13^n:Nat):Int) := by omega
    simpa only [invM,Int.natCast_pow,show ((13:Nat):Int)=13 by decide] using hh
  have hgrowth := contact_precision_growth j
  have hri : n/2=2+24*j := by dsimp [j]; omega
  have hre : r=(65:Int)^(2+24*j) := by dsimp [r,halfRadius]; rw [hri]
  rw [←hre] at hgrowth
  omega

theorem inverse_reconstruction_iff (n : Nat) (hg : n%48=4) :
    newer n=0 ↔ pairSecond n=⟨invX n,inverseY n⟩ := by
  constructor
  · intro hz
    have hread := pairSecond_real_readout n
    have hx : (pairSecond n).re=invX n := by unfold invX; omega
    have hfactor := (zero_pair n hz).1
    rw [←gp_conj] at hfactor
    have he : pairSecond n=⟨invX n,(pairSecond n).im⟩ := geq _ _ hx rfl
    rw [he] at hfactor
    have hc := inverse_orbit_center n hz
    have hy := inverse_center_unique n hg _ hfactor hc.1 hc.2
    exact geq _ _ hx hy
  · intro h
    have hr := pairSecond_real_readout n
    rw [h] at hr
    simp [invX] at hr
    omega

-- Explicit recovered quotient, with no division ambiguity.
def inverseC (n : Nat) : G :=
  ⟨(invP n*invX n+invQ n*inverseY n)/invM n,
    (invP n*inverseY n-invQ n*invX n)/invM n⟩

theorem inverse_quotient_exact (n : Nat) (hg : n%48=4) :
    mul (gp (conj V) n) (inverseC n)=⟨invX n,inverseY n⟩ := by
  obtain ⟨c,hc⟩ := inverse_y_class n hg
  have hp := inverse_norm_pq n
  have hr := congrArg G.re hc
  have hi := congrArg G.im hc
  change invX n=invP n*c.re-invQ n*c.im at hr
  change inverseY n=invP n*c.im+invQ n*c.re at hi
  have h1 : invP n*invX n+invQ n*inverseY n=invM n*c.re := by grind
  have h2 : invP n*inverseY n-invQ n*invX n=invM n*c.im := by grind
  have hm : invM n≠0 := by have h : 0<invM n := Int.pow_pos (by decide); omega
  have he : inverseC n=c := by
    apply geq
    · change (invP n*invX n+invQ n*inverseY n)/invM n=c.re
      rw [h1,Int.mul_comm,Int.mul_ediv_cancel _ hm]
    · change (invP n*inverseY n-invQ n*invX n)/invM n=c.im
      rw [h2,Int.mul_comm,Int.mul_ediv_cancel _ hm]
  rw [he,←hc]

theorem compressedU_factor (n : Nat) (he : n%2=0) :
    pairSecond n=mul (gp (conj V) n) (compressedU (gp U n)) := by
  have hn : n=2*(n/2) := by omega
  have ha := factorA n
  have hb := factorB_even (n/2)
  rw [←hn] at hb
  rw [gp_conj]
  apply geq <;> simp [pairSecond,compressedU,ha,hb,gadd,gscale,mul,conj] <;> grind

def inverseUReadout (n : Nat) : G :=
  gadd (gscale 34 (conj (inverseC n)))
      (gscale (-1) (mul ⟨4,-1⟩ (inverseC n)))

theorem inverseU_at_zero (n : Nat) (hz : newer n=0) :
    inverseUReadout n=gscale 1139 (gp U n) := by
  have hg := new_gate n hz
  have h1 := (inverse_reconstruction_iff n hg).mp hz
  rw [compressedU_factor n (by omega),←inverse_quotient_exact n hg] at h1
  have hne : gp (conj V) n≠⟨0,0⟩ := by
    intro h
    have hn : norm (gp (conj V) n)=(13:Int)^n := by rw [norm_gp]; rfl
    rw [h] at hn
    have hp : 0<(13:Int)^n := Int.pow_pos (by decide)
    simp [norm] at hn
    omega
  have hc := mul_cancel_left _ _ _ hne h1
  unfold inverseUReadout
  rw [←hc]
  exact compressedU_inverse _

theorem inverseU_norm_necessary (n : Nat) (hz : newer n=0) :
    norm (inverseUReadout n)=1297321*(5:Int)^n := by
  rw [inverseU_at_zero n hz,norm_scalar,norm_gp]
  rfl


set_option maxHeartbeats 200000

-- A norm-5 orbit is selected by one nonzero residue at the split prime.
def phase5 (z : G) : Int := z.re-2*z.im

theorem phase5_mul_U (z : G) :
    phase5 (mul U z)=4*phase5 z+5*z.im := by
  simp [phase5,mul,U]
  grind

theorem phase5_mul (a b : G) :
    phase5 (mul a b)=phase5 a*phase5 b-5*a.im*b.im := by
  simp [phase5,mul]
  grind

theorem norm5_divide_U (z : G) (hn : norm z%5=0) (hu : phase5 z%5≠0) :
    GDvd U z := by
  let a := z.re
  let b := z.im
  let x := a%5
  let y := b%5
  have hn' : (x*x+y*y)%5=0 := by
    change (a*a+b*b)%5=0 at hn
    rw [Int.add_emod,Int.mul_emod a a 5,Int.mul_emod b b 5] at hn
    dsimp [x,y]
    rw [Int.add_emod]
    exact hn
  have hu' : (x-2*y)%5≠0 := by
    intro h
    apply hu
    change (a-2*b)%5=0
    have ha := Int.emod_add_mul_ediv a 5
    have hb := Int.emod_add_mul_ediv b 5
    dsimp [x,y] at h
    omega
  have ht : ∀ i j : Fin 5, (i.val*i.val+j.val*j.val)%5=0 →
      ((i.val:Int)-2*(j.val:Int))%5≠0 →
      ((i.val:Int)+2*(j.val:Int))%5=0 := by decide
  have hx0 : 0≤x := Int.emod_nonneg _ (by decide)
  have hy0 : 0≤y := Int.emod_nonneg _ (by decide)
  have hx5 : x<5 := Int.emod_lt_of_pos _ (by decide)
  have hy5 : y<5 := Int.emod_lt_of_pos _ (by decide)
  let i : Fin 5 := ⟨x.toNat,by omega⟩
  let j : Fin 5 := ⟨y.toNat,by omega⟩
  have hi : (i.val:Int)=x := by dsimp [i]; omega
  have hj : (j.val:Int)=y := by dsimp [j]; omega
  have hcast : ((i.val*i.val+j.val*j.val:Nat):Int)%5=0 := by
    rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul,hi,hj]
    exact hn'
  have hnat : (i.val*i.val+j.val*j.val)%5=0 := by omega
  have hunit : ((i.val:Int)-2*(j.val:Int))%5≠0 := by rw [hi,hj]; exact hu'
  have hres := ht i j hnat hunit
  rw [hi,hj] at hres
  have hdiv : (a+2*b)%5=0 := by
    have ha := Int.emod_add_mul_ediv a 5
    have hb := Int.emod_add_mul_ediv b 5
    dsimp [x,y] at hres
    omega
  let t := (a+2*b)/5
  have ht' : a+2*b=5*t := by dsimp [t]; omega
  refine ⟨⟨2*t-b,t⟩,?_⟩
  apply geq <;> simp [mul,U] <;> omega

theorem norm5_single_orientation (n : Nat) (z : G)
    (hn : norm z=(5:Int)^n) (hu : phase5 z%5≠0) :
    ∃ e : G, norm e=1 ∧ z=mul (gp U n) e := by
  induction n generalizing z with
  | zero =>
    exact ⟨z,by simpa using hn,by simp [gp,one,mul]⟩
  | succ n ih =>
    have hmod : norm z%5=0 := by rw [hn,Int.pow_succ,Int.mul_emod]; simp
    obtain ⟨w,hw⟩ := norm5_divide_U z hmod hu
    have hnorm := congrArg norm hw
    rw [norm_mul,hn,Int.pow_succ] at hnorm
    have hnw : norm w=(5:Int)^n := by change (5:Int)^n*5=5*norm w at hnorm; omega
    have huw : phase5 w%5≠0 := by
      intro h
      apply hu
      rw [hw,phase5_mul_U,Int.add_emod,Int.mul_emod 4 _ 5,Int.mul_emod 5 _ 5,h]
      simp
    obtain ⟨e,he,heq⟩ := ih w hnw huw
    refine ⟨e,he,?_⟩
    rw [hw,heq,gp_succ,←mul_assoc,mul_comm U (gp U n)]

theorem phase5_power_U (n : Nat) : phase5 (gp U n)%5=((4:Int)^n)%5 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [gp_succ,mul_comm _ U,phase5_mul_U,Int.add_emod,Int.mul_emod 4 _ 5,ih,Int.mul_emod 5 _ 5]
    rw [Int.pow_succ,Int.mul_comm ((4:Int)^n) 4,Int.mul_emod 4 ((4:Int)^n) 5]
    omega

theorem phase5_power_four (k : Nat) : ((4:Int)^(4*k))%5=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [show 4*(k+1)=4*k+4 by omega,Int.pow_add,Int.mul_emod,ih]; decide

theorem unit_phase5_unique (e : G) (hn : norm e=1) (hp : phase5 e%5=1) : e=one := by
  have h : e.re*e.re+e.im*e.im=1*1 := hn
  have hb := coordinate_bound e.re e.im 1 (by decide) h
  have ht : ∀ a b : Fin 3,
      ((a.val:Int)-1)*((a.val:Int)-1)+((b.val:Int)-1)*((b.val:Int)-1)=1 →
      (((a.val:Int)-1)-2*((b.val:Int)-1))%5=1 →
      (a.val:Int)-1=1 ∧ (b.val:Int)-1=0 := by decide
  let a : Fin 3 := ⟨(e.re+1).toNat,by omega⟩
  let b : Fin 3 := ⟨(e.im+1).toNat,by omega⟩
  have ha : (a.val:Int)-1=e.re := by dsimp [a]; omega
  have hc : (b.val:Int)-1=e.im := by dsimp [b]; omega
  have hh := ht a b (by rw [ha,hc]; exact hn) (by rw [ha,hc]; exact hp)
  rw [ha,hc] at hh
  exact geq _ _ hh.1 hh.2

theorem norm5_phase_selector (n : Nat) (hg : n%48=4) (z : G)
    (hn : norm z=(5:Int)^n) (hp : phase5 z%5=1) : z=gp U n := by
  obtain ⟨e,he,hz⟩ := norm5_single_orientation n z hn (by omega)
  have hk : n=4*(n/4) := by omega
  have hf := phase5_power_four (n/4)
  rw [←hk] at hf
  have hpow := phase5_power_U n
  rw [hf] at hpow
  rw [hz,phase5_mul,Int.sub_emod,Int.mul_emod (phase5 (gp U n)) _ 5,hpow] at hp
  have h5 : (5*(gp U n).im*e.im)%5=0 := by
    rw [Int.mul_assoc,Int.mul_emod]; simp
  rw [h5] at hp
  have hpe : phase5 e%5=1 := by omega
  rw [unit_phase5_unique e he hpe] at hz
  rw [mul_one] at hz
  exact hz

-- The inverse certificate no longer needs comparison with a huge power U^n.
def inverseCandidate (n : Nat) : G :=
  ⟨(inverseUReadout n).re/1139,(inverseUReadout n).im/1139⟩

theorem inverse_selector_iff (n : Nat) (hg : n%48=4) :
    newer n=0 ↔
      (inverseUReadout n).re%1139=0 ∧
      (inverseUReadout n).im%1139=0 ∧
      norm (inverseCandidate n)=(5:Int)^n ∧ phase5 (inverseCandidate n)%5=1 := by
  constructor
  · intro hz
    have h := inverseU_at_zero n hz
    have hr := congrArg G.re h
    have hi := congrArg G.im h
    simp [gscale] at hr hi
    have hc : inverseCandidate n=gp U n := by
      apply geq
      · change (inverseUReadout n).re/1139=_
        rw [hr,Int.mul_comm,Int.mul_ediv_cancel _ (by decide)]
      · change (inverseUReadout n).im/1139=_
        rw [hi,Int.mul_comm,Int.mul_ediv_cancel _ (by decide)]
    have hk : n=4*(n/4) := by omega
    have hf := phase5_power_four (n/4)
    rw [←hk] at hf
    refine ⟨by omega,by omega,?_,?_⟩
    · rw [hc,norm_gp]; rfl
    · rw [hc,phase5_power_U,hf]
  · rintro ⟨hr,hi,hn,hp⟩
    have hc := norm5_phase_selector n hg (inverseCandidate n) hn hp
    have hscale : inverseUReadout n=gscale 1139 (inverseCandidate n) := by
      apply geq <;> simp [inverseCandidate,gscale] <;> omega
    rw [hc] at hscale
    have hT := compressedU_inverse (gp U n)
    have hT' :
        gadd (gscale 34 (conj (inverseC n)))
          (gscale (-1) (mul ⟨4,-1⟩ (inverseC n))) =
        gadd (gscale 34 (conj (compressedU (gp U n))))
          (gscale (-1) (mul ⟨4,-1⟩ (compressedU (gp U n)))) := by
      rw [hT]
      exact hscale
    have h1 := congrArg G.re hT'
    have h2 := congrArg G.im hT'
    simp [gscale,gadd,mul,conj] at h1 h2
    have hC : inverseC n=compressedU (gp U n) := by
      apply geq <;> omega
    apply (inverse_reconstruction_iff n hg).mpr
    rw [compressedU_factor n (by omega),←hC,inverse_quotient_exact n hg]


set_option maxHeartbeats 150000

-- Boolean reduction: A = exact divisibility, B = norm, C = phase.
def BitA (n : Nat) : Prop :=
  (inverseUReadout n).re%1139=0 ∧ (inverseUReadout n).im%1139=0
def BitB (n : Nat) : Prop := norm (inverseCandidate n)=(5:Int)^n
def BitC (n : Nat) : Prop := phase5 (inverseCandidate n)%5=1

theorem inverse_compressed_identity (c : G) :
    compressedU (gadd (gscale 34 (conj c))
      (gscale (-1) (mul ⟨4,-1⟩ c)))=gscale 1139 c := by
  apply geq <;> simp [compressedU,mul,gadd,gscale,conj] <;> grind

theorem compressedU_scale (k : Int) (z : G) :
    compressedU (gscale k z)=gscale k (compressedU z) := by
  apply geq <;> simp [compressedU,mul,gadd,gscale,conj] <;> grind

theorem exact_candidate_compressed (n : Nat) (h : BitA n) :
    inverseC n=compressedU (inverseCandidate n) := by
  have hscale : inverseUReadout n=gscale 1139 (inverseCandidate n) := by
    obtain ⟨hr,hi⟩ := h
    apply geq <;> simp [inverseCandidate,gscale] <;> omega
  have h1 := inverse_compressed_identity (inverseC n)
  change compressedU (inverseUReadout n)=gscale 1139 (inverseC n) at h1
  rw [hscale,compressedU_scale] at h1
  have hr := congrArg G.re h1
  have hi := congrArg G.im h1
  apply geq <;> simp [gscale] at hr hi ⊢ <;> omega

theorem inverse_V_phase5 (n : Nat) (hg : n%48=4) :
    Cong 5 (gp (conj V) n) one := by
  let k := n/48
  have he : n=4+48*k := by dsimp [k]; omega
  have h := phase_general 5 (conj V) 4 48
    ⟨((gp (conj V) 52).re-(gp (conj V) 4).re)/5,
      ((gp (conj V) 52).im-(gp (conj V) 4).im)/5,by decide,by decide⟩ k
  rw [←he] at h
  exact cong_trans 5 _ _ _ h ⟨-24,-24,by decide,by decide⟩

-- A fixes C on the full index gate, independently of B.
theorem bitA_implies_bitC (n : Nat) (hg : n%48=4) (h5 : n%5=4)
    (hA : BitA n) : BitC n := by
  have h := inverse_quotient_exact n hg
  rw [exact_candidate_compressed n hA] at h
  have hv := inverse_V_phase5 n hg
  have hh := cong_mul_right 5 _ _ (compressedU (inverseCandidate n)) hv
  rw [h] at hh
  obtain ⟨a,b,ha,hb⟩ := hh
  rw [show mul one (compressedU (inverseCandidate n))=
    compressedU (inverseCandidate n) by apply geq <;> simp [one,mul]] at ha
  change invX n=(compressedU (inverseCandidate n)).re+5*a at ha
  have hreal (z : G) : (compressedU z).re=38*z.re-z.im := by
    simp [compressedU,gscale,gadd,mul,conj]
    omega
  rw [hreal] at ha
  have hx : invX n%5=3 := by unfold invX; omega
  unfold BitC phase5
  omega

theorem bit_patterns_100_110_excluded (n : Nat) (hg : n%48=4)
    (h5 : n%5=4) : ¬ (BitA n ∧ ¬ BitC n) := by
  rintro ⟨ha,hc⟩
  exact hc (bitA_implies_bitC n hg h5 ha)

theorem inverse_two_bit_iff (n : Nat) (hg : n%48=4) (h5 : n%5=4) :
    newer n=0 ↔ BitA n ∧ BitB n := by
  constructor
  · intro hz
    obtain ⟨hr,hi,hn,hp⟩ := (inverse_selector_iff n hg).mp hz
    exact ⟨⟨hr,hi⟩,hn⟩
  · rintro ⟨ha,hb⟩
    exact (inverse_selector_iff n hg).mpr
      ⟨ha.1,ha.2,hb,bitA_implies_bitC n hg h5 ha⟩

-- The two remaining tests are still tied to the same reconstructed point.
-- This generic certificate gives the exact residual parameter.
def inverseResidual (n : Nat) : G :=
  ⟨(inverseUReadout n).re%1139,(inverseUReadout n).im%1139⟩

theorem inverse_residual_decompose (n : Nat) :
    inverseUReadout n=gadd (gscale 1139 (inverseCandidate n)) (inverseResidual n) := by
  apply geq <;> simp [inverseCandidate,inverseResidual,gadd,gscale] <;> omega

theorem compressedU_add (z w : G) :
    compressedU (gadd z w)=gadd (compressedU z) (compressedU w) := by
  apply geq <;> simp [compressedU,mul,gadd,gscale,conj] <;> grind

theorem inverse_residual_relation (n : Nat) :
    (inverseResidual n).im=(38*(inverseResidual n).re)%1139 := by
  have h := inverse_compressed_identity (inverseC n)
  change compressedU (inverseUReadout n)=gscale 1139 (inverseC n) at h
  rw [inverse_residual_decompose n,compressedU_add,compressedU_scale] at h
  have hr := congrArg G.re h
  have hlin (z : G) : (compressedU z).re=38*z.re-z.im := by
    simp [compressedU,mul,gadd,gscale,conj]
    omega
  simp only [gadd,gscale] at hr
  rw [hlin (inverseResidual n)] at hr
  have h0 : 0≤(inverseResidual n).im := Int.emod_nonneg _ (by decide)
  have h1 : (inverseResidual n).im<1139 := Int.emod_lt_of_pos _ (by decide)
  omega

theorem inverse_bitA_one_residue (n : Nat) :
    BitA n ↔ (inverseResidual n).re=0 := by
  constructor
  · intro h
    exact h.1
  · intro h
    have hi := inverse_residual_relation n
    rw [h] at hi
    have hz : (inverseResidual n).im=0 := by simpa using hi
    exact ⟨h,hz⟩


-- Residual correction after the integer coordinate quotients.
def inverseCorrection (n : Nat) : G :=
  gadd (inverseC n) (gscale (-1) (compressedU (inverseCandidate n)))

theorem inverse_correction_scaled (n : Nat) :
    compressedU (inverseResidual n)=gscale 1139 (inverseCorrection n) := by
  have h := inverse_compressed_identity (inverseC n)
  change compressedU (inverseUReadout n)=gscale 1139 (inverseC n) at h
  rw [inverse_residual_decompose n,compressedU_add,compressedU_scale] at h
  have hr := congrArg G.re h
  have hi := congrArg G.im h
  apply geq <;> simp [gadd,gscale,inverseCorrection,Int.neg_mul] at hr hi ⊢ <;> omega

theorem inverse_correction_bounds (n : Nat) :
    0≤(inverseCorrection n).re ∧ (inverseCorrection n).re≤37 ∧
    -29≤(inverseCorrection n).im ∧ (inverseCorrection n).im≤0 := by
  have h := inverse_correction_scaled n
  have hr := congrArg G.re h
  have hi := congrArg G.im h
  simp only [compressedU,mul,gadd,gscale,conj] at hr hi
  have h0 : 0≤(inverseResidual n).re := Int.emod_nonneg _ (by decide)
  have h1 : (inverseResidual n).re<1139 := Int.emod_lt_of_pos _ (by decide)
  have h2 : 0≤(inverseResidual n).im := Int.emod_nonneg _ (by decide)
  have h3 : (inverseResidual n).im<1139 := Int.emod_lt_of_pos _ (by decide)
  omega

theorem inverse_V_phase24 (n : Nat) (hg : n%48=4) :
    Cong 24 (gp (conj V) n) one := by
  let k := n/48
  have he : n=4+48*k := by dsimp [k]; omega
  have h := phase_general 24 (conj V) 4 48
    ⟨((gp (conj V) 52).re-(gp (conj V) 4).re)/24,
      ((gp (conj V) 52).im-(gp (conj V) 4).im)/24,by decide,by decide⟩ k
  rw [←he] at h
  exact cong_trans 24 _ _ _ h ⟨-5,-5,by decide,by decide⟩

theorem inverse_V_im13 (n : Nat) (hg : n%48=4) : invQ n%13=10 := by
  let k := n/48
  have he : n=4+48*k := by dsimp [k]; omega
  have h := phase_general 13 (conj V) 4 48
    ⟨((gp (conj V) 52).re-(gp (conj V) 4).re)/13,
      ((gp (conj V) 52).im-(gp (conj V) 4).im)/13,by decide,by decide⟩ k
  rw [←he] at h
  obtain ⟨a,b,ha,hb⟩ := h
  have h4 : (gp (conj V) 4).im= -120 := by decide
  unfold invQ
  omega

theorem correction_readout (n : Nat) (hg : n%48=4)
    (hB : BitB n) (hC : BitC n) :
    newer n= -2*(invP n*(inverseCorrection n).re-
                    invQ n*(inverseCorrection n).im) := by
  have hc := norm5_phase_selector n hg (inverseCandidate n) hB hC
  have h := inverse_quotient_exact n hg
  have hCeq : inverseC n=gadd (compressedU (inverseCandidate n)) (inverseCorrection n) := by
    apply geq <;> simp [inverseCorrection,gadd,gscale] <;> omega
  rw [hCeq,hc,mul_gadd,←compressedU_factor n (by omega)] at h
  have hr := congrArg G.re h
  change (pairSecond n).re+
    ((gp (conj V) n).re*(inverseCorrection n).re-
      (gp (conj V) n).im*(inverseCorrection n).im)=invX n at hr
  have hread := pairSecond_real_readout n
  unfold invX at hr
  unfold invP invQ
  omega

theorem correction_re_zero (n : Nat) (hg : n%48=4) (h5 : n%5=4)
    (hB : BitB n) (hC : BitC n) : (inverseCorrection n).re=0 := by
  have hr := correction_readout n hg hB hC
  obtain ⟨a,b,ha,hb⟩ := inverse_V_phase24 n hg
  change invP n=1+24*a at ha
  change invQ n=0+24*b at hb
  have h48 := gate_mod48 n hg
  have hform : newer n= -2*(inverseCorrection n).re+
    48*(-a*(inverseCorrection n).re+b*(inverseCorrection n).im) := by
    rw [hr,ha,hb]
    grind
  have h24 : (inverseCorrection n).re%24=0 := by omega
  have hh := inverse_quotient_exact n hg
  have hc := cong_mul_right 5 _ _ (inverseC n) (inverse_V_phase5 n hg)
  rw [hh,show mul one (inverseC n)=inverseC n by apply geq <;> simp [one,mul]] at hc
  obtain ⟨s,t,hs,ht⟩ := hc
  change invX n=(inverseC n).re+5*s at hs
  have hx : invX n%5=3 := by unfold invX; omega
  have hphase : ((inverseCandidate n).re-2*(inverseCandidate n).im)%5=1 := hC
  have hcorr : (inverseCorrection n).re=(inverseC n).re-
      (38*(inverseCandidate n).re-(inverseCandidate n).im) := by
    simp [inverseCorrection,compressedU,gadd,gscale,mul,conj]
    omega
  have hmod : (inverseCorrection n).re%5=0 := by omega
  have hbnd := inverse_correction_bounds n
  omega

-- A high-precision gate already necessary at any zero excludes 011.
theorem bitsBC_imply_A_high_gate (n : Nat) (hg : n%48=4) (h5 : n%5=4)
    (h169 : newer n%169=0) (hB : BitB n) (hC : BitC n) : BitA n := by
  have h0 := correction_re_zero n hg h5 hB hC
  have hr := correction_readout n hg hB hC
  rw [h0,Int.mul_zero,Int.zero_sub] at hr
  have hread : newer n=(inverseCorrection n).im*(2*invQ n) := by grind
  have hq := inverse_V_im13 n hg
  let t := (4*invQ n-1)/13
  have ht : (2*invQ n)*2=1+13*t := by dsimp [t]; omega
  let s := newer n/169
  have hs : (inverseCorrection n).im*(2*invQ n)=(13:Int)^2*s := by
    have hh : (13:Int)^2=169 := by decide
    rw [hh,←hread]
    dsimp [s]
    omega
  obtain ⟨r,hr'⟩ := cancel_int_power 13 (2*invQ n) 2 t (by decide) ht 2
    (inverseCorrection n).im s hs
  have hpow : (13:Int)^2=169 := by decide
  rw [hpow] at hr'
  have hb := inverse_correction_bounds n
  have hi0 : (inverseCorrection n).im=0 := by omega
  have hh := inverse_correction_scaled n
  have hre := congrArg G.re hh
  have him := congrArg G.im hh
  simp only [compressedU,mul,gadd,gscale,conj] at hre him
  rw [h0] at hre
  rw [hi0] at him
  have he : (inverseResidual n).re=0 := by omega
  exact (inverse_bitA_one_residue n).mpr he

theorem inverse_two_bit_BC_iff_high_gate (n : Nat) (hg : n%48=4)
    (h5 : n%5=4) (h169 : newer n%169=0) :
    newer n=0 ↔ BitB n ∧ BitC n := by
  constructor
  · intro hz
    obtain ⟨hr,hi,hb,hc⟩ := (inverse_selector_iff n hg).mp hz
    exact ⟨hb,hc⟩
  · rintro ⟨hb,hc⟩
    exact (inverse_two_bit_iff n hg h5).mpr
      ⟨bitsBC_imply_A_high_gate n hg h5 h169 hb hc,hb⟩


set_option maxHeartbeats 200000

-- The prior index-product coprimality removes gcd normalization in ABC.
theorem abc_pair_norm_factor (n : Nat) (hz : newer n=0) :
    norm (pairSecond n)=(13:Int)^n*reduced13 n := by
  have hg := new_gate n hz
  have h := (norm_readout_even n (by omega)).1
  rw [hz,Int.mul_zero,Int.add_zero] at h
  have hh := pairSecond_conjugate_contact n hz
  change splitTerm n=gscale (-1) (conj (pairSecond n)) at hh
  rw [hh,norm_neg_scale,norm_conj] at h
  exact h

theorem abc_index_reduced_coprime (n : Nat) (hz : newer n=0) :
    (n:Int).gcd (reduced13 n)=1 := by
  apply Int.gcd_eq_one_iff.mpr
  intro d hd h13
  apply (Int.gcd_eq_one_iff.mp (index_product_coprime n hz)) d hd
  obtain ⟨q,hq⟩ := h13
  refine ⟨reduced5 n*q,?_⟩
  rw [hq]
  ac_rfl

theorem abc_index_norm_coprime (n : Nat) (hz : newer n=0) :
    (n:Int).gcd (norm (pairSecond n))=1 := by
  have hg := split_gates n hz
  have h13 : Nat.Coprime n 13 := coprime_13_of_unit n (by omega)
  have hc : Nat.Coprime n (reduced13 n).natAbs := by
    have h := abc_index_reduced_coprime n hz
    change Nat.gcd ((n:Int).natAbs) (reduced13 n).natAbs=1 at h
    simpa using h
  change Nat.gcd ((n:Int).natAbs) (norm (pairSecond n)).natAbs=1
  rw [abc_pair_norm_factor n hz,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  exact ((h13.pow_right n).mul_right hc).gcd_eq_one

theorem abc_half_im_coprime (n : Nat) (hz : newer n=0) :
    ((n/2:Nat):Int).gcd (pairSecond n).im=1 := by
  have hg := new_gate n hz
  have hread := pairSecond_real_readout n
  have hx : (pairSecond n).re= -((n/2:Nat):Int) := by omega
  have hn : (n:Int)=2*((n/2:Nat):Int) := by omega
  apply Int.gcd_eq_one_iff.mpr
  intro d hd hy
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,hb⟩ := hy
  apply (Int.gcd_eq_one_iff.mp (abc_index_norm_coprime n hz)) d
  · exact ⟨2*a,by rw [hn,ha]; ac_rfl⟩
  · refine ⟨d*(a*a+b*b),?_⟩
    simp [norm,hx,ha,hb]
    grind

theorem abc_primitive_norm_triple (n : Nat) (hz : newer n=0) :
    Nat.Coprime ((n/2)^2) (((pairSecond n).im.natAbs)^2) ∧
    (n/2)^2+((pairSecond n).im.natAbs)^2=(norm (pairSecond n)).natAbs := by
  have hg := new_gate n hz
  have hread := pairSecond_real_readout n
  have hx : (pairSecond n).re= -((n/2:Nat):Int) := by omega
  have hc := abc_half_im_coprime n hz
  change Nat.gcd (((n/2:Nat):Int).natAbs) (pairSecond n).im.natAbs=1 at hc
  have hc' : Nat.Coprime (n/2) (pairSecond n).im.natAbs := by
    rw [Int.natAbs_natCast] at hc
    exact hc
  refine ⟨(hc'.pow_left 2).pow_right 2,?_⟩
  have h1 : (((pairSecond n).re*(pairSecond n).re):Int).natAbs=(n/2)^2 := by
    rw [hx,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast,Nat.pow_succ,Nat.pow_one]
  have h2 : (((pairSecond n).im*(pairSecond n).im):Int).natAbs=((pairSecond n).im.natAbs)^2 := by
    rw [Int.natAbs_mul,Nat.pow_succ,Nat.pow_one]
  rw [←h1,←h2]
  unfold norm
  exact (Int.natAbs_add_of_nonneg (sq_nonneg_mul _) (sq_nonneg_mul _)).symm

-- Exact eight-coordinate polynomial encoding, retaining the known power.
def groupedOrbit (L : Nat) (p r q t : G) : G :=
  mul (mul (gp p L) r) (compressedU (mul (gp q L) t))

def groupedNorm (L : Nat) (p r q t : G) : Int :=
  (norm p)^L*norm r*norm (compressedU (mul (gp q L) t))

theorem grouped_norm_identity (L : Nat) (p r q t : G) :
    norm (groupedOrbit L p r q t)=groupedNorm L p r q t := by
  simp [groupedOrbit,groupedNorm,norm_mul,norm_gp]

theorem grouped_power_exact (a : G) (n L : Nat) :
    mul (gp (gp a (n/L)) L) (gp a (n%L))=gp a n := by
  rw [←gp_multiple,←gp_add,Nat.mul_comm (n/L) L,Nat.div_add_mod]

theorem grouped_orbit_exact (n L : Nat) (he : n%2=0) :
    groupedOrbit L (gp (conj V) (n/L)) (gp (conj V) (n%L))
      (gp U (n/L)) (gp U (n%L))=pairSecond n := by
  unfold groupedOrbit
  rw [grouped_power_exact,grouped_power_exact]
  exact (compressedU_factor n he).symm

theorem grouped_known_power (n L : Nat) (he : n%2=0) :
    norm (pairSecond n)=
      ((13:Int)^(n/L))^L*(13:Int)^(n%L)*
        norm (compressedU (gp U n)) := by
  rw [←grouped_orbit_exact n L he,grouped_norm_identity]
  unfold groupedNorm
  rw [grouped_power_exact,norm_gp,norm_gp]
  rfl

theorem grouped_sum_identity (L : Nat) (p r q t : G) :
    (groupedOrbit L p r q t).re^2+(groupedOrbit L p r q t).im^2=
      (norm p)^L*(norm r*norm (compressedU (mul (gp q L) t))) := by
  have h := grouped_norm_identity L p r q t
  unfold norm at h
  unfold groupedNorm at h
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
  exact h.trans (Int.mul_assoc _ _ _)

theorem congr_compressedU (M : Int) (a b : G) (h : Cong M a b) :
    Cong M (compressedU a) (compressedU b) := by
  obtain ⟨x,y,hx,hy⟩ := h
  refine ⟨38*x-y,x-30*y,?_ ,?_⟩
  all_goals simp [compressedU,mul,gadd,gscale,conj,hx,hy] <;> grind

theorem grouped_congruence (M : Int) (L : Nat) (p r q t P R Q T : G)
    (hp : Cong M p P) (hr : Cong M r R) (hq : Cong M q Q) (ht : Cong M t T) :
    Cong M (groupedOrbit L p r q t) (groupedOrbit L P R Q T) := by
  unfold groupedOrbit
  exact cong_mul_pair M _ _ _ _
    (cong_mul_pair M _ _ _ _ (cong_pow_general M _ _ hp L) hr)
    (congr_compressedU M _ _ (cong_mul_pair M _ _ _ _
      (cong_pow_general M _ _ hq L) ht))

-- Positive residue coordinates permit nonzero small replacements.
def positiveRem (M a : Int) : Int := (a-1)%M+1
def positiveG (M : Int) (a : G) : G := ⟨positiveRem M a.re,positiveRem M a.im⟩

theorem positiveRem_bounds (M a : Int) (hM : 0<M) :
    1≤positiveRem M a ∧ positiveRem M a≤M := by
  have h1 := Int.emod_nonneg (a-1) (show M≠0 by omega)
  have h2 := Int.emod_lt_of_pos (a-1) hM
  unfold positiveRem
  omega

theorem positiveG_bounds (M : Int) (a : G) (hM : 0<M) :
    1≤(positiveG M a).re ∧ (positiveG M a).re≤M ∧
    1≤(positiveG M a).im ∧ (positiveG M a).im≤M :=
  ⟨(positiveRem_bounds M a.re hM).1,(positiveRem_bounds M a.re hM).2,
   (positiveRem_bounds M a.im hM).1,(positiveRem_bounds M a.im hM).2⟩

theorem positiveG_cong (M : Int) (a : G) :
    Cong M a (positiveG M a) := by
  refine ⟨(a.re-1)/M,(a.im-1)/M,?_ ,?_⟩
  · have h := Int.emod_add_mul_ediv (a.re-1) M
    simp [positiveG,positiveRem]
    omega
  · have h := Int.emod_add_mul_ediv (a.im-1) M
    simp [positiveG,positiveRem]
    omega

theorem grouped_positive_replacement (M : Int) (L : Nat) (p r q t : G)
    (hM : 0<M) :
    ∃ P R Q T : G,
      Cong M p P ∧ Cong M r R ∧ Cong M q Q ∧ Cong M t T ∧
      (∀ a : G, a=P ∨ a=R ∨ a=Q ∨ a=T →
        1≤a.re ∧ a.re≤M ∧ 1≤a.im ∧ a.im≤M) ∧
      Cong M (groupedOrbit L p r q t) (groupedOrbit L P R Q T) ∧
      (groupedOrbit L P R Q T).re^2+(groupedOrbit L P R Q T).im^2=
        (norm P)^L*(norm R*norm (compressedU (mul (gp Q L) T))) := by
  refine ⟨positiveG M p,positiveG M r,positiveG M q,positiveG M t,
    positiveG_cong M p,positiveG_cong M r,positiveG_cong M q,positiveG_cong M t,?_ ,?_ ,?_⟩
  · intro a ha
    rcases ha with h|h|h|h
    all_goals rw [h]; exact positiveG_bounds M _ hM
  · exact grouped_congruence M L _ _ _ _ _ _ _ _
      (positiveG_cong M p) (positiveG_cong M r) (positiveG_cong M q) (positiveG_cong M t)
  · exact grouped_sum_identity _ _ _ _ _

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

#print axioms Orbital.cancel_int_power
#print axioms Orbital.gaussian_cancel_power
#print axioms Orbital.U_relation_height
#print axioms Orbital.split_relation_norm_bound

#print axioms Orbital.split_contact5
#print axioms Orbital.n_sq_lt_five
#print axioms Orbital.no_small_relation_on_gate
#print axioms Orbital.rectangle_no_small_relation
#print axioms Orbital.both_split_contacts
#print axioms Orbital.global_of_rectangle_relation

#print axioms Orbital.reflected_norms
#print axioms Orbital.reflected_circle_sum
#print axioms Orbital.zero_vertical_dominates




#print axioms Orbital.zero_arc_scale
#print axioms Orbital.zero_arc_denominator

#print axioms Orbital.zero_arc_no_small_q
#print axioms Orbital.zero_arc_rational_exists
#print axioms Orbital.global_of_small_arc
#print axioms ArcLattice.arbitrarily_large_denominator

#print axioms Orbital.bracket5_norm_residue
#print axioms Orbital.bracket13_norm_residue
#print axioms Orbital.contact5_identity
#print axioms Orbital.contact13_identity
#print axioms Orbital.exact_norm_contacts
#print axioms Orbital.exact_norm_not_next

#print axioms Orbital.negative_no_zero
#print axioms Orbital.reverse_no_common_factor
#print axioms Orbital.contact_geometry
#print axioms Orbital.reflected_exact_contacts
#print axioms Orbital.zero_reverse_readout

#print axioms Orbital.forward_phase13
#print axioms Orbital.reverse_unit_at_zero
#print axioms Orbital.inverse_reflection_unique
#print axioms Orbital.reverse_transfer_obstruction

#print axioms Orbital.zero_imaginary_large
#print axioms Orbital.reverse_far_at_zero

#print axioms Orbital.inverse_shift_operator
#print axioms Orbital.inverse_shift_zero_iff
#print axioms Orbital.A_im_mod5_positive
#print axioms Orbital.no_single_shift_transfer

#print axioms Orbital.inverse_shift_coefficients
#print axioms Orbital.no_three_shift_readout

#print axioms Orbital.affine_zero_preservation_rigidity

#print axioms Orbital.radius_product_at_zero
#print axioms Orbital.reduced_product_at_zero
#print axioms Orbital.common_norm_elimination
#print axioms Orbital.common_reduced_divisor
#print axioms Orbital.index_product_common_divisor

#print axioms Orbital.chord67_nonzero
#print axioms Orbital.chord17_nonzero

#print axioms Orbital.zero_index_coprime_constant
#print axioms Orbital.index_product_coprime

#print axioms Orbital.norm_factor_all_even
#print axioms Orbital.reduced_product_even
#print axioms Orbital.joint_poly_factor
#print axioms Orbital.branch17_excluded
#print axioms Orbital.joint_poly_iff
#print axioms Orbital.resultant_branch_separation

#print axioms Orbital.resultant_branches_coprime

#print axioms Orbital.linear_factorization
#print axioms Orbital.linear_residue
#print axioms Orbital.linear_coprime
#print axioms Orbital.bracket_factor17
#print axioms Orbital.reduced_exact17

#print axioms Orbital.linear_factors_not_norm
#print axioms Orbital.linear_pairwise_resultant

#print axioms Orbital.primitive_coord_support
#print axioms Orbital.primitive_cross_residue
#print axioms Orbital.reduced_product67_unit
#print axioms Orbital.primitive_norms67_unit

#print axioms Orbital.primitive_coords_coprime

#print axioms Orbital.primitive_product_identity
#print axioms Orbital.primitive_product_at_zero
#print axioms Orbital.primitive_product_norm
#print axioms Orbital.readout_coordinate_support
#print axioms Orbital.readout_gcd_excludes_F
#print axioms Orbital.nonnorm_divisor_counterexample
#print axioms Orbital.excluded_modulus_norm

#print axioms Orbital.primitive_norms_mod3
#print axioms Orbital.inert_three_separation

#print axioms Orbital.same_orientation_identity
#print axioms Orbital.opposite_orientation_identity
#print axioms Orbital.same_orientation_resultant
#print axioms Orbital.opposite_orientation_resultant
#print axioms Orbital.same_orientation_square
#print axioms Orbital.opposite_orientation_rational

#print axioms Orbital.opposite_readout_norm_dvd_G
#print axioms Orbital.both_orientations_unit

#print axioms Orbital.norm_readout_all
#print axioms Orbital.norm_readout_even
#print axioms Orbital.norm_contact13_iff
#print axioms Orbital.norm_contact5_iff
#print axioms Orbital.recurrence_size_even
#print axioms Orbital.contact_precision_growth
#print axioms Orbital.high_norm_contact13_iff
#print axioms Orbital.nonzero_contact_excluded

#print axioms Orbital.pairSecond_norm_bounds
#print axioms Orbital.pairSecond_factor
#print axioms Orbital.compressed_split_at_zero
#print axioms Orbital.pairSecond_real_readout
#print axioms Orbital.pairSecond_conjugate_contact

#print axioms Orbital.split_scalar_divisor
#print axioms Orbital.split_pair_det_divisor
#print axioms Orbital.pair_det_lower
#print axioms Orbital.pair_det_upper
#print axioms Orbital.split_pair_gap
#print axioms Orbital.comparator_exclusion
#print axioms Orbital.reflected_lattice_det
#print axioms Orbital.reflected_lattice_sharp

#print axioms Orbital.pair_input_growth
#print axioms Orbital.pair_relation_coefficient
#print axioms Orbital.contact_box_growth
#print axioms Orbital.contact_box_rank_one

#print axioms Orbital.split_pair_descend
#print axioms Orbital.cross_block_growth
#print axioms Orbital.cross_box_rank_one
#print axioms Orbital.zero_pair_norm_exact
#print axioms Orbital.terminal_line_lift
#print axioms Orbital.terminal_window_empty

#print axioms Orbital.cross_box_rank_one_common
#print axioms Orbital.scalar_contact_iff
#print axioms Orbital.orbit_contact_iff
#print axioms Orbital.nearby_orbit_contact_excluded

#print axioms Orbital.inverse_p_certificate
#print axioms Orbital.inverse_divisor_iff
#print axioms Orbital.inverse_y_class
#print axioms Orbital.inverse_center_unique
#print axioms Orbital.compressedU_inverse

#print axioms Orbital.inverse_orbit_center
#print axioms Orbital.inverse_reconstruction_iff
#print axioms Orbital.inverse_quotient_exact
#print axioms Orbital.inverseU_at_zero
#print axioms Orbital.inverseU_norm_necessary

#print axioms Orbital.norm5_divide_U
#print axioms Orbital.norm5_single_orientation
#print axioms Orbital.norm5_phase_selector
#print axioms Orbital.inverse_selector_iff

#print axioms Orbital.bitA_implies_bitC
#print axioms Orbital.bit_patterns_100_110_excluded
#print axioms Orbital.inverse_two_bit_iff
#print axioms Orbital.inverse_residual_relation
#print axioms Orbital.inverse_bitA_one_residue

#print axioms Orbital.inverse_correction_bounds
#print axioms Orbital.correction_readout
#print axioms Orbital.correction_re_zero
#print axioms Orbital.bitsBC_imply_A_high_gate
#print axioms Orbital.inverse_two_bit_BC_iff_high_gate

#print axioms Orbital.abc_pair_norm_factor
#print axioms Orbital.abc_index_norm_coprime
#print axioms Orbital.abc_half_im_coprime
#print axioms Orbital.abc_primitive_norm_triple
#print axioms Orbital.grouped_orbit_exact
#print axioms Orbital.grouped_known_power
#print axioms Orbital.grouped_sum_identity
#print axioms Orbital.grouped_positive_replacement
