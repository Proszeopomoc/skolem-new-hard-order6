import Lean

set_option autoImplicit false
set_option maxHeartbeats 10000000

namespace DOAMLift

structure G where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def mul (a b : G) : G := ⟨a.re*b.re-a.im*b.im, a.re*b.im+a.im*b.re⟩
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
  apply geq <;> simp [mul,one]

theorem mul_assoc (a b c : G) : mul (mul a b) c = mul a (mul b c) := by
  apply geq <;> simp [mul] <;> grind

theorem gp_add (a : G) (n m : Nat) : gp a (n+m) = mul (gp a n) (gp a m) := by
  induction m with
  | zero => simp [mul_one]
  | succ m ih => simp only [Nat.add_succ, gp_succ, ih, mul_assoc]

theorem gp_multiple (a : G) (n m : Nat) : gp a (n*m) = gp (gp a n) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, gp_add, ih, gp_succ]

def Cong (m : Int) (a b : G) : Prop :=
  ∃ x y : Int, a.re = b.re + m*x ∧ a.im = b.im + m*y

-- Exact first-order expansion around any Gaussian integer, not just 1.
theorem pow_linear_delta (b d : G) (m : Int) (n : Nat) :
    ∃ r s : Int,
      (gp ⟨b.re+m*d.re,b.im+m*d.im⟩ (n+1)).re =
        (gp b (n+1)).re + ((n+1:Nat):Int)*m*(mul (gp b n) d).re + m*m*r ∧
      (gp ⟨b.re+m*d.re,b.im+m*d.im⟩ (n+1)).im =
        (gp b (n+1)).im + ((n+1:Nat):Int)*m*(mul (gp b n) d).im + m*m*s := by
  induction n with
  | zero =>
    exact ⟨0,0,by simp [mul,one],by simp [mul,one]⟩
  | succ n ih =>
    obtain ⟨r,s,hr,hs⟩ := ih
    refine ⟨r*b.re-s*b.im + ((n+1:Nat):Int)*(mul (mul (gp b n) d) d).re + m*(r*d.re-s*d.im),
      r*b.im+s*b.re + ((n+1:Nat):Int)*(mul (mul (gp b n) d) d).im + m*(r*d.im+s*d.re),?_,?_⟩
    all_goals
      rw [gp_succ ⟨b.re+m*d.re,b.im+m*d.im⟩ (n+1)]
      simp only [mul,hr,hs]
      simp only [gp_succ, mul] at *
      push_cast
      grind

-- One lifting step for every positive exponent p (primality is not needed).
theorem raise_cong (p : Nat) (hp : 0 < p) (m t : Int) (hm : m = (p:Int)*t)
    (a b : G) (h : Cong m a b) : Cong ((p:Int)*m) (gp a p) (gp b p) := by
  obtain ⟨x,y,hx,hy⟩ := h
  have he : a = ⟨b.re+m*x,b.im+m*y⟩ := geq _ _ hx hy
  obtain ⟨n,hn⟩ : ∃ n : Nat, p = n+1 := ⟨p-1,by omega⟩
  rw [he,hn]
  obtain ⟨r,s,hr,hs⟩ := pow_linear_delta b ⟨x,y⟩ m n
  refine ⟨(mul (gp b n) ⟨x,y⟩).re+t*r,(mul (gp b n) ⟨x,y⟩).im+t*s,?_,?_⟩
  · rw [hr]
    have hmt : m = ((n+1:Nat):Int)*t := by rw [← hn]; exact hm
    grind
  · rw [hs]
    have hmt : m = ((n+1:Nat):Int)*t := by rw [← hn]; exact hm
    grind

theorem lift_powers (p : Nat) (hp : 0 < p) (a b : G)
    (h : Cong (p:Int) a b) (k : Nat) :
    Cong ((p:Int)^(k+1)) (gp a (p^k)) (gp b (p^k)) := by
  induction k with
  | zero => simpa [gp,mul,one,Cong,Int.pow_succ] using h
  | succ k ih =>
    have hm : (p:Int)^(k+1) = (p:Int)*((p:Int)^k) := by rw [Int.pow_succ]; grind
    have H := raise_cong p hp _ _ hm _ _ ih
    rw [Nat.pow_succ, gp_multiple, gp_multiple]
    have he : (p:Int)^(k+1+1) = (p:Int)*(p:Int)^(k+1) := by rw [Int.pow_succ]; grind
    simpa only [he] using H

end DOAMLift
#print axioms DOAMLift.pow_linear_delta
#print axioms DOAMLift.raise_cong
#print axioms DOAMLift.lift_powers

namespace DOAMLift

def zero : G := ⟨0,0⟩
def add (a b : G) : G := ⟨a.re+b.re,a.im+b.im⟩

theorem cong_refl (m : Int) (a : G) : Cong m a a :=
  ⟨0,0,by simp,by simp⟩

theorem cong_trans (m : Int) (a b c : G) (h : Cong m a b) (j : Cong m b c) :
    Cong m a c := by
  obtain ⟨x,y,hx,hy⟩ := h
  obtain ⟨u,v,ju,jv⟩ := j
  refine ⟨x+u,y+v,?_,?_⟩
  · rw [hx,ju]; grind
  · rw [hy,jv]; grind

theorem cong_add (m : Int) (a b c d : G) (h : Cong m a b) (j : Cong m c d) :
    Cong m (add a c) (add b d) := by
  obtain ⟨x,y,hx,hy⟩ := h
  obtain ⟨u,v,ju,jv⟩ := j
  refine ⟨x+u,y+v,?_,?_⟩ <;> simp only [add,hx,hy,ju,jv] <;> grind

theorem cong_mul (m : Int) (a b c d : G) (h : Cong m a b) (j : Cong m c d) :
    Cong m (mul a c) (mul b d) := by
  obtain ⟨x,y,hx,hy⟩ := h
  obtain ⟨u,v,ju,jv⟩ := j
  refine ⟨x*d.re-y*d.im+b.re*u-b.im*v+m*(x*u-y*v),
    x*d.im+y*d.re+b.re*v+b.im*u+m*(x*v+y*u),?_,?_⟩
  all_goals simp only [mul,hx,hy,ju,jv] <;> grind

theorem cong_pow (m : Int) (a b : G) (h : Cong m a b) (n : Nat) :
    Cong m (gp a n) (gp b n) := by
  induction n with
  | zero => exact cong_refl _ _
  | succ n ih => exact cong_mul _ _ _ _ _ ih h

theorem mul_shuffle (a b c d : G) : mul (mul a b) (mul c d) = mul (mul a c) (mul b d) := by
  apply geq <;> simp [mul] <;> grind

theorem gp_product (a b : G) (n : Nat) : gp (mul a b) n = mul (gp a n) (gp b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gp_succ, ih]
    exact mul_shuffle _ _ _ _

-- The residue-field step has to supply the initial aligned phase.
-- This theorem then lifts that alignment at every p-adic precision.
theorem phase_lift (p : Nat) (hp : 0 < p) (a b e f : G) (m k : Nat)
    (h : Cong (p:Int) (gp a m) (mul e (gp b m)))
    (hf : gp e (p^k) = f) :
    Cong ((p:Int)^(k+1)) (gp a (m*p^k)) (mul f (gp b (m*p^k))) := by
  have H := lift_powers p hp _ _ h k
  rw [gp_product,hf,← gp_multiple,← gp_multiple] at H
  exact H

theorem mul_add (a b c : G) : mul a (add b c) = add (mul a b) (mul a c) := by
  apply geq <;> simp [mul,add] <;> grind

theorem add_zero (a : G) : add a zero = a := by
  apply geq <;> simp [add,zero]

theorem mul_zero (a : G) : mul a zero = zero := by
  apply geq <;> simp [mul,zero]

theorem mul_comm (a b : G) : mul a b = mul b a := by
  apply geq <;> simp [mul] <;> grind

-- Triples: coefficient, actual phase, exact Gaussian unit.
def weighted (terms : List (G × G × G)) : G :=
  match terms with
  | [] => zero
  | (c,v,_)::ts => add (mul c v) (weighted ts)

def unitSum (terms : List (G × G × G)) : G :=
  match terms with
  | [] => zero
  | (c,_,e)::ts => add (mul c e) (unitSum ts)

theorem group_cong (d : Int) (rep : G) (terms : List (G × G × G))
    (h : ∀ t ∈ terms, Cong d t.2.1 (mul t.2.2 rep)) :
    Cong d (weighted terms) (mul (unitSum terms) rep) := by
  induction terms with
  | nil =>
    rw [weighted,unitSum,mul_comm zero rep,mul_zero]
    exact cong_refl _ _
  | cons t ts ih =>
    obtain ⟨c,v,e⟩ := t
    have H := h (c,v,e) (by simp)
    have T := ih (fun q hq => h q (by simp [hq]))
    have C := cong_mul d c c v (mul e rep) (cong_refl _ _) H
    have R := cong_add d _ _ _ _ C T
    simp only [weighted,unitSum]
    rw [mul_comm (add (mul c e) (unitSum ts)) rep, mul_add,
      mul_comm rep (mul c e), mul_comm rep (unitSum ts), mul_assoc]
    exact R

theorem group_cancels (d : Int) (rep : G) (terms : List (G × G × G))
    (h : ∀ t ∈ terms, Cong d t.2.1 (mul t.2.2 rep))
    (hz : unitSum terms = zero) : Cong d (weighted terms) zero := by
  have H := group_cong d rep terms h
  rw [hz,mul_comm zero rep,mul_zero] at H
  exact H

end DOAMLift
#print axioms DOAMLift.phase_lift
#print axioms DOAMLift.group_cong
#print axioms DOAMLift.group_cancels

namespace DOAMLift

theorem cong_symm (d : Int) (a b : G) (h : Cong d a b) : Cong d b a := by
  obtain ⟨x,y,hx,hy⟩ := h
  exact ⟨-x,-y,by grind,by grind⟩

theorem gp_one (n : Nat) : gp one n = one := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gp_succ,ih,mul_one]

theorem period_reduce (d : Int) (a : G) (D n t : Nat)
    (h : Cong d (gp a D) one) :
    Cong d (gp a (n+D*t)) (gp a n) := by
  have H := cong_pow d _ _ h t
  rw [← gp_multiple,gp_one] at H
  have R := cong_mul d _ _ _ _ (cong_refl d (gp a n)) H
  rw [mul_one,← gp_add] at R
  exact R

theorem phase_from_inverse (p : Nat) (hp : 0 < p) (a b e : G)
    (D m k s t : Nat)
    (hinv : p^k*s = 1+D*t)
    (ha : Cong (p:Int) (gp a D) one)
    (hb : Cong (p:Int) (gp b D) one)
    (he : gp e D = one)
    (hphase : Cong (p:Int) (gp a (m*p^k)) (mul e (gp b (m*p^k)))) :
    Cong ((p:Int)^(k+1)) (gp a (m*p^k)) (mul e (gp b (m*p^k))) := by
  have hn : m*p^k*s = m+D*(m*t) := by
    rw [Nat.mul_assoc,hinv,Nat.mul_add,Nat.mul_one]
    grind
  have H := cong_pow (p:Int) _ _ hphase s
  rw [gp_product,← gp_multiple,← gp_multiple,hn] at H
  have A := period_reduce (p:Int) a D m (m*t) ha
  have B := period_reduce (p:Int) b D m (m*t) hb
  have B' := cong_mul (p:Int) _ _ _ _ (cong_refl (p:Int) (gp e s)) B
  have C := cong_trans (p:Int) _ _ _ (cong_symm _ _ _ A) H
  have E := cong_trans (p:Int) _ _ _ C B'
  have hu : gp (gp e s) (p^k) = e := by
    rw [← gp_multiple,Nat.mul_comm s (p^k),hinv,gp_add,gp_multiple,he,gp_one,mul_one]
    apply geq <;> simp [gp,mul,one]
  exact phase_lift p hp a b (gp e s) e m k E hu

theorem square_inverse (p D k : Nat) (h : p*p = 1+D) :
    ∃ t : Nat, p^k*p^k = 1+D*t := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+1+D*t,?_⟩
    rw [Nat.pow_succ]
    calc
      p^k*p*(p^k*p) = (p^k*p^k)*(p*p) := by grind
      _ = 1+D*(t+1+D*t) := by rw [ht,h]; grind

-- Specialization to periods D with p^2 = 1 modulo D.
-- For inert primes the actual phase periods p^2-1 have this form.
theorem phase_lift_square_period (p : Nat) (hp : 0 < p) (a b e : G)
    (D m k : Nat) (hD : p*p = 1+D)
    (ha : Cong (p:Int) (gp a D) one)
    (hb : Cong (p:Int) (gp b D) one)
    (he : gp e D = one)
    (hphase : Cong (p:Int) (gp a (m*p^k)) (mul e (gp b (m*p^k)))) :
    Cong ((p:Int)^(k+1)) (gp a (m*p^k)) (mul e (gp b (m*p^k))) := by
  obtain ⟨t,ht⟩ := square_inverse p D k hD
  exact phase_from_inverse p hp a b e D m k (p^k) t ht ha hb he hphase

end DOAMLift
#print axioms DOAMLift.phase_from_inverse
#print axioms DOAMLift.phase_lift_square_period

namespace DOAMLift

theorem residue_phase_lift (p : Nat) (hp : 0 < p) (a b e : G)
    (D m k r t : Nat) (hD : p*p = 1+D)
    (hindex : m*p^k = r+D*t)
    (ha : Cong (p:Int) (gp a D) one)
    (hb : Cong (p:Int) (gp b D) one)
    (he : gp e D = one)
    (hphase : Cong (p:Int) (gp a r) (mul e (gp b r))) :
    Cong ((p:Int)^(k+1)) (gp a (m*p^k)) (mul e (gp b (m*p^k))) := by
  have A := period_reduce (p:Int) a D r t ha
  have B := period_reduce (p:Int) b D r t hb
  have C := cong_trans (p:Int) _ _ _ A hphase
  have R := cong_mul (p:Int) _ _ _ _ (cong_refl (p:Int) e) (cong_symm _ _ _ B)
  have E := cong_trans (p:Int) _ _ _ C R
  rw [← hindex] at E
  exact phase_lift_square_period p hp a b e D m k hD ha hb he E

end DOAMLift
#print axioms DOAMLift.residue_phase_lift
