import GlobalSeparation
set_option autoImplicit false
set_option maxHeartbeats 10000000
namespace GlobalSeparation

def gp (a : G) : Nat → G
  | 0 => ⟨1,0⟩
  | n+1 => mul (gp a n) a

def U : G := ⟨2,-1⟩
def V : G := ⟨3,2⟩

theorem norm_mul (a b : G) : norm (mul a b) = norm a * norm b := by
  simp [norm,mul]
  grind

theorem norm_gp (a : G) (n : Nat) : norm (gp a n) = norm a ^ n := by
  induction n with
  | zero => simp [gp,norm]
  | succ n ih => simp [gp,norm_mul,ih,Int.pow_succ]

theorem norm_den_upper (a : G) : norm (den a) ≤ 1521*norm a := by
  have hx := sq_nonneg a.re
  have hy := sq_nonneg a.im
  have hxy := sq_nonneg (a.re+a.im)
  simp [norm,den,add,mul,conj]
  grind

theorem eval_step (x y w k : Int) (h : (x-5*y)*w = 1+13*k) :
    (x*3-y*2-5*(x*2+y*3))*(w*11) = 1+13*(5+66*k+11*(y-x)*w) := by
  calc
    _ = 66*((x-5*y)*w)+143*((y-x)*w) := by grind
    _ = _ := by rw [h]; grind

-- Evaluation of V at i=-5 modulo 13 is the unit 6, inverse 11.
theorem eval_inverse (n : Nat) :
    ∃ k : Int, ((gp V n).re-5*(gp V n).im)*(11:Int)^n = 1+13*k := by
  induction n with
  | zero => exact ⟨0,by decide⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨5+66*k+11*((gp V n).im-(gp V n).re)*(11:Int)^n,?_⟩
    rw [Int.pow_succ]
    exact eval_step _ _ _ _ hk

theorem bezout_step (x y s t : Int) (h : s*x+t*y=1) :
    (3*s-2*t)*(x*3-y*2)+(2*s+3*t)*(x*2+y*3)=13 := by
  calc
    _ = 13*(s*x+t*y) := by grind
    _ = 13 := by rw [h]; decide

theorem bezout_combine (x y s t w k : Int)
    (h : s*x+t*y=13) (j : (x-5*y)*w=1+13*k) :
    (w-k*s)*x+(-5*w-k*t)*y=1 := by
  calc
    _ = (x-5*y)*w-k*(s*x+t*y) := by grind
    _ = 1 := by rw [h,j]; grind

-- Explicit integer Bezout relation for the two coordinates of every V^n.
theorem V_primitive (n : Nat) :
    ∃ s t : Int, s*(gp V n).re+t*(gp V n).im=1 := by
  induction n with
  | zero => exact ⟨1,0,by decide⟩
  | succ n ih =>
    obtain ⟨s,t,ht⟩ := ih
    obtain ⟨k,hk⟩ := eval_inverse (n+1)
    have H : (3*s-2*t)*(gp V (n+1)).re+(2*s+3*t)*(gp V (n+1)).im=13 :=
      bezout_step _ _ _ _ ht
    exact ⟨(11:Int)^(n+1)-k*(3*s-2*t),-5*(11:Int)^(n+1)-k*(2*s+3*t),
      bezout_combine _ _ _ _ _ _ H hk⟩

-- A primitive Gaussian vector cannot have an orthogonal nonzero vector
-- of smaller norm. This is an exact lattice obstruction.
theorem primitive_orthogonal (a b : G)
    (h : ∃ s t : Int, s*b.re+t*b.im=1)
    (hz : (mul a b).re=0) (hn : 0 < norm a) :
    norm b ≤ norm a := by
  obtain ⟨s,t,ht⟩ := h
  let k := s*a.im+t*a.re
  have hx : a.re = b.im*k := by dsimp [k]; simp [mul] at hz; grind
  have hy : a.im = b.re*k := by dsimp [k]; simp [mul] at hz; grind
  have hk : k ≠ 0 := by
    intro he
    rw [he,Int.mul_zero] at hx hy
    simp [norm,hx,hy] at hn
  have hkk : 1 ≤ k*k := by
    by_cases hpos : 0 < k
    · have h1 : 0 ≤ (k-1)*(k-1) := sq_nonneg _
      have h2 : 1 ≤ k := by omega
      grind
    · have h1 : 0 ≤ (k+1)*(k+1) := sq_nonneg _
      have h2 : k ≤ -1 := by omega
      grind
  have hb : 0 ≤ norm b := by
    have H := sq_nonneg b.re
    have J := sq_nonneg b.im
    simp [norm]
    omega
  have he : norm a = norm b*(k*k) := by simp [norm,hx,hy]; grind
  have H := Int.mul_nonneg hb (show 0 ≤ k*k-1 by omega)
  grind

theorem power_gap (n : Nat) (hn : 8 ≤ n) :
    1521*(5:Int)^n < (13:Int)^n := by
  obtain ⟨k,hk⟩ : ∃ k : Nat, n=8+k := ⟨n-8,by omega⟩
  subst n
  induction k with
  | zero => decide
  | succ k ih =>
    have H : 0 ≤ (5:Int)^(8+k) := Int.pow_nonneg (show 0 ≤ (5:Int) by decide)
    rw [Nat.add_succ,Int.pow_succ,Int.pow_succ]
    grind

theorem dominant_no_cancel (n : Nat) (hn : 8 ≤ n) :
    (mul (den (gp U n)) (gp V n)).re ≠ 0 := by
  intro hz
  have h5 : norm (gp U n)=(5:Int)^n := by rw [norm_gp]; rfl
  have h13 : norm (gp V n)=(13:Int)^n := by rw [norm_gp]; rfl
  have hlow := norm_den_lower (gp U n)
  have hupp := norm_den_upper (gp U n)
  rw [h5] at hlow hupp
  have hp : 0 < (5:Int)^n := Int.pow_pos (show 0 < (5:Int) by decide)
  have hn' : 0 < norm (den (gp U n)) := by omega
  have H := primitive_orthogonal (den (gp U n)) (gp V n) (V_primitive n) hz hn'
  rw [h13] at H
  have hg := power_gap n hn
  omega

end GlobalSeparation
#print axioms GlobalSeparation.eval_inverse
#print axioms GlobalSeparation.V_primitive
#print axioms GlobalSeparation.primitive_orthogonal
#print axioms GlobalSeparation.power_gap
#print axioms GlobalSeparation.dominant_no_cancel

namespace GlobalSeparation

-- A squared form of the Legendre-convergent threshold. This does not
-- formalize the continued-fraction theorem itself.
theorem slope_threshold (a b : G) (n : Int)
    (h : 2*(n*n)*norm a < norm b)
    (hb : b.im*b.im ≤ b.re*b.re) :
    (n*n)*(a.im*a.im) < b.re*b.re := by
  have H := Int.mul_nonneg (sq_nonneg n) (sq_nonneg a.re)
  simp only [norm] at h
  grind

theorem slope_threshold_swap (a b : G) (n : Int)
    (h : 2*(n*n)*norm a < norm b)
    (hb : b.re*b.re ≤ b.im*b.im) :
    (n*n)*(a.re*a.re) < b.im*b.im := by
  have H := Int.mul_nonneg (sq_nonneg n) (sq_nonneg a.im)
  simp only [norm] at h
  grind

theorem determinant_at_zero (a b : G) (n : Int)
    (h : 2*(mul a b).re+n=0) :
    2*(a.re*b.re-a.im*b.im) = -n := by
  simp [mul] at h
  omega

end GlobalSeparation
#print axioms GlobalSeparation.slope_threshold
#print axioms GlobalSeparation.slope_threshold_swap
#print axioms GlobalSeparation.determinant_at_zero

namespace GlobalSeparation

theorem pow487_even (k : Nat) : 487^(2*k)%48=1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega,Nat.pow_add,Nat.mul_mod,ih] <;> decide

theorem odd487_gate (k : Nat) : (4*487^(2*k+1))%48=28 := by
  have H : 487^(2*k+1)%48=7 := by
    rw [Nat.pow_succ,Nat.mul_mod,pow487_even k] <;> decide
  rw [Nat.mul_mod,H] <;> decide

theorem pow57179_even (k : Nat) :
    57179^(2*k)%17=1 ∨ 57179^(2*k)%17=13 ∨
    57179^(2*k)%17=16 ∨ 57179^(2*k)%17=4 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega,Nat.pow_add,Nat.mul_mod]
    rcases ih with h|h|h|h <;> rw [h] <;> decide

theorem even57179_gate (k : Nat) : (4*57179^(2*k))%17 ≠ 2 := by
  rw [Nat.mul_mod]
  rcases pow57179_even k with h|h|h|h <;> rw [h] <;> decide

-- The preceding Frobenius and prime-factor argument supplies the
-- disjunction; this lemma proves both surviving cases impossible.
theorem primepower_last_cases (n : Nat) (h48 : n%48=4) (h17 : n%17=2)
    (hcase : (∃ k : Nat, n=4*57179^(2*k)) ∨
             (∃ k : Nat, n=4*487^(2*k+1))) : False := by
  rcases hcase with ⟨k,hk⟩|⟨k,hk⟩
  · rw [hk] at h17
    exact even57179_gate k h17
  · rw [hk,odd487_gate] at h48
    omega

end GlobalSeparation
#print axioms GlobalSeparation.odd487_gate
#print axioms GlobalSeparation.even57179_gate
#print axioms GlobalSeparation.primepower_last_cases
