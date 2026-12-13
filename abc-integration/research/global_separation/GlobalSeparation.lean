import Lean

namespace GlobalSeparation

structure G where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def add (a b : G) : G := ⟨a.re+b.re,a.im+b.im⟩
def mul (a b : G) : G := ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩
def conj (a : G) : G := ⟨a.re,-a.im⟩
def norm (a : G) : Int := a.re*a.re+a.im*a.im
def den (a : G) : G := add (mul ⟨34,0⟩ a) (mul ⟨4,-1⟩ (conj a))
def num (a : G) : G := add (mul ⟨4,1⟩ a) (mul ⟨34,0⟩ (conj a))
def weighted (a : G) : G := ⟨38*a.re-a.im,a.re-30*a.im⟩
def dot (a b : G) : Int := a.re*b.re+a.im*b.im

theorem geq (a b : G) (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a
  cases b
  simp_all

theorem numerator_conjugate (a : G) : num a = conj (den a) := by
  apply geq <;> simp [num,den,add,mul,conj] <;> grind

theorem denominator_norm (a : G) : norm (den a) = norm (num a) := by
  rw [numerator_conjugate]
  simp [norm,conj]
  grind

theorem projection_identity (a b : G) :
    add (mul (den a) b) (mul (num a) (conj b)) =
      ⟨2*dot (weighted a) b,0⟩ := by
  apply geq <;> simp [den,num,add,mul,conj,dot,weighted] <;> grind

theorem sq_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hh := Int.mul_nonneg hn hn
    have he : (-x)*(-x) = x*x := by grind
    rwa [he] at hh

theorem norm_den_lower (a : G) : 841*norm a ≤ norm (den a) := by
  have hx := sq_nonneg a.re
  have hy := sq_nonneg a.im
  have hxy := sq_nonneg (2*a.re-a.im)
  simp [norm,den,add,mul,conj]
  grind

-- CRT step: if the orbital corrections are congruent, two zero indices
-- must agree modulo the same modulus. This lemma is not a full chain checker.
theorem crt_zero_difference (n m s t q : Int)
    (hn : n+s = 0) (hm : m+t = 0) (h : q ∣ s-t) :
    q ∣ n-m := by
  obtain ⟨k,hk⟩ := h
  exact ⟨-k,by grind⟩

end GlobalSeparation
#print axioms GlobalSeparation.numerator_conjugate
#print axioms GlobalSeparation.denominator_norm
#print axioms GlobalSeparation.projection_identity
#print axioms GlobalSeparation.norm_den_lower
#print axioms GlobalSeparation.crt_zero_difference
