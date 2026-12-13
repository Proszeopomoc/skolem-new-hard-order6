import Lean
set_option autoImplicit false
set_option maxHeartbeats 100000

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
#print axioms ArcLattice.denominator
#print axioms ArcLattice.no_lattice_point
#print axioms ArcLattice.rational_exists
#print axioms ArcLattice.arbitrarily_large_denominator
