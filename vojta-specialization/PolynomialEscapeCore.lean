import ExceptionalCore
set_option maxHeartbeats 10000000
namespace DOAMPolynomialEscape
open GlobalSeparation DOAMGaussianUpper DOAMExceptional

theorem norm_nonnegative (a : G) : 0≤norm a := by
  have H := sq_nonneg a.re
  have J := sq_nonneg a.im
  unfold norm
  omega

theorem norm_cast (a : G) : (N a:Int)=norm a :=
  Int.natAbs_of_nonneg (norm_nonnegative a)

theorem N_add_bound (a b : G) : N (add a b)≤2*(N a+N b) := by
  have H := sq_nonneg (a.re-b.re)
  have J := sq_nonneg (a.im-b.im)
  have L : norm (add a b)≤2*(norm a+norm b) := by
    simp [norm,add]
    grind
  have T : (N (add a b):Int)≤(2*(N a+N b):Nat) := by
    push_cast
    rw [norm_cast,norm_cast,norm_cast]
    exact L
  omega

-- Descending coefficient order.  Homogeneous evaluation of
-- c_0 X^(l-1)+c_1 X^(l-2)Y+...+c_(l-1)Y^(l-1).
def low (x y : G) : List G → G
  | [] => ⟨0,0⟩
  | c::cs => add (mul c (gp x cs.length)) (mul y (low x y cs))

theorem low_bound (x y : G) (cs : List G) (B : Nat)
    (hy : N y≤N x) (hcoeff : ∀ c ∈ cs, N c≤B) :
    N (low x y cs)*N x ≤4^cs.length*B*(N x)^cs.length := by
  induction cs with
  | nil => simp [low,N,norm]
  | cons c cs ih =>
    have hc := hcoeff c (by simp)
    have ht : ∀ a ∈ cs, N a≤B := by
      intro a ha
      exact hcoeff a (by simp [ha])
    have H := ih ht
    let A := N x
    let l := cs.length
    have H1 : N (mul c (gp x l))*A≤B*A^(l+1) := by
      rw [N_mul,N_gp,Nat.pow_succ]
      change N c*A^l*A≤B*(A^l*A)
      exact Nat.le_trans (Nat.mul_le_mul_right A (Nat.mul_le_mul_right (A^l) hc)) (by ac_nf; exact Nat.le_refl _)
    have H2 : N (mul y (low x y cs))*A≤4^l*B*A^(l+1) := by
      rw [N_mul,Nat.mul_assoc,Nat.pow_succ]
      have T := Nat.mul_le_mul hy H
      change N y*(N (low x y cs)*A)≤_
      exact Nat.le_trans T (by dsimp [A,l]; ac_nf; exact Nat.le_refl _)
    have T := Nat.mul_le_mul_right A (N_add_bound (mul c (gp x l)) (mul y (low x y cs)))
    have T' : 2*(N (mul c (gp x l))+N (mul y (low x y cs)))*A =
        2*(N (mul c (gp x l))*A+N (mul y (low x y cs))*A) := by grind
    rw [T'] at T
    have S := Nat.mul_le_mul_left 2 (Nat.add_le_add H1 H2)
    have F : 1≤(4:Nat)^l := Nat.one_le_pow _ _ (by decide)
    have D : 2*(1+4^l)≤4^(l+1) := by rw [Nat.pow_succ]; omega
    have E := Nat.mul_le_mul_right (B*A^(l+1)) D
    change N (add (mul c (gp x l)) (mul y (low x y cs)))*A≤4^(l+1)*B*A^(l+1)
    exact Nat.le_trans T (Nat.le_trans S (by
      calc
        _ = (2*(1+4^l))*(B*A^(l+1)) := by grind
        _ ≤ 4^(l+1)*(B*A^(l+1)) := E
        _ = _ := by ac_rfl))

theorem N_neg_eq (a b : G) (h : add a b=⟨0,0⟩) : N a=N b := by
  have h1 := congrArg G.re h
  have h2 := congrArg G.im h
  change a.re+b.re=0 at h1
  change a.im+b.im=0 at h2
  unfold N
  congr 1
  unfold norm
  grind

-- A coarse exact Cauchy-type bound, sufficient for the orbit:
-- for a polynomial with d lower coefficients of norm <= B,
-- any root of modulus >=1 has squared modulus <=4^d B.
theorem homogeneous_root_bound (x y lead : G) (cs : List G) (B : Nat)
    (hx : 0<N x) (hy : N y≤N x) (ha : 0<N lead)
    (hcoeff : ∀ c ∈ cs, N c≤B)
    (hroot : add (mul lead (gp x cs.length)) (mul y (low x y cs))=⟨0,0⟩) :
    N x≤4^cs.length*B*N y := by
  have H := N_neg_eq _ _ hroot
  rw [N_mul,N_gp,N_mul] at H
  have T := low_bound x y cs B hy hcoeff
  have U := Nat.mul_le_mul_left (N y) T
  have E : (N lead*N x^cs.length)*N x≤N y*(4^cs.length*B*N x^cs.length) := by
    rw [H,Nat.mul_assoc]
    exact U
  have V := Nat.mul_le_mul_right (N x^cs.length*N x) (show 1≤N lead by omega)
  rw [Nat.one_mul] at V
  have F : N x*(N x^cs.length)≤(4^cs.length*B*N y)*(N x^cs.length) := by
    calc
      _ = 1*(N x^cs.length*N x) := by ac_rfl
      _ ≤ N lead*(N x^cs.length*N x) := by simpa using V
      _ = (N lead*N x^cs.length)*N x := by ac_rfl
      _ ≤ _ := E
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right F (Nat.pow_pos hx)

theorem orbit_polynomial_bound (k E B : Nat) (hk : 0<k)
    (lead : G) (cs : List G) (ha : 0<N lead)
    (hc : ∀ c ∈ cs, N c≤B) (hB : 4^cs.length*B≤2^E)
    (hroot : add (mul lead (gp (W k) cs.length)) (mul (Z k) (low (W k) (Z k) cs))=⟨0,0⟩) :
    2*k<E := by
  have H := ratio_escape k hk
  have hY : N (Z k)≤N (W k) := by
    have P := Nat.mul_le_mul_right (N (Z k)) (Nat.one_le_pow (2*k) 2 (by decide))
    omega
  have hx : 0<N (W k) := by omega
  have R := homogeneous_root_bound (W k) (Z k) lead cs B hx hY ha hc hroot
  exact exception_radius k E hk (Nat.le_trans R (Nat.mul_le_mul_right _ hB))

end DOAMPolynomialEscape
#print axioms DOAMPolynomialEscape.low_bound
#print axioms DOAMPolynomialEscape.homogeneous_root_bound
#print axioms DOAMPolynomialEscape.orbit_polynomial_bound

namespace DOAMPolynomialEscape
open GlobalSeparation DOAMGaussianUpper DOAMExceptional

theorem degree_coefficient_bound (d B e : Nat) (h : B≤2^e) :
    4^d*B≤2^(2*d+e) := by
  have E : (4:Nat)^d=2^(2*d) := by rw [Nat.pow_mul]
  rw [E,Nat.pow_add]
  exact Nat.mul_le_mul_left _ h

theorem close_with_polynomial (radN : G → Nat) (laws : GaussRadicalLaws radN)
    (K B C e : Nat) (hK : K≤2^(3*B))
    (lead : G) (cs : List G) (ha : 0<N lead)
    (hc : ∀ c ∈ cs, N c≤C) (hC : C≤2^e)
    (abc_or_exception : ∀ k : Nat, hard (2*k)=0 →
      (N (W k))^5≤K*(N (Z k))^5*(radN (mul (mul (W k) (conj (W k))) (Z k)))^6 ∨
      add (mul lead (gp (W k) cs.length)) (mul (Z k) (low (W k) (Z k) cs))=⟨0,0⟩)
    (n : Nat) (hn : max 2048 (max (2*B) (2*cs.length+e))≤n) : hard n≠0 := by
  intro hz
  have he := zero_even n hz
  let k := n/2
  have hn2 : n=2*k := by dsimp [k]; omega
  have hk : 1024≤k := by omega
  have hz2 : hard (2*k)=0 := by rw [← hn2]; exact hz
  rcases abc_or_exception k hz2 with h|h
  · have H := index_bound k (N (W k)) (N (Z k))
      (radN (mul (mul (W k) (conj (W k))) (Z k))) K B hk
      (N_W_lower k) (by rw [N_Z]; exact Nat.le_refl _)
      (radical_at_zero_bound radN laws k (by omega)) h hK
    omega
  · have H := orbit_polynomial_bound k (2*cs.length+e) C (by omega)
      lead cs ha hc (degree_coefficient_bound cs.length C e hC) h
    omega

end DOAMPolynomialEscape
#print axioms DOAMPolynomialEscape.close_with_polynomial
