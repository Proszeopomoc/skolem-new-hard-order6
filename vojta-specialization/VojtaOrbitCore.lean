import NormClosingCore
set_option maxHeartbeats 10000000
namespace DOAMVojtaOrbit
open GlobalSeparation DOAMGaussianUpper DOAMExceptional DOAMNormClosing

def scalar (a : Int) : G := ⟨a,0⟩
def neg (a : G) : G := ⟨-a.re,-a.im⟩

theorem scalar_norm (a : G) : mul a (conj a)=scalar (N a:Int) := by
  have H := sq_nonneg a.re
  have J := sq_nonneg a.im
  have h : 0≤norm a := by unfold norm; omega
  have e : (N a:Int)=norm a := Int.natAbs_of_nonneg h
  apply geq <;> simp [mul,conj,scalar,e,norm] <;> grind

theorem trace_at_zero (k : Nat) (hz : hard (2*k)=0) :
    (W k).re=-(k:Int) := by
  have h := hard_even k
  rw [hz] at h
  change 0=2*(k:Int)+2*(W k).re at h
  omega

theorem sum_at_zero (k : Nat) (hz : hard (2*k)=0) :
    add (W k) (Z k)=neg (conj (W k)) := by
  have h := trace_at_zero k hz
  apply geq <;> simp [add,Z,neg,conj] <;> omega

theorem gaussian_product (k : Nat) :
    mul (mul (W k) (conj (W k))) (Z k)=scalar (q k:Int) := by
  rw [scalar_norm]
  apply geq <;> simp [scalar,mul,Z,q] <;> grind

-- The homogeneous contact equation XY(X+Y), exactly at (W,Z).
theorem contact_product (k : Nat) (hz : hard (2*k)=0) :
    mul (mul (W k) (Z k)) (add (W k) (Z k))=scalar (-(q k:Int)) := by
  rw [sum_at_zero k hz]
  have h := gaussian_product k
  have h1 := congrArg G.re h
  have h2 := congrArg G.im h
  apply geq <;> simp [mul,Z,neg,conj,scalar] at * <;> grind

theorem quadratic_at_zero (k : Nat) (hz : hard (2*k)=0) :
    add (add (mul (W k) (W k)) (mul (W k) (Z k))) (scalar (N (W k):Int))
      =⟨0,0⟩ := by
  have h := trace_at_zero k hz
  have H := sq_nonneg (W k).re
  have J := sq_nonneg (W k).im
  have hn : 0≤norm (W k) := by unfold norm; omega
  have e : (N (W k):Int)=norm (W k) := Int.natAbs_of_nonneg hn
  apply geq <;> simp [add,mul,Z,scalar,e,norm] <;> grind

theorem norm_gt_denominator (k : Nat) (hk : 0<k) :
    N (Z k)<N (W k) := by
  have H := ratio_escape k hk
  have J := Nat.mul_le_mul_right (N (Z k)) (Nat.one_le_pow (2*k) 2 (by decide))
  simpa only [Nat.one_mul] using Nat.lt_of_le_of_lt J H

theorem nonreal_at_zero (k : Nat) (hk : 0<k) (hz : hard (2*k)=0) :
    (W k).im≠0 := by
  intro hi
  have hr := trace_at_zero k hz
  have h : N (W k)=k*k := by
    unfold N norm
    rw [hr,hi]
    simp [Int.natAbs_mul]
  have H := norm_gt_denominator k hk
  rw [h,N_Z] at H
  have E : (2*k)^2=4*(k*k) := by rw [Nat.mul_pow,show (2:Nat)^2=4 by decide,Nat.pow_two]
  omega

-- For t=W/Z, the polynomial is G*t^2+G*t+A, where
-- G=N(Z)>0 and A=N(W)>G. Its discriminant is negative.
theorem discriminant_negative (k : Nat) (hk : 0<k) :
    ((N (Z k):Int))^2-4*(N (Z k):Int)*(N (W k):Int)<0 := by
  have hn := norm_gt_denominator k hk
  have hp : 0<N (Z k) := by rw [N_Z]; exact Nat.pow_pos (by omega)
  have hg : (0:Int)<N (Z k) := by omega
  have hgt : (N (Z k):Int)<N (W k) := by omega
  have H := Int.mul_pos hg (show 0<4*(N (W k):Int)-(N (Z k):Int) by omega)
  grind

end DOAMVojtaOrbit
#print axioms DOAMVojtaOrbit.gaussian_product
#print axioms DOAMVojtaOrbit.contact_product
#print axioms DOAMVojtaOrbit.quadratic_at_zero
#print axioms DOAMVojtaOrbit.nonreal_at_zero
#print axioms DOAMVojtaOrbit.discriminant_negative
