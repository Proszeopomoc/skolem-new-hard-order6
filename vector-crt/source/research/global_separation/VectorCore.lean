import HardABCBridge
set_option maxHeartbeats 10000000
namespace DOAMVector
open GlobalSeparation

-- The two vectors can be rotated without changing their squared lengths.
def dotG (a b : G) : Int := a.re*b.re+a.im*b.im
def crossG (a b : G) : Int := a.re*b.im-a.im*b.re
def addG (a b : G) : G := ⟨a.re+b.re,a.im+b.im⟩
def delta (a b : G) : G := ⟨a.re-b.re,a.im-b.im⟩
def scale (s : Int) (a : G) : G := ⟨s*a.re,s*a.im⟩

theorem vector_lagrange (a b : G) :
    dotG a b * dotG a b + crossG a b * crossG a b = norm a * norm b := by
  simp [dotG,crossG,norm]
  grind

-- Given one vector, the real coordinate of its partner is prescribed
-- by the zero condition. Its other coordinate must solve a square equation.
theorem partner_square (k : Int) (p q : G)
    (hz : k+p.re+q.re=0) :
    norm q-(k+p.re)^2=q.im^2 ∧ norm p-(k+q.re)^2=p.im^2 := by
  simp [norm,Int.pow_succ]
  grind

theorem vector_obstruction (k : Int) (p q : G)
    (h : (∀ y : Int, norm q-(k+p.re)^2≠y^2) ∨
         (∀ y : Int, norm p-(k+q.re)^2≠y^2)) :
    k+p.re+q.re≠0 := by
  intro hz
  obtain ⟨a,b⟩ := partner_square k p q hz
  rcases h with h|h
  · exact h q.im a
  · exact h p.im b

-- Geometric projection with the relative phase numerator v and
-- denominator R. If Q=(4-i) A v/R, then the moving line is exact.
theorem moving_line (a v : G) (R k : Int)
    (hz : R*(k+34*a.re)+(mul (mul ⟨4,-1⟩ a) v).re=0) :
    dotG ⟨4*a.re+a.im,a.re-4*a.im⟩ v = -R*(k+34*a.re) := by
  simp [dotG,mul] at *
  grind

theorem moving_normal_norm (a : G) :
    norm ⟨4*a.re+a.im,a.re-4*a.im⟩=17*norm a := by
  simp [norm]
  grind

theorem moving_line_discriminant (a v : G) (R k : Int)
    (hv : norm v=R*R)
    (hz : R*(k+34*a.re)+(mul (mul ⟨4,-1⟩ a) v).re=0) :
    crossG ⟨4*a.re+a.im,a.re-4*a.im⟩ v *
    crossG ⟨4*a.re+a.im,a.re-4*a.im⟩ v =
      R*R*(17*norm a-(k+34*a.re)^2) := by
  have H := vector_lagrange (⟨4*a.re+a.im,a.re-4*a.im⟩:G) v
  rw [moving_line a v R k hz,moving_normal_norm,hv] at H
  rw [Int.pow_succ,Int.pow_one]
  grind

def P (n : Nat) : G := mul ⟨34,0⟩ (gp ⟨8,1⟩ n)
def Q (n : Nat) : G := mul ⟨4,1⟩ (gp ⟨-4,7⟩ n)

theorem hard_vector (k : Nat) :
    hard (2*k)=2*((k:Int)+(P (2*k)).re+(Q (2*k)).re) := by
  unfold hard P Q
  simp [mul]
  grind

theorem P_norm (n : Nat) : norm (P n)=1156*65^n := by
  unfold P
  rw [norm_mul,norm_gp]
  rfl
theorem Q_norm (n : Nat) : norm (Q n)=17*65^n := by
  unfold Q
  rw [norm_mul,norm_gp]
  rfl

theorem hard_vector_necessary (k : Nat) (hz : hard (2*k)=0) :
    ∃ x y : Int,
      17*65^(2*k)-((k:Int)+(P (2*k)).re)^2=x^2 ∧
      1156*65^(2*k)-((k:Int)+(Q (2*k)).re)^2=y^2 := by
  have H := hard_vector k
  rw [hz] at H
  have h : (k:Int)+(P (2*k)).re+(Q (2*k)).re=0 := by omega
  obtain ⟨a,b⟩ := partner_square (k:Int) (P (2*k)) (Q (2*k)) h
  rw [Q_norm] at a
  rw [P_norm] at b
  exact ⟨(Q (2*k)).im,(P (2*k)).im,a,b⟩

end DOAMVector
#print axioms DOAMVector.vector_lagrange
#print axioms DOAMVector.partner_square
#print axioms DOAMVector.vector_obstruction
#print axioms DOAMVector.moving_line_discriminant
#print axioms DOAMVector.hard_vector_necessary

namespace DOAMVector
open GlobalSeparation

-- A single state in Z^6. Divide each coordinate by 65^k to obtain
-- the bounded normalized orbit with two rational rotations.
structure V6 where
  a : Int
  b : Int
  c : Int
  d : Int
  t : Int
  e : Int
  deriving DecidableEq, Repr

def state (k : Nat) : V6 :=
  ⟨(gp ⟨8,1⟩ (2*k)).re,(gp ⟨8,1⟩ (2*k)).im,
   (gp ⟨4,7⟩ (2*k)).re,(gp ⟨4,7⟩ (2*k)).im,(k:Int),1⟩

def advance (v : V6) : V6 :=
  ⟨63*v.a-16*v.b,16*v.a+63*v.b,
   -33*v.c-56*v.d,56*v.c-33*v.d,v.t+v.e,v.e⟩

def readout (v : V6) : Int := 34*v.a+4*v.c+v.d+v.t

theorem state_step (k : Nat) : state (k+1)=advance (state k) := by
  unfold state advance
  rw [show 2*(k+1)=2*k+1+1 by omega]
  simp only [gp,mul]
  congr 1 <;> grind

theorem readout_hard (k : Nat) : hard (2*k)=2*readout (state k) := by
  unfold hard readout state
  rw [gp_even_B,show (⟨4,-7⟩:G)=conj ⟨4,7⟩ by decide,gp_conj_g]
  simp [mul,conj]
  grind

theorem rotation_blocks (v : V6) :
    (advance v).a^2+(advance v).b^2=65^2*(v.a^2+v.b^2) ∧
    (advance v).c^2+(advance v).d^2=65^2*(v.c^2+v.d^2) := by
  simp [advance,Int.pow_succ]
  grind

theorem fixed_hyperplane (k : Nat) :
    hard (2*k)=0 ↔ readout (state k)=0 := by
  rw [readout_hard]
  omega

end DOAMVector
#print axioms DOAMVector.state_step
#print axioms DOAMVector.readout_hard
#print axioms DOAMVector.rotation_blocks
#print axioms DOAMVector.fixed_hyperplane
