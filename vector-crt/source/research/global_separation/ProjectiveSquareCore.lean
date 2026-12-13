import HardABCBridge
set_option maxHeartbeats 10000000
namespace DOAMProjectiveSquare
open GlobalSeparation

def quarter (z : G) : G := ⟨z.im,-z.re⟩
def inChart (z : G) : Prop := 0<z.re ∧ -z.re≤z.im ∧ z.im≤z.re

theorem chart_cover (z : G) (h : z.re≠0 ∨ z.im≠0) :
    inChart z ∨ inChart (quarter z) ∨ inChart (quarter (quarter z)) ∨
    inChart (quarter (quarter (quarter z))) := by
  simp [inChart,quarter]
  omega

theorem quarter_norm (z : G) : norm (quarter z)=norm z := by
  simp [quarter,norm]
  grind

theorem gp_add (a : G) (m n : Nat) : gp a (m+n)=mul (gp a m) (gp a n) := by
  induction n with
  | zero => apply geq <;> simp [gp,mul]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [gp,ih]
    exact mul_assoc_g _ _ _

theorem half_power (z : G) (k : Nat) : gp z (2*k)=mul (gp z k) (gp z k) := by
  rw [show 2*k=k+k by omega,gp_add]

def dual (b : G) : G := ⟨38*b.re+b.im,b.re+30*b.im⟩
def quadratic (a z : G) : Int :=
  a.re*(z.re*z.re-z.im*z.im)-2*a.im*z.re*z.im

theorem dual_projection (a b : G) :
    (mul (den a) b).re=(mul (dual b) a).re := by
  simp [den,dual,add,mul,conj]
  grind

theorem quadratic_identity (a z : G) :
    quadratic a z=(mul a (mul z z)).re := by
  simp [quadratic,mul]
  grind

theorem hard_half_vectors (k : Nat) :
    hard (2*k)=2*((k:Int)+quadratic (den (mul (gp U k) (gp U k))) (gp V k)) := by
  rw [hard_even,half_power U,half_power V,quadratic_identity]
  grind

theorem hard_half_dual (k : Nat) :
    hard (2*k)=2*((k:Int)+quadratic (dual (mul (gp V k) (gp V k))) (gp U k)) := by
  rw [hard_even,dual_projection,half_power U,half_power V,quadratic_identity]
  grind

-- Binary quadratic form reduced to a generalized Pell equation.
theorem pell_identity (a z : G) :
    (a.re*z.re-a.im*z.im)^2 - norm a*z.im^2 = a.re*quadratic a z := by
  simp [norm,quadratic,Int.pow_succ]
  grind

-- At a zero both variable-modulus norm residues must be squares.
-- The inverse b of R modulo m is an explicit certificate obligation.
theorem square_projection (m k R N w b : Int)
    (hk : m ∣ k) (hinv : m ∣ R*b-1)
    (hEq : k*k+w*w=R*R*N) :
    m ∣ N-(b*w)^2 := by
  obtain ⟨d,hd⟩ := hk
  obtain ⟨c,hc⟩ := hinv
  refine ⟨m*d*d*b*b-(2*c+m*c*c)*N,?_⟩
  have H := congrArg (fun x : Int => b*b*x) hEq
  simp only [Int.pow_succ] at *
  grind

theorem hard_self_modulus (k : Nat) (m b5 b13 : Int)
    (hm : m ∣ (k:Int))
    (h5 : m ∣ (5:Int)^k*b5-1)
    (h13 : m ∣ (13:Int)^k*b13-1)
    (hz : hard (2*k)=0) :
    (∃ x : Int, m ∣ norm (den (gp U (2*k)))-x^2) ∧
    (∃ y : Int, m ∣ norm (dual (gp V (2*k)))-y^2) := by
  let a := gp U (2*k)
  let b := gp V (2*k)
  let P := mul (den a) b
  let Q := mul (dual b) a
  have H := hard_even k
  rw [hz] at H
  have hp : P.re=-(k:Int) := by change 0=2*(k:Int)+2*P.re at H; omega
  have hq : Q.re=-(k:Int) := by
    have H := dual_projection a b
    change P.re=Q.re at H
    omega
  have ha : norm a=(5:Int)^(2*k) := by dsimp [a]; rw [norm_gp]; rfl
  have hb : norm b=(13:Int)^(2*k) := by dsimp [b]; rw [norm_gp]; rfl
  rw [show 2*k=k+k by omega,Int.pow_add] at ha hb
  have E1 : (k:Int)*(k:Int)+P.im*P.im=(13:Int)^k*13^k*norm (den a) := by
    calc
      _ = norm P := by simp [norm,hp,Int.neg_mul_neg]
      _ = norm (den a)*norm b := by dsimp [P]; rw [norm_mul]
      _ = _ := by rw [hb]; ac_rfl
  have E2 : (k:Int)*(k:Int)+Q.im*Q.im=(5:Int)^k*5^k*norm (dual b) := by
    calc
      _ = norm Q := by simp [norm,hq,Int.neg_mul_neg]
      _ = norm (dual b)*norm a := by dsimp [Q]; rw [norm_mul]
      _ = _ := by rw [ha]; ac_rfl
  exact ⟨⟨b13*P.im,square_projection m k (13^k) _ P.im b13 hm h13 E1⟩,
         ⟨b5*Q.im,square_projection m k (5^k) _ Q.im b5 hm h5 E2⟩⟩

end DOAMProjectiveSquare
#print axioms DOAMProjectiveSquare.chart_cover
#print axioms DOAMProjectiveSquare.hard_half_vectors
#print axioms DOAMProjectiveSquare.hard_half_dual
#print axioms DOAMProjectiveSquare.pell_identity
#print axioms DOAMProjectiveSquare.square_projection
#print axioms DOAMProjectiveSquare.hard_self_modulus
