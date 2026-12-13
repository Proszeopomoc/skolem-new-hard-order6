import FinitePrefixCore
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
namespace DOAMFastMod
open GlobalSeparation DOAMFinitePrefix

theorem mul_comm_g (a b : G) : mul a b=mul b a := by
  apply geq <;> simp [mul] <;> grind

theorem mod_mul_both (p : Int) (a b : G) :
    modG p (mul (modG p a) (modG p b))=modG p (mul a b) := by
  rw [modG_mul,mul_comm_g a (modG p b),modG_mul,mul_comm_g b a]

-- Logarithmic depth in the index, rather than forming the full
-- Gaussian powers. The result remains exact modulo p.
def fastG (p : Int) (a : G) (n : Nat) : G :=
  if n=0 then modG p ⟨1,0⟩
  else
    let x := fastG p a (n/2)
    let y := modG p (mul x x)
    if n%2=0 then y else modG p (mul y a)
termination_by n
decreasing_by omega

theorem fastG_correct (p : Int) (a : G) (n : Nat) :
    fastG p a n=modG p (gp a n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [fastG]
    by_cases hz : n=0
    · subst n
      simp [gp]
    · rw [if_neg hz]
      have hlt : n/2<n := by omega
      rw [ih (n/2) hlt]
      dsimp only
      rw [mod_mul_both,← gp_add]
      by_cases he : n%2=0
      · rw [if_pos he,show n/2+n/2=n by omega]
      · rw [if_neg he,modG_mul]
        change modG p (gp a (n/2+n/2+1))=modG p (gp a n)
        rw [show n/2+n/2+1=n by omega]

-- A fast scalar signed power using the same proven Gaussian routine.
def fastI (p a : Int) (n : Nat) : Int := (fastG p ⟨a,0⟩ n).re

theorem scalar_power (a : Int) (n : Nat) :
    gp ⟨a,0⟩ n=⟨a^n,0⟩ := by
  induction n with
  | zero => simp [gp]
  | succ n ih => simp [gp,ih,mul,Int.pow_succ]

theorem fastI_correct (p a : Int) (n : Nat) : fastI p a n=a^n%p := by
  simp [fastI,fastG_correct,scalar_power,modG]

theorem fast_small_check :
    fastG 19 ⟨8,1⟩ 2280=⟨1,0⟩ := by decide +kernel

end DOAMFastMod
#print axioms DOAMFastMod.fastG_correct
#print axioms DOAMFastMod.fastI_correct
#print axioms DOAMFastMod.fast_small_check
