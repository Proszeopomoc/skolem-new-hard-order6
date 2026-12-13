import FastModCore
set_option maxHeartbeats 10000000
namespace DOAMRationalTwist
open GlobalSeparation DOAMFinitePrefix DOAMFastMod

theorem factors :
    mul ⟨2,-1⟩ ⟨3,2⟩ = ⟨8,1⟩ ∧
    mul ⟨2,-1⟩ ⟨-3,2⟩ = ⟨-4,7⟩ ∧
    norm ⟨2,-1⟩ = 5 ∧ norm ⟨3,2⟩ = 13 := by decide

theorem residue_generator :
    mgp 7 ⟨1,2⟩ 48 = ⟨1,0⟩ ∧
    mgp 7 ⟨1,2⟩ 24 ≠ ⟨1,0⟩ ∧
    mgp 7 ⟨1,2⟩ 16 ≠ ⟨1,0⟩ ∧
    mgp 7 ⟨1,2⟩ 12 = ⟨0,6⟩ ∧
    mgp 7 ⟨1,2⟩ 34 = modG 7 ⟨8,1⟩ ∧
    mgp 7 ⟨1,2⟩ 46 = modG 7 ⟨8,-1⟩ ∧
    mgp 7 ⟨1,2⟩ 40 = modG 7 ⟨-4,7⟩ ∧
    mgp 7 ⟨1,2⟩ 40 = modG 7 ⟨-4,-7⟩ := by decide +kernel

theorem first_digit : ∀ j : Fin 7,
    mhard 7 (4+48*j.val)=0 ↔ j.val=2 := by decide +kernel

def phase (n : Nat) : Nat := ((((4:Int)-(n:Int))/6)%4).toNat
def twistedResidue (n : Nat) : Int :=
  let a := mul (fastG 48 ⟨0,-1⟩ (phase n)) (fastG 48 ⟨8,1⟩ n)
  let b := fastG 48 ⟨-4,7⟩ n
  ((n:Int)+68*a.re+8*b.re-2*b.im)%48

theorem twist_table : ∀ r : Fin 48,
    r.val%6=4 → twistedResidue r.val=0 → r.val=4 := by decide +kernel

theorem period_seed :
    mgp 48 ⟨8,1⟩ 48 = ⟨1,0⟩ ∧
    mgp 48 ⟨-4,7⟩ 48 = ⟨1,0⟩ := by decide +kernel

end DOAMRationalTwist
#print axioms DOAMRationalTwist.factors
#print axioms DOAMRationalTwist.residue_generator
#print axioms DOAMRationalTwist.first_digit
#print axioms DOAMRationalTwist.twist_table
#print axioms DOAMRationalTwist.period_seed
