import VojtaInputCandidate
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Line
import OAI.NumberTheory.EffectiveVojta.ProjectiveSetup

/-! Candidate two-chart payload and actual scheme point interface.
This must be type-checked with pinned Lean/Mathlib. A typecheck alone
will not certify the full Problem.Encoded predicate. -/
namespace DOAMVojtaTwoChart
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta
open DOAMVojtaInput

-- The second chart uses s=Y/X. Coordinate ordering [X:Y] is
-- kept fixed, so the projective tuple is [1,s].
def inverseCoordinates : Recipe := [(0,[],[],[onePoly,tPoly])]
def inverseHeight : HeightCode := (inverseCoordinates,trivialCoordinates)
def inverseContact : ContactCode := ([],true,[(inverseCoordinates,[divisorPoly])])
def inversePacket : Packet := (inverseHeight,inverseHeight,inverseContact)

def inputTwo : Input :=
  ((Kcode,[(affineLine,packet),(affineLine,inversePacket)]),(1,(1,6)))

noncomputable section

-- In the actual upstream API the chart index is the coordinate
-- which is nonzero. [t:1] lies in chart 1, [1:s] in chart 0.
theorem samePoint {K F : Type} [Field K] [Field F] [Algebra K F]
    (t : F) (ht : t ≠ 0) :
    ProjectiveLine.mkPt 1 (Sp.pt (algebraMap K F)) t =
      ProjectiveLine.mkPt 0 (Sp.pt (algebraMap K F)) t⁻¹ := by
  apply (ProjectiveLine.mkPt_eq_iff (by decide : (1:Fin 2) ≠ 0) _ _ _ _).mpr
  exact ⟨rfl,mul_inv_cancel₀ ht⟩

-- Coordinate identity for the two local frames of the
-- log-canonical line. The formal differential dt/ds = -1/s^2
-- must still be identified with the sheaf derivation.
theorem frame_formula {F : Type} [Field F] (s : F)
    (hs : s ≠ 0) (hsp : s+1 ≠ 0) :
    (-1/s^2) / ((1/s)*(1/s+1)) = (-s)/(s*(s+1)) := by
  have ht : 1/s+1 ≠ 0 := by
    intro h
    have H := congrArg (fun x : F => x*s) h
    field_simp [hs] at H
    exact hsp (by linear_combination H)
  field_simp [hs,hsp,ht] <;> ring

end
end DOAMVojtaTwoChart
#print axioms DOAMVojtaTwoChart.samePoint
#print axioms DOAMVojtaTwoChart.frame_formula
