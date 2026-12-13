import OAI.NumberTheory.EffectiveVojta.Main
import OAI.NumberTheory.EffectiveVojta.Extraction.ConstructorTree
import VojtaInputCandidate

/-! Bounded executable probe of the upstream proof search.
No claim of a correctly encoded geometric Problem or a valid output
for our orbit until the Encoded and height/radical bridges are proved. -/
namespace DOAMVojtaProbe
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel

noncomputable def proposedCut : Part Cut :=
  prescribe (DOAMVojtaInput.input,-1)

-- The upstream config is a closed constructor DAG. Attempt to
-- re-elaborate it as a computable definition, and check its identity.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def runtimeConfig : Config := explicit_value% config

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem config_checked : runtimeConfig = config := by explicit_rfl

-- At most 16 steps; no infinite search in the audit.
def probe : IO Unit := do
  for i in [:16] do
    match Algorithm.prescribeStep runtimeConfig.step (DOAMVojtaInput.input,-1) i with
    | some e =>
      IO.println s!"CANDIDATE_CUT at step {i}: {reprStr e}"
      return
    | none => pure ()
  IO.println "NO_CANDIDATE_IN_16_STEPS"

#check algorithms_correct.prescribe_spec
#print axioms config_checked
#eval probe

end DOAMVojtaProbe
