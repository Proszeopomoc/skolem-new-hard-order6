import ArchiveBoundCore
import FastModCore
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
namespace DOAMConcreteBridge
open GlobalSeparation DOAMArchiveBound DOAMArchiveCRT DOAMFinitePrefix DOAMFastMod

theorem ordinary_check (p : Int) (n : Nat) (h : fmhard p n=0) :
    p ∣ hard n := by
  rw [fmhard_eq,mhard_correct] at h
  exact Int.dvd_iff_emod_eq_zero.mpr h

def scalarCheck (p a b c : Int) (n : Nat) : Int :=
  ((n:Int)+34*fastI p a n+c*fastI p b n)%p

theorem scalarCheck_correct (p a b c : Int) (n : Nat) :
    scalarCheck p a b c n = ((n:Int)+34*a^n+c*b^n)%p := by
  simp only [scalarCheck,fastI_correct]
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  refine ⟨-34*(a^n/p)-c*(b^n/p),?_⟩
  rw [Int.emod_def,Int.emod_def]
  grind

theorem scalar5_check (p I : Int) (n : Nat)
    (h : scalarCheck p (8-I) (-4-7*I) (4-I) n=0) :
    p ∣ split5 I n := by
  rw [scalarCheck_correct] at h
  apply Int.dvd_iff_emod_eq_zero.mpr
  simpa [split5,DOAMPrimeLift.readout,DOAMArchiveCRT.scalar_gp] using h

theorem scalar13_check (p I : Int) (n : Nat)
    (h : scalarCheck p (8-I) (-4+7*I) (4+I) n=0) :
    p ∣ split13 I n := by
  rw [scalarCheck_correct] at h
  apply Int.dvd_iff_emod_eq_zero.mpr
  simpa [split13,DOAMPrimeLift.readout,DOAMArchiveCRT.scalar_gp] using h

end DOAMConcreteBridge
#print axioms DOAMConcreteBridge.ordinary_check
#print axioms DOAMConcreteBridge.scalar5_check
#print axioms DOAMConcreteBridge.scalar13_check
