import PolynomialEscapeCore
import ConcreteArchiveNative
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
namespace DOAMClosing
open GlobalSeparation DOAMGaussianUpper DOAMExceptional DOAMPolynomialEscape

-- The final arithmetic implication with all assumptions explicit.
-- This generic theorem has only the ordinary Lean axioms.
def ZeroABC (radN : G → Nat) (K : Nat) : Prop :=
  ∀ k : Nat, hard (2*k)=0 →
    (N (W k))^5≤K*(N (Z k))^5*
      (radN (mul (mul (W k) (conj (W k))) (Z k)))^6

theorem close_abc (L B K : Nat)
    (lower : ∀ n : Nat, n<L → hard n≠0)
    (hL : 2048≤L) (hB : 2*B≤L)
    (radN : G → Nat) (laws : GaussRadicalLaws radN)
    (abc : ZeroABC radN K) (hK : K≤2^(3*B)) :
    ∀ n : Nat, hard n≠0 := by
  intro n hz
  have hn : L≤n := by
    by_cases h : n<L
    · exact False.elim (lower n h hz)
    · omega
  have he := zero_even n hz
  let k := n/2
  have hn2 : n=2*k := by dsimp [k]; omega
  have hk : 1024≤k := by omega
  have hz2 : hard (2*k)=0 := by rw [← hn2]; exact hz
  have H := index_bound k (N (W k)) (N (Z k))
    (radN (mul (mul (W k) (conj (W k))) (Z k))) K B hk
    (N_W_lower k) (by rw [N_Z]; exact Nat.le_refl _)
    (radical_at_zero_bound radN laws k (by omega)) (abc k hz2) hK
  omega

theorem close_vojta (L B K C e : Nat)
    (lower : ∀ n : Nat, n<L → hard n≠0)
    (hL : 2048≤L) (hB : 2*B≤L)
    (radN : G → Nat) (laws : GaussRadicalLaws radN)
    (hK : K≤2^(3*B))
    (lead : G) (cs : List G) (ha : 0<N lead)
    (hc : ∀ c ∈ cs, N c≤C) (hC : C≤2^e)
    (hdegree : 2*cs.length+e≤L)
    (abc_or_exception : ∀ k : Nat, hard (2*k)=0 →
      (N (W k))^5≤K*(N (Z k))^5*(radN (mul (mul (W k) (conj (W k))) (Z k)))^6 ∨
      add (mul lead (gp (W k) cs.length)) (mul (Z k) (low (W k) (Z k) cs))=⟨0,0⟩) :
    ∀ n : Nat, hard n≠0 := by
  intro n
  by_cases hn : n<L
  · exact lower n hn
  · exact close_with_polynomial radN laws K B C e hK lead cs ha hc hC
      abc_or_exception n (by omega)

-- Use a convenient power-of-two floor of the exact archived lower bound.
def Lfloor : Nat := 2^37767
def Bfloor : Nat := 2^37766

theorem archive_floor (n : Nat) (hn : n<Lfloor) : hard n≠0 :=
  DOAMConcreteArchive.no_zero_below n
    (Nat.lt_of_lt_of_le hn DOAMConcreteArchive.lower_bits.1)

theorem double_budget : 2*Bfloor=Lfloor := by
  unfold Bfloor Lfloor
  rw [show (37767:Nat)=37766+1 by decide,Nat.pow_succ]
  exact Nat.mul_comm _ _

theorem floor_large : 2048≤Lfloor := by
  unfold Lfloor
  exact Nat.pow_le_pow_right (by decide : 0<2) (show 11≤37767 by decide)

theorem actual_abc_closure (radN : G → Nat) (laws : GaussRadicalLaws radN)
    (K : Nat) (abc : ZeroABC radN K)
    (hK : K≤2^(3*Bfloor)) : ∀ n : Nat, hard n≠0 :=
  close_abc Lfloor Bfloor K archive_floor floor_large (Nat.le_of_eq double_budget)
    radN laws abc hK

-- The variant with prescribed Vojta constant zero and the proposed
-- K=4096. The genuine Gaussian radical and inequality/cut bridge
-- remain hypotheses; no solver result is supplied by this theorem.
theorem actual_vojta_closure (radN : G → Nat) (laws : GaussRadicalLaws radN)
    (C e : Nat) (lead : G) (cs : List G) (ha : 0<N lead)
    (hc : ∀ c ∈ cs, N c≤C) (hC : C≤2^e)
    (hdegree : 2*cs.length+e≤Lfloor)
    (abc_or_exception : ∀ k : Nat, hard (2*k)=0 →
      (N (W k))^5≤4096*(N (Z k))^5*(radN (mul (mul (W k) (conj (W k))) (Z k)))^6 ∨
      add (mul lead (gp (W k) cs.length)) (mul (Z k) (low (W k) (Z k) cs))=⟨0,0⟩) :
    ∀ n : Nat, hard n≠0 :=
  close_vojta Lfloor 4 4096 C e archive_floor floor_large
    (by have H := floor_large; omega) radN laws (by decide)
    lead cs ha hc hC hdegree abc_or_exception

end DOAMClosing
#print axioms DOAMClosing.close_abc
#print axioms DOAMClosing.close_vojta
#print axioms DOAMClosing.actual_abc_closure
#print axioms DOAMClosing.actual_vojta_closure
