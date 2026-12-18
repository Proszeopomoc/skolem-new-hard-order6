import BinaryOrbit
/-!
# No zero of New Hard below 2^257 (standard axioms only)

Author of this file: Claude (Anthropic), 2026-12-18, at the request of
Michal Machura. It reuses `BinaryOrbit.exact_digits` (repository work,
developed with ChatGPT) and adds a fuel-bounded, structurally recursive
fast exponentiation so that the kernel itself can evaluate the binary
digits `digit 255` and `digit 256` (no `native_decide`).

Statement: `hard n ≠ 0` for every `n < 2^257`.
Reason: a zero `n` satisfies `n % D k = digit k` for all `k`
(`exact_digits`); for `n < D 255 = 2^257` this forces
`digit 255 = n = digit 256`, but the kernel computes `digit 255 ≠ digit 256`.
-/
namespace LowerBound257
open GlobalSeparation DOAMFinitePrefix OrbitFormula BinaryOrbit

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

/-- Fast exponentiation by structural recursion on a fuel argument. -/
def fpow (p : Int) (a : G) : Nat → Nat → G
  | 0, _ => modG p ⟨1,0⟩
  | f+1, n =>
    if n = 0 then modG p ⟨1,0⟩
    else
      let x := fpow p a f (n/2)
      let y := modG p (mul x x)
      if n%2 = 0 then y else modG p (mul y a)

theorem fpow_correct (p : Int) (a : G) (f : Nat) :
    ∀ n, n < 2^f → fpow p a f n = fastG p a n := by
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this
    rw [fpow, fastG]; simp
  | succ f ih =>
    intro n hn
    rw [fpow, fastG]
    by_cases hz : n = 0
    · simp [hz]
    · simp only [hz, ite_false]
      have h2 : n/2 < 2^f := by rw [Nat.pow_succ] at hn; omega
      rw [ih (n/2) h2]

/-- `F` with the structural exponentiation (fuel 260). -/
def Fs (p x : Nat) : Int :=
  (-(68*(fpow p ⟨8,1⟩ 260 x).re+2*(mul ⟨4,1⟩ (fpow p ⟨-4,7⟩ 260 x)).re))%(p:Int)

theorem Fs_eq (p x : Nat) (hx : x < 2^260) : Fs p x = F p x := by
  simp only [Fs, F, fpow_correct p _ 260 x hx]

def digitS : Nat → Nat
  | 0 => 0
  | k+1 => (Fs (D (k+1)) (digitS k)).toNat

theorem D_eq (k : Nat) : D k = 4*2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [D, ih, Nat.pow_succ]; omega

theorem digit_lt (k : Nat) : digit k < D k := by
  cases k with
  | zero => rw [digit, D]; decide
  | succ k =>
    have h := large (k+1)
    have h0 : (0:Int) < (D (k+1):Int) := by omega
    have hf : 0 ≤ F (D (k+1)) (digit k) := Int.emod_nonneg _ (by omega)
    have hl : F (D (k+1)) (digit k) < (D (k+1):Int) := Int.emod_lt_of_pos _ h0
    rw [digit]; omega

theorem digitS_eq (k : Nat) (hk : k ≤ 257) : digitS k = digit k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [digitS, digit, ih (by omega)]
    have hlt := digit_lt k
    have hD : D k ≤ 2^260 := by
      rw [D_eq]
      have : 2^k ≤ 2^258 := Nat.pow_le_pow_right (by decide) (by omega)
      have e : (2:Nat)^260 = 4*2^258 := by decide
      omega
    rw [Fs_eq _ _ (Nat.lt_of_lt_of_le hlt hD)]

/-- Kernel computation: the binary candidate changes between levels 255 and 256. -/
theorem gap : digitS 255 ≠ digitS 256 := by decide +kernel

theorem no_zero_below (n : Nat) (hn : n < 2^257) : hard n ≠ 0 := by
  intro hz
  have h67 := exact_digits n hz 255
  have h68 := exact_digits n hz 256
  have d67 : D 255 = 2^257 := by rw [D_eq]
  have d68 : 2^257 ≤ D 256 := by rw [D_eq]; decide
  rw [Nat.mod_eq_of_lt (by omega)] at h67
  rw [Nat.mod_eq_of_lt (by omega)] at h68
  apply gap
  rw [digitS_eq 255 (by decide), digitS_eq 256 (by decide), ← h67, ← h68]

#print axioms no_zero_below
end LowerBound257
