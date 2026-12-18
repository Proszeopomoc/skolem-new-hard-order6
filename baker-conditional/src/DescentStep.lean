/-!
# The Frobenius descent step for New Hard (algebraic part)

Author of this file: Claude (Anthropic), 2026-12-18, at the request of
Michal Machura. See SCHANUEL_LOW_DESCENT.md, section 4.

`S k = 2 Re(34 a^k + (4+i) b^k)` with `a = 8+i`, `b = -4+7i`, and
`hard n = n + S n` is New Hard.  For a prime `p` the Frobenius map on
`Z[i]/(p)` is the identity (split `p`) or complex conjugation (inert `p`).
This file proves the descent step FROM the Frobenius congruences, which
enter as explicit hypotheses (componentwise congruences mod `p`);
the Frobenius fact itself is standard but NOT formalized here.

* split:  `a^p ≡ a`, `b^p ≡ b`  ⇒  `S (p+k) ≡ S (k+1)` and
  `hard (p+m) ≡ m + S (m+1)`                                    (mod p)
* inert:  `a^p ≡ conj a`, `b^p ≡ conj b`  ⇒  `S (p+k+1) ≡ 65 * S k` and
  `hard (p+m+1) ≡ (m+1) + 65 * S m`                             (mod p)
-/
namespace DescentStep

structure G where
  re : Int
  im : Int

def mul (a b : G) : G := ⟨a.re*b.re-a.im*b.im, a.re*b.im+a.im*b.re⟩
def conj (a : G) : G := ⟨a.re, -a.im⟩
def gp (a : G) : Nat → G
  | 0 => ⟨1,0⟩
  | n+1 => mul (gp a n) a

def A : G := ⟨8,1⟩
def B : G := ⟨-4,7⟩
def S (k : Nat) : Int := 2*(34*(gp A k).re + (mul ⟨4,1⟩ (gp B k)).re)
def hard (n : Nat) : Int := (n:Int) + S n

theorem hard_values : [hard 0, hard 1, hard 2, hard 3, hard 4, hard 5] =
    [76,499,4134,37393,228720,1799543] := by decide

/-- componentwise congruence of Gaussian integers mod `p` -/
def Cong (p : Int) (x y : G) : Prop := p ∣ (x.re - y.re) ∧ p ∣ (x.im - y.im)

theorem geq (a b : G) (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a; cases b; simp_all

theorem gp_add (a : G) (m n : Nat) : gp a (m+n) = mul (gp a m) (gp a n) := by
  induction n with
  | zero => apply geq <;> simp [gp, mul]
  | succ n ih =>
    rw [Nat.add_succ, gp, ih, gp]
    apply geq <;> simp [mul] <;> grind

theorem split_step (p k : Nat) (hA : Cong p (gp A p) A) (hB : Cong p (gp B p) B) :
    (p:Int) ∣ S (p+k) - S (k+1) := by
  obtain ⟨⟨u1,h1⟩,⟨v1,h2⟩⟩ := hA
  obtain ⟨⟨u2,h3⟩,⟨v2,h4⟩⟩ := hB
  have eA : gp A (p+k) = mul (gp A p) (gp A k) := gp_add _ _ _
  have eB : gp B (p+k) = mul (gp B p) (gp B k) := gp_add _ _ _
  have eA' : gp A (k+1) = mul (gp A k) A := rfl
  have eB' : gp B (k+1) = mul (gp B k) B := rfl
  simp only [S, eA, eB, eA', eB', mul, A, B] at *
  refine ⟨2*(34*(u1*(gp ⟨8,1⟩ k).re - v1*(gp ⟨8,1⟩ k).im)
      + 4*(u2*(gp ⟨-4,7⟩ k).re - v2*(gp ⟨-4,7⟩ k).im)
      - (u2*(gp ⟨-4,7⟩ k).im + v2*(gp ⟨-4,7⟩ k).re)), ?_⟩
  grind

theorem inert_step (p k : Nat) (hA : Cong p (gp A p) (conj A)) (hB : Cong p (gp B p) (conj B)) :
    (p:Int) ∣ S (p+k+1) - 65 * S k := by
  obtain ⟨⟨u1,h1⟩,⟨v1,h2⟩⟩ := hA
  obtain ⟨⟨u2,h3⟩,⟨v2,h4⟩⟩ := hB
  have eA : gp A (p+(k+1)) = mul (gp A p) (gp A (k+1)) := gp_add _ _ _
  have eB : gp B (p+(k+1)) = mul (gp B p) (gp B (k+1)) := gp_add _ _ _
  have eA' : gp A (k+1) = mul (gp A k) A := rfl
  have eB' : gp B (k+1) = mul (gp B k) B := rfl
  rw [show p+k+1 = p+(k+1) by omega]
  simp only [S, eA, eB, eA', eB', mul, A, B, conj] at *
  refine ⟨2*(34*(u1*(mul (gp ⟨8,1⟩ k) ⟨8,1⟩).re - v1*(mul (gp ⟨8,1⟩ k) ⟨8,1⟩).im)
      + 4*(u2*(mul (gp ⟨-4,7⟩ k) ⟨-4,7⟩).re - v2*(mul (gp ⟨-4,7⟩ k) ⟨-4,7⟩).im)
      - (u2*(mul (gp ⟨-4,7⟩ k) ⟨-4,7⟩).im + v2*(mul (gp ⟨-4,7⟩ k) ⟨-4,7⟩).re)), ?_⟩
  simp only [mul]
  grind

theorem hard_split (p m : Nat) (hA : Cong p (gp A p) A) (hB : Cong p (gp B p) B) :
    (p:Int) ∣ hard (p+m) - ((m:Int) + S (m+1)) := by
  obtain ⟨t, ht⟩ := split_step p m hA hB
  refine ⟨1 + t, ?_⟩
  simp only [hard]; push_cast; grind

theorem hard_inert (p m : Nat) (hA : Cong p (gp A p) (conj A)) (hB : Cong p (gp B p) (conj B)) :
    (p:Int) ∣ hard (p+m+1) - (((m+1:Nat):Int) + 65 * S m) := by
  obtain ⟨t, ht⟩ := inert_step p m hA hB
  refine ⟨1 + t, ?_⟩
  simp only [hard]; push_cast; grind

/-- Sanity: the Frobenius hypotheses hold for the split prime 17 and the inert prime 7. -/
theorem frob17 : Cong 17 (gp A 17) A ∧ Cong 17 (gp B 17) B := by unfold Cong; decide
theorem frob7 : Cong 7 (gp A 7) (conj A) ∧ Cong 7 (gp B 7) (conj B) := by unfold Cong; decide

end DescentStep
#print axioms DescentStep.split_step
#print axioms DescentStep.inert_step
#print axioms DescentStep.hard_split
#print axioms DescentStep.hard_inert
#print axioms DescentStep.frob17
#print axioms DescentStep.frob7
