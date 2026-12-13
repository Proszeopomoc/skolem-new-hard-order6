import VojtaOrbitCore
set_option maxHeartbeats 10000000
namespace DOAMGeometryLocal
open GlobalSeparation DOAMGaussianUpper DOAMVojtaOrbit DOAMNormClosing

-- A purely algebraic certificate of invertibility modulo m.
def unitMod (m : Int) (a : G) : Prop :=
  ∃ b : G, ∃ u v : Int,
    (mul a b).re=1+m*u ∧ (mul a b).im=m*v

theorem unit_product_left (m : Int) (a b : G)
    (h : unitMod m (mul a b)) : unitMod m a := by
  obtain ⟨c,u,v,hr,hi⟩ := h
  refine ⟨mul b c,u,v,?_,?_⟩
  · simp [mul] at *
    grind
  · simp [mul] at *
    grind

theorem unit_product_right (m : Int) (a b : G)
    (h : unitMod m (mul a b)) : unitMod m b := by
  have E : mul a b=mul b a := by apply geq <;> simp [mul] <;> grind
  rw [E] at h
  exact unit_product_left m b a h

theorem contact_unit (m : Int) (k : Nat) (hz : hard (2*k)=0)
    (u v : Int) (hinv : (q k:Int)*u=1+m*v) :
    unitMod m (W k) ∧ unitMod m (Z k) ∧ unitMod m (add (W k) (Z k)) := by
  have H : unitMod m (mul (mul (W k) (Z k)) (add (W k) (Z k))) := by
    rw [contact_product k hz]
    refine ⟨scalar (-u),v,0,?_,?_⟩
    · simp [mul,scalar]
      grind
    · simp [mul,scalar]
  have h := unit_product_left _ _ _ H
  exact ⟨unit_product_left _ _ _ h,unit_product_right _ _ _ h,
    unit_product_right _ _ _ H⟩

-- Chart change t=X/Y, s=Y/X.  In the s coordinate the derivative
-- dt/ds is -X^2/Y^2, and the two frame coefficients are
-- Y^2/(X(X+Y)) and X^2/(Y(X+Y)).
-- Cross-multiplying dt/ds * frame_t = (-Y/X) * frame_s gives:
theorem chart_frame_identity (x y : G) :
    mul (mul (neg (mul x x)) (mul y y))
        (mul x (mul y (add x y))) =
      mul (mul (neg y) (mul x x))
        (mul (mul y y) (mul x (add x y))) := by
  apply geq <;> simp [mul,neg,add] <;> grind

-- Algebraic contact on both charts: the affine divisor
-- polynomials t(t+1), s(s+1) become X(X+Y), Y(X+Y)
-- after multiplying by the appropriate squared denominator.
theorem contact_chart_change (x y : G) :
    mul y (mul x (add x y)) = mul x (mul y (add x y)) := by
  apply geq <;> simp [mul,add] <;> grind

-- Generator coordinates on the two charts are (X,Y) and (-X,-Y)
-- after clearing their chart denominators. Their projective
-- cross determinant is exactly zero; neither tuple is zero
-- when the original projective coordinates are not both zero.
theorem section_coordinates (x y : G) :
    mul x (neg y)=mul y (neg x) := by
  apply geq <;> simp [mul,neg] <;> grind

theorem sections_nonzero (x y : G) (h : x≠⟨0,0⟩ ∨ y≠⟨0,0⟩) :
    neg x≠⟨0,0⟩ ∨ neg y≠⟨0,0⟩ := by
  have H : ∀ a : G, neg a=⟨0,0⟩ → a=⟨0,0⟩ := by
    intro a ha
    have hr := congrArg G.re ha
    have hi := congrArg G.im ha
    apply geq <;> simp [neg] at * <;> omega
  rcases h with h|h
  · exact Or.inl (fun e => h (H x e))
  · exact Or.inr (fun e => h (H y e))

end DOAMGeometryLocal
#print axioms DOAMGeometryLocal.contact_unit
#print axioms DOAMGeometryLocal.chart_frame_identity
#print axioms DOAMGeometryLocal.contact_chart_change
#print axioms DOAMGeometryLocal.section_coordinates
#print axioms DOAMGeometryLocal.sections_nonzero
