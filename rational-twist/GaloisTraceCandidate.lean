import Mathlib.RingTheory.Trace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! Galois bridge for the rational-zero obstruction.
The cyclotomic-field instantiation and p-adic interpolation remain separate. -/
noncomputable section
open scoped BigOperators ComplexConjugate
namespace DOAMGalois

-- A radical outside the base field has zero trace when all its
-- root-of-unity quotients lie in the base.
theorem trace_zero_of_radical
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E]
    (x : E) (hx : x ≠ 0) (m : ℕ) (a : K)
    (hp : x^m = algebraMap K E a)
    (hroots : ∀ z : E, z^m=1 → z ∈ Set.range (algebraMap K E))
    (hn : x ∉ Set.range (algebraMap K E)) :
    Algebra.trace K E x = 0 := by
  classical
  have hnfix : ¬ ∀ σ : E ≃ₐ[K] E, σ x=x :=
    fun h => hn ((IsGalois.mem_range_algebraMap_iff_fixed x).mpr h)
  obtain ⟨σ,hσ⟩ := not_forall.mp hnfix
  have hquot : (σ x / x)^m=1 := by
    rw [div_pow, ← map_pow, hp, σ.commutes, div_self]
    rw [← hp]
    exact pow_ne_zero m hx
  obtain ⟨c,hc⟩ := hroots _ hquot
  have hcne : c ≠ 1 := by
    intro he
    apply hσ
    rw [he,map_one] at hc
    exact ((div_eq_iff hx).mp hc.symm).trans (one_mul x)
  have heig : σ x = c • x := by
    rw [Algebra.smul_def,hc,div_mul_cancel₀ _ hx]
  have H := Algebra.trace_eq_of_algEquiv σ x
  rw [heig,map_smul,smul_eq_mul] at H
  have H0 : (c-1)*Algebra.trace K E x=0 := by
    rw [sub_mul,one_mul,H,sub_self]
  exact (mul_eq_zero.mp H0).resolve_left (sub_ne_zero.mpr hcne)

-- Sum of radical terms cannot cancel a nonzero base-field term.
theorem no_base_cancellation
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    [CharZero K] [FiniteDimensional K E]
    {ι : Type*} [Fintype ι] (a : K) (ha : a ≠ 0)
    (coeff : ι → K) (x : ι → E)
    (htrace : ∀ i, Algebra.trace K E (x i)=0) :
    algebraMap K E a + ∑ i, algebraMap K E (coeff i)*x i ≠ 0 := by
  classical
  intro hz
  have ht (i : ι) :
      Algebra.trace K E (algebraMap K E (coeff i)*x i)=0 := by
    rw [← Algebra.smul_def,map_smul,htrace,smul_zero]
  have H := congrArg (Algebra.trace K E) hz
  simp only [map_add,map_sum,ht,Finset.sum_const_zero,add_zero,map_zero,
    Algebra.trace_algebraMap,nsmul_eq_mul] at H
  have hd : (Module.finrank K E : K) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank K E).ne'
  exact ha ((mul_eq_zero.mp H).resolve_left hd)

-- A shorter alternative to the prime-by-prime Eisenstein argument:
-- in an abelian number field every automorphism commutes with complex
-- conjugation. If a positive complex squared norm has rational mth
-- power, it is fixed by all automorphisms, hence itself rational.
theorem norm_rational_of_pow
    {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [IsGalois ℚ E] (emb : E →+* ℂ) (c : E ≃ₐ[ℚ] E)
    (hc : ∀ x, emb (c x)=conj (emb x))
    (hcomm : ∀ (σ : E ≃ₐ[ℚ] E) x, σ (c x)=c (σ x))
    (x : E) (m : ℕ) (hm : 0<m) (q : ℚ)
    (hp : (x*c x)^m=algebraMap ℚ E q) :
    x*c x ∈ Set.range (algebraMap ℚ E) := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  have hσ : (σ (x*c x))^m=algebraMap ℚ E q := by
    rw [← map_pow,hp,σ.commutes]
  have hpos : emb (x*c x) = ((‖emb x‖^2 : ℝ) : ℂ) := by
    rw [map_mul,hc,Complex.mul_conj']
  have hposσ : emb (σ (x*c x)) = ((‖emb (σ x)‖^2 : ℝ) : ℂ) := by
    rw [map_mul,hcomm,map_mul,hc,Complex.mul_conj']
  have H := congrArg emb (hσ.trans hp.symm)
  simp only [map_pow,hpos,hposσ] at H
  have Hreal : (‖emb (σ x)‖^2)^m=(‖emb x‖^2)^m := by exact_mod_cast H
  have he := (pow_left_inj₀ (sq_nonneg ‖emb (σ x)‖)
    (sq_nonneg ‖emb x‖) hm.ne').mp Hreal
  apply emb.injective
  rw [hposσ,hpos,he]

theorem val65 : padicValRat 5 (65:ℚ)=1 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h13 : padicValRat 5 (13:ℚ)=0 := by
    rw [show (13:ℚ)=(13:ℕ) by norm_num,padicValRat.of_nat]
    exact_mod_cast (padicValNat.eq_zero_of_not_dvd (p:=5) (n:=13) (by decide))
  rw [show (65:ℚ)=5*13 by norm_num,padicValRat.mul (by norm_num) (by norm_num),
    padicValRat.self (by decide),h13,add_zero]

-- Apply the 5-adic valuation to the rational norm. The extra 48
-- from the interpolation cancels, including signed exponents A.
theorem rational_norm_denominator (r : ℚ) (A : ℤ) (B : ℕ)
    (hp : r^(48*B)=(65:ℚ)^(48*A)) : (B:ℤ) ∣ A := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have H := congrArg (padicValRat 5) hp
  rw [padicValRat.pow,padicValRat.zpow,val65,mul_one] at H
  push_cast at H
  rw [mul_assoc] at H
  exact ⟨padicValRat 5 r,by omega⟩

theorem abelian_norm_denominator
    {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [IsGalois ℚ E] (emb : E →+* ℂ) (c : E ≃ₐ[ℚ] E)
    (hc : ∀ x, emb (c x)=conj (emb x))
    (hcomm : ∀ (σ : E ≃ₐ[ℚ] E) x, σ (c x)=c (σ x))
    (x : E) (A : ℤ) (B : ℕ) (hB : 0<B)
    (hp : (x*c x)^(48*B)=algebraMap ℚ E ((65:ℚ)^(48*A))) :
    (B:ℤ) ∣ A := by
  obtain ⟨r,hr⟩ := norm_rational_of_pow emb c hc hcomm x (48*B)
    (Nat.mul_pos (by decide) hB) _ hp
  apply rational_norm_denominator r A B
  apply (algebraMap ℚ E).injective
  rw [map_pow,hr,hp]

end DOAMGalois
#print axioms DOAMGalois.trace_zero_of_radical
#print axioms DOAMGalois.no_base_cancellation
#print axioms DOAMGalois.norm_rational_of_pow
#print axioms DOAMGalois.val65
#print axioms DOAMGalois.rational_norm_denominator
#print axioms DOAMGalois.abelian_norm_denominator

namespace DOAMGalois

-- Both components in a single theorem. K is the cyclotomic base,
-- E the splitting field. The power and roots-of-unity assumptions
-- express precisely the remaining interpolation/cyclotomic interface.
theorem no_nonintegral_radical_relation
    {K E : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K]
    [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (emb : K →+* ℂ) (c : K ≃ₐ[ℚ] K)
    (hc : ∀ x, emb (c x)=conj (emb x))
    (hcomm : ∀ (σ : K ≃ₐ[ℚ] K) x, σ (c x)=c (σ x))
    (A : ℤ) (B : ℕ) (hB : 0<B) (hdiv : ¬ (B:ℤ) ∣ A)
    {ι : Type*} [Fintype ι]
    (a : K) (ha : a ≠ 0) (coeff lam : ι → K) (x : ι → E)
    (hx : ∀ i, x i ≠ 0)
    (hnorm : ∀ i, lam i * c (lam i) = algebraMap ℚ K 65)
    (hpow : ∀ i, (x i)^(48*B)=algebraMap K E ((lam i)^(48*A)))
    (hroots : ∀ z : E, z^(48*B)=1 → z ∈ Set.range (algebraMap K E)) :
    algebraMap K E a + ∑ i, algebraMap K E (coeff i)*x i ≠ 0 := by
  apply no_base_cancellation a ha coeff x
  intro i
  apply trace_zero_of_radical (x i) (hx i) (48*B) ((lam i)^(48*A)) (hpow i) hroots
  intro hmem
  obtain ⟨r,hr⟩ := hmem
  have H : r^(48*B)=(lam i)^(48*A) := by
    apply (algebraMap K E).injective
    rw [map_pow,hr,hpow]
  have Hc := congrArg c H
  rw [map_pow,map_zpow] at Hc
  have Hn : (r*c r)^(48*B) = algebraMap ℚ K ((65:ℚ)^(48*A)) := by
    rw [mul_pow,H,Hc,← mul_zpow,hnorm,map_zpow]
  exact hdiv (abelian_norm_denominator emb c hc hcomm r A B hB Hn)

end DOAMGalois
#print axioms DOAMGalois.no_nonintegral_radical_relation
