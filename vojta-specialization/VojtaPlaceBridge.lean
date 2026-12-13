import OAI.NumberTheory.EffectiveVojta.Contact.CountingFunction
import OAI.NumberTheory.Transcendence.Arith.Place.Budget

/-! Candidate bridge using the actual pinned upstream place and contact APIs.
The complete scheme-level specialization is not supplied here. -/
noncomputable section
open scoped Classical BigOperators
open AlgebraicGeometry NumberField Function
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

namespace DOAMVojtaPlace
open OAI.NumberTheory.EffectiveVojta

def primeLog (S : Finset Nat.Primes) : Option Nat.Primes → ℝ
  | none => 0
  | some p => if p ∈ S then Real.log (p.val : ℝ) else 0

theorem primeLog_support (S : Finset Nat.Primes) :
    Function.support (primeLog S) ⊆ ↑(S.image some) := by
  intro b hb
  cases b with
  | none => exact False.elim (hb rfl)
  | some p =>
    by_cases h : p ∈ S
    · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem some h)
    · exact False.elim (hb (by simp [primeLog,h]))

theorem primeLog_finite (S : Finset Nat.Primes) :
    HasFiniteSupport (primeLog S) :=
  (S.image some).finite_toSet.subset (primeLog_support S)

theorem primeLog_sum (S : Finset Nat.Primes) :
    (∑ᶠ b, primeLog S b) = ∑ p ∈ S, Real.log (p.val : ℝ) := by
  rw [finsum_eq_sum_of_support_subset _ (s := S.image some) (primeLog_support S)]
  rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  exact Finset.sum_congr rfl (fun p hp => by simp [primeLog,hp])

theorem primeLog_nonneg (S : Finset Nat.Primes) (b : Option Nat.Primes) :
    0 ≤ primeLog S b := by
  cases b with
  | none => exact le_rfl
  | some p =>
    unfold primeLog
    split
    · exact Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
    · exact le_rfl

-- All contributions above a given rational prime have total weight 1.
-- This is an upper bound for the actual normalized contact count.
theorem contact_le_primes
    {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    {X : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X}
    (t : Contact π D) (x : X.pt F) (hD : x.support ∉ D)
    (S : Finset Nat.Primes)
    (hhit : ∀ w : FinPlace F, t.hit x w → w.resPrime ∈ S) :
    t.count x ≤ ∑ p ∈ S, Real.log (p.val : ℝ) := by
  let f : Place F → ℝ := fun v =>
    match v with
    | .inf _ => 0
    | .fin w => if t.hit x w then w.place.weight * step w.place else 0
  have hf : HasFiniteSupport f := by
    refine ((t.finite_hit x hD).image (Place.fin : FinPlace F → Place F)).subset ?_
    intro v hv
    cases v with
    | inf w => exact False.elim (hv rfl)
    | fin w =>
      have hw : t.hit x w := by
        by_contra hn
        exact hv (by simp [f,hn])
      exact ⟨w,hw,rfl⟩
  have hcount : t.count x = ∑ᶠ v, f v := by
    rw [Place.finsum_split hf]
    have hzero : (∑ w : InfinitePlace F, f (.inf w))=0 :=
      Finset.sum_eq_zero (fun _ _ => rfl)
    rw [hzero,zero_add]
    unfold Contact.count
    rw [div_eq_mul_inv,finsum_mul]
    refine finsum_congr fun w => ?_
    by_cases hw : t.hit x w
    · simp [f,hw,weight_mul_step,div_eq_mul_inv]
    · simp [f,hw]
  rw [hcount,← primeLog_sum S,← Place.weighted_base F (primeLog_finite S)]
  apply finsum_le_finsum hf
    ((Place.hasFiniteSupport_base (K := F) (primeLog_finite S)).mul_right Place.weight)
  intro v
  cases v with
  | inf w => simp [f,primeLog]
  | fin w =>
    by_cases hw : t.hit x w
    · have hp := hhit w hw
      simp only [f,hw,if_true]
      change w.place.weight * step w.place ≤ w.place.weight * primeLog S (some w.resPrime)
      rw [show primeLog S (some w.resPrime)=Real.log (w.resPrime.val:ℝ) by simp [primeLog,hp]]
      apply mul_le_mul_of_nonneg_left _ w.place.weight_pos.le
      rw [step_fin]
      exact div_le_self (Real.log_nonneg (by exact_mod_cast w.resPrime.property.one_lt.le))
        (by exact_mod_cast w.e_pos)
    · simp only [f,hw,if_false]
      exact mul_nonneg (Place.weight_pos _).le (primeLog_nonneg S _)

-- Height lower bound from a single coordinate normalized to 1:
-- all finite-place contributions are nonnegative and archimedean
-- weights sum to one. No choice of primitive Gaussian gcd needed.
theorem height_ge_arch
    {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (x : ι → F) (i j : ι) (h1 : x j=1)
    (R : ℝ) (hR : 0<R)
    (harch : ∀ w : InfinitePlace F, R≤(Place.inf w).abv (x i)) :
    Real.log R ≤ Height.logHeight x / Module.finrank ℚ F := by
  have hrange := Set.finite_range x
  have hone (v : Place F) : 1≤v.abvMax x := by
    simpa [h1] using v.le_abvMax hrange j
  have hf : HasFiniteSupport (fun v : Place F => v.weight * Real.log (v.abvMax x)) :=
    (Place.hasFiniteSupport_log_abvMax hrange).mul_right Place.weight
  rw [Place.logHeight_eq x hrange]
  change Real.log R≤∑ᶠ v : Place F, v.weight * Real.log (v.abvMax x)
  rw [Place.finsum_split hf]
  have hfin : 0≤∑ᶠ w : FinPlace F,
      (Place.fin w).weight * Real.log ((Place.fin w).abvMax x) :=
    finsum_nonneg fun w => mul_nonneg (Place.weight_pos _).le (Real.log_nonneg (hone _))
  apply le_trans _ (le_add_of_nonneg_right hfin)
  calc
    Real.log R = (∑ w : InfinitePlace F, (Place.inf w).weight)*Real.log R := by
      rw [Place.sum_weight_inf,one_mul]
    _ = ∑ w : InfinitePlace F, (Place.inf w).weight*Real.log R := Finset.sum_mul
    _ ≤ _ := Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left
        (Real.log_le_log hR ((harch w).trans ((Place.inf w).le_abvMax hrange i)))
        (Place.weight_pos _).le

end DOAMVojtaPlace
#print axioms DOAMVojtaPlace.contact_le_primes
#print axioms DOAMVojtaPlace.height_ge_arch

namespace DOAMVojtaPlace
open OAI.NumberTheory.EffectiveVojta

-- The remaining specialization supplies the actual representative
-- and coefficient primitivity of XY(X+Y). This lemma uses the
-- upstream reduction theorem, not a new abstract radical law.
theorem rational_eval_forces_prime
    {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    {X : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X}
    (c : HomogContact π D) (x : X.pt F)
    (u : Fin c.embedding.n → F)
    (hr : c.embedding.Rep x u)
    (p : MvPolynomial (Fin c.embedding.n) K)
    (hp : p ∈ c.equations) (hne : p ≠ 0)
    (q : Nat)
    (heval : p.eval₂ (π.pt x).toRingHom u = -(q:F))
    (hprim : ∀ w : FinPlace F, ¬w.resPrime.val ∣ q →
      HomogContact.Primitive (w.valuation F) u)
    (hscale : ∀ w : FinPlace F, ¬w.resPrime.val ∣ q →
      HomogContact.PrimitiveScale (w.valuation F) (π.pt x).toRingHom p 1)
    (w : FinPlace F) (hh : c.hit x w) : w.resPrime.val ∣ q := by
  by_contra hn
  have ha : w.abv (q:F)=1 := by
    have H := (w.abv_eq_one_iff (q:𝓞 F)).mpr
      (fun h => hn ((w.natCast_mem q).mp h))
    simpa using H
  have hv : w.valuation F (q:F)=1 := by
    rw [← map_one (w.valuation F),le_antisymm_iff,← w.abv_le_iff,
      ← w.abv_le_iff,← le_antisymm_iff,map_one]
    exact ha
  have H := HomogContact.reduction_of_hit hh hr (hprim w hn) hp hne (hscale w hn)
  rw [one_mul,heval,map_neg,hv] at H
  exact (lt_irrefl _ H)

-- Convert the normalized logarithmic inequality with prescribed -1
-- into the exact Nat inequality accepted by NormClosingCore.
-- h is the height, r the contact count, delta the discriminant term.
theorem norm_inequality_of_log (A G R : Nat)
    (hA : 0<A) (hG : 0<G) (hR : 0<R)
    (h r delta : ℝ)
    (hheight : Real.log (A:ℝ)-Real.log (G:ℝ)≤2*h)
    (hcount : r≤Real.log (R:ℝ))
    (hdisc : delta≤Real.log 2)
    (hvojta : h≤r+delta+h/6-1) :
    A^5≤G^5*R^12 := by
  have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have H : 5*Real.log (A:ℝ)≤5*Real.log (G:ℝ)+12*Real.log (R:ℝ) := by
    linarith
  by_contra hn
  have Hlt : (G:ℝ)^5*(R:ℝ)^12<(A:ℝ)^5 := by
    exact_mod_cast (Nat.lt_of_not_ge hn)
  have L := Real.log_lt_log (show (0:ℝ)<(G:ℝ)^5*(R:ℝ)^12 by positivity) Hlt
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at L
  norm_num at L
  linarith

end DOAMVojtaPlace
#print axioms DOAMVojtaPlace.rational_eval_forces_prime
#print axioms DOAMVojtaPlace.norm_inequality_of_log
