import OMAStatements.S_mo_344163

/-
Crux. For every field K : Type u, subring R of K, and Weierstrass curve W over R
with a₁ = a₂ = a₃ = a₆ = 0, for every j : K with j² = -1 and j ∉ R, and for
every F : Completion W, there exists f : AlgebraicEnd (W.map R.subtype) such
that for every g : FormalEnd F.law, ¬ IsCompletion R W F f g.

The endomorphism [X:Y:Z] ↦ [jX:Y:-jZ] acts on the identity parameter as t ↦ jt.
Over the coefficient ring ℤ[2i] of y² = x³ + 2ix, this linear coefficient is absent.
-/

namespace Counterexample344163

open OMA.S_mo_344163 WeierstrassCurve
open scoped WeierstrassCurve.Projective

universe u
variable {K A B : Type u} [Field K] [CommRing A] [CommRing B]

private def rotate (j : A) (v : Fin 3 → A) : Fin 3 → A :=
  ![j * v 0, v 1, -j * v 2]

private theorem rotate_smul (j : A) (a : Aˣ) (v : Fin 3 → A) :
    rotate j (a • v) = a • rotate j v := by
  funext n
  fin_cases n <;> simp [rotate, Units.smul_def, Pi.smul_apply] <;> ring

private noncomputable def rotateClass (j : A) :
    Projective.PointClass A → Projective.PointClass A :=
  Quotient.map' (rotate j) (by
    intro v w h
    obtain ⟨a, rfl⟩ := h
    exact ⟨a, (rotate_smul j a w).symm⟩)

private theorem rotate_equation {W : WeierstrassCurve A}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h₆ : W.a₆ = 0)
    {j : A} (hj : j ^ 2 = -1) {v : Fin 3 → A} (hv : W.toProjective.Equation v) :
    W.toProjective.Equation (rotate j v) := by
  rw [Projective.Equation, Projective.eval_polynomial] at hv ⊢
  simp [rotate, h₁, h₂, h₃, h₆, mul_pow, hj, pow_succ _ 2] at hv ⊢
  linear_combination -j * hv

private theorem rotate_unit {j : A} (hj : IsUnit j) {v : Fin 3 → A}
    (hv : ∃ n, IsUnit (v n)) : ∃ n, IsUnit (rotate j v n) := by
  obtain ⟨n, hn⟩ := hv
  refine ⟨n, ?_⟩
  fin_cases n
  · exact hj.mul hn
  · exact hn
  · exact hj.neg.mul hn

private theorem rotate_natural (f : A →+* B) (j : A) (p : Projective.PointClass A) :
    pointClassMap f (rotateClass j p) = rotateClass (f j) (pointClassMap f p) := by
  induction p using Quotient.inductionOn with
  | _ v =>
    change (⟦f ∘ rotate j v⟧ : Projective.PointClass B) = ⟦rotate (f j) (f ∘ v)⟧
    congr 1
    funext n
    fin_cases n <;> simp [rotate]

private noncomputable def rotation (W : WeierstrassCurve K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h₆ : W.a₆ = 0)
    (j : K) (hj : j ^ 2 = -1) : AlgebraicEnd W where
  app k p := ⟨rotateClass (k j) p.val, by
    obtain ⟨v, hvp, hv, hu⟩ := p.property
    have hjk : (k j) ^ 2 = -1 := by simpa using congrArg k hj
    have hunit : IsUnit (k j) :=
      (show IsUnit j from (isUnit_iff_ne_zero.mpr (by
        rintro rfl
        simpa using hj))).map k
    refine ⟨rotate (k j) v, congrArg (rotateClass (k j)) hvp, ?_, rotate_unit hunit hu⟩
    apply rotate_equation _ _ _ _ hjk hv <;> simp [h₁, h₂, h₃, h₆]⟩
  natural k f p := Subtype.ext (rotate_natural f (k j) p.val)
  pointed k := by
    apply Subtype.ext
    change (⟦rotate (k j) ![0, 1, 0]⟧ : Projective.PointClass _) = ⟦![0, 1, 0]⟧
    congr 1
    funext n
    fin_cases n <;> simp [rotate]

private theorem no_integral_restriction (R : Subring K) (W : WeierstrassCurve R)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h₆ : W.a₆ = 0)
    (j : K) (hj : j ^ 2 = -1) (hjR : j ∉ R) (F : Completion W) :
    ∃ f : AlgebraicEnd (W.map R.subtype),
      ∀ g : FormalEnd F.law, ¬ IsCompletion R W F f g := by
  let f := rotation (W.map R.subtype) (by simp [h₁]) (by simp [h₂])
    (by simp [h₃]) (by simp [h₆]) j hj
  refine ⟨f, ?_⟩
  intro g hg
  let s := g.val.map R.subtype
  let w := F.w.map R.subtype
  change (⟦rotate (PowerSeries.C j) (chartPoint PowerSeries.X w)⟧ :
    Projective.PointClass (PowerSeries K)) = ⟦chartPoint s (w.subst s)⟧ at hg
  obtain ⟨a, ha⟩ := Quotient.exact hg
  have ha₁ : (a : PowerSeries K) = 1 := by
    simpa [rotate, chartPoint, Units.smul_def, Pi.smul_apply] using congrFun ha (1 : Fin 3)
  have hs : s = PowerSeries.C j * PowerSeries.X := by
    simpa [rotate, chartPoint, Units.smul_def, Pi.smul_apply, ha₁] using congrFun ha (0 : Fin 3)
  have hc := congrArg (PowerSeries.coeff 1) hs
  dsimp only [s] at hc
  rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one] at hc
  rw [← hc] at hjR
  exact hjR (PowerSeries.coeff 1 g.val).property

private def evenImaginaryIntegers : Subring ℂ where
  carrier := {z | ∃ a b : ℤ, z.re = a ∧ z.im = 2 * (b : ℝ)}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  one_mem' := ⟨1, 0, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨a, b, ha, hb⟩ ⟨c, d, hc, hd⟩
    refine ⟨a + c, b + d, ?_, ?_⟩
    · simp [ha, hc]
    · simp [hb, hd, mul_add]
  mul_mem' := by
    rintro x y ⟨a, b, ha, hb⟩ ⟨c, d, hc, hd⟩
    refine ⟨a * c - 4 * b * d, a * d + b * c, ?_, ?_⟩
    · rw [Complex.mul_re, ha, hb, hc, hd]
      push_cast
      ring
    · rw [Complex.mul_im, ha, hb, hc, hd]
      push_cast
      ring
  neg_mem' := by
    rintro x ⟨a, b, ha, hb⟩
    exact ⟨-a, -b, by simp [ha], by simp [hb, mul_neg]⟩

private theorem not_mem_coefficient_subring (e : K →+* ℂ) (j : K) (he : e j = Complex.I) :
    j ∉ Subring.closure ({2 * j} : Set K) := by
  have hle : Subring.closure ({2 * j} : Set K) ≤ evenImaginaryIntegers.comap e := by
    apply Subring.closure_le.mpr
    rw [Set.singleton_subset_iff]
    change e (2 * j) ∈ evenImaginaryIntegers
    rw [map_mul, map_ofNat, he]
    exact ⟨0, 1, by simp [Complex.mul_re], by simp [Complex.mul_im]⟩
  intro hj
  obtain ⟨a, b, ha, hb⟩ : e j ∈ evenImaginaryIntegers := hle hj
  rw [he, Complex.I_im] at hb
  have hf : (1 : ℤ) = 2 * b := by exact_mod_cast hb
  omega

open scoped IntermediateField

private noncomputable def gaussianField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.I}

private theorem model_exists :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (j : K) (R : Subring K)
      (W : WeierstrassCurve R), j ^ 2 = -1 ∧ j ∉ R ∧
        W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0 ∧ W.a₆ = 0 ∧
        coefficientRing (W.map R.subtype) = R ∧ (W.map R.subtype).IsElliptic := by
  let K := ULift.{u} ↥gaussianField
  letI : FiniteDimensional ℚ ↥gaussianField :=
    IntermediateField.adjoin.finiteDimensional Complex.isIntegral_rat_I
  letI : NumberField K := NumberField.of_module_finite ℚ K
  let e : K →+* ℂ := gaussianField.val.toRingHom.comp ULift.ringEquiv.toRingHom
  let j : K := ⟨⟨Complex.I, IntermediateField.mem_adjoin_simple_self ℚ Complex.I⟩⟩
  have he : e j = Complex.I := rfl
  have hj : j ^ 2 = -1 := e.injective (by simp [he, Complex.I_sq])
  let R := Subring.closure ({2 * j} : Set K)
  have hmem : 2 * j ∈ R := Subring.subset_closure (Set.mem_singleton _)
  let W : WeierstrassCurve R := ⟨0, 0, 0, ⟨2 * j, hmem⟩, 0⟩
  have hW : W.map R.subtype = (⟨0, 0, 0, 2 * j, 0⟩ : WeierstrassCurve K) := rfl
  refine ⟨K, inferInstance, ‹NumberField K›, j, R, W, hj,
    not_mem_coefficient_subring e j he, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [hW]
    change Subring.closure ({0, 0, 0, 2 * j, 0} : Set K) = R
    apply le_antisymm
    · apply Subring.closure_le.mpr
      simp [Set.insert_subset_iff, hmem]
    · apply Subring.closure_le.mpr
      exact Set.singleton_subset_iff.mpr (Subring.subset_closure (by simp))
  · rw [hW, WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    intro hz
    apply_fun e at hz
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, he] at hz

end Counterexample344163

open Counterexample344163 OMA.S_mo_344163

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344163.main) := by
  intro h
  obtain ⟨K, instField, instNumberField, j, R, W, hj, hjR, h₁, h₂, h₃, h₆, hC, hE⟩ :=
    model_exists
  obtain ⟨F, restrict, _, hrestrict⟩ := h K R W hC hE
  obtain ⟨f, hf⟩ := no_integral_restriction R W h₁ h₂ h₃ h₆ j hj hjR F
  exact hf _ (hrestrict f)
