import OMAStatements.S_mo_447358
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

/-!
# Proof of MathOverflow 447358

1. Faithfulness of `minSeminorm` via state separation and GNS representations.
2. Takesaki's theorem: any C*-seminorm `N` on `A ⊗[ℂ] B` strictly positive on nonzero
   elementary tensors satisfies `minSeminorm u ≤ N u` (hence `N u = 0 → u = 0`).
3. Every nonzero closed two-sided ideal of `MinTensor A B` contains a nonzero elementary
   tensor `toMinTensor (a ⊗ₜ[ℂ] b)`.
-/

open scoped TensorProduct InnerProductSpace NNReal ENNReal ComplexOrder
open Complex ContinuousLinearMap UniformSpace CStarAlgebra Unitization

namespace OMA.S_mo_447358.Proof

section StatesAndGNS

lemma saRealPart_isSelfAdjoint {A : Type*} [NonUnitalCStarAlgebra A] (x : A) :
    IsSelfAdjoint ((2⁻¹ : ℝ) • (x + star x)) := by
  change star ((2⁻¹ : ℝ) • (x + star x)) = (2⁻¹ : ℝ) • (x + star x)
  rw [star_smul, star_trivial, star_add, star_star, add_comm]

/-- Real part of `x : A` as a self-adjoint element `(x + x⋆) / 2`. -/
noncomputable def saRealPart {A : Type*} [NonUnitalCStarAlgebra A] (x : A) : selfAdjoint A :=
  ⟨(2⁻¹ : ℝ) • (x + star x), saRealPart_isSelfAdjoint x⟩

/-- Imaginary part of `x : A` as a self-adjoint element `-i (x - x⋆) / 2`. -/
noncomputable def saImagPart {A : Type*} [NonUnitalCStarAlgebra A] (x : A) : selfAdjoint A :=
  ⟨(2⁻¹ : ℝ) • (-(I • (x - star x))), by
    change star ((2⁻¹ : ℝ) • (-(I • (x - star x)))) = (2⁻¹ : ℝ) • (-(I • (x - star x)))
    rw [star_smul, star_trivial, star_neg, star_smul, star_sub,
      star_star, Complex.star_def, Complex.conj_I]
    congr 1
    calc -( (-I) • (star x - x) )
        = I • (star x - x) := by rw [neg_smul, neg_neg]
      _ = -(I • (x - star x)) := by rw [← smul_neg, neg_sub]⟩

lemma coe_saRealPart_add_I_smul_saImagPart {A : Type*} [NonUnitalCStarAlgebra A] (x : A) :
    (saRealPart x : A) + I • (saImagPart x : A) = x := by
  simp only [saRealPart, saImagPart]
  calc (2⁻¹ : ℝ) • (x + star x) + I • ((2⁻¹ : ℝ) • (-(I • (x - star x))))
      = ((2⁻¹ : ℂ) • (x + star x)) + ((2⁻¹ : ℂ) • (-(I • (I • (x - star x))))) := by
        rw [smul_comm I (2⁻¹ : ℝ), ← Complex.coe_smul, ← Complex.coe_smul]
        simp [Complex.ofReal_inv]
    _ = (2⁻¹ : ℂ) • (x + star x) + (2⁻¹ : ℂ) • (x - star x) := by
        congr 2
        rw [smul_smul, I_mul_I, neg_one_smul, neg_neg]
    _ = (2⁻¹ : ℂ) • ((x + star x) + (x - star x)) := by rw [← smul_add]
    _ = (2⁻¹ : ℂ) • ((2 : ℂ) • x) := by
        congr 1
        calc x + star x + (x - star x) = (x + x) + (star x - star x) := by abel
          _ = (2 : ℂ) • x := by rw [sub_self, add_zero, ← two_smul ℂ x]
    _ = x := by rw [smul_smul]; norm_num

lemma saRealPart_add {A : Type*} [NonUnitalCStarAlgebra A] (x y : A) :
    saRealPart (x + y) = saRealPart x + saRealPart y := by
  ext
  simp only [saRealPart, AddSubgroup.coe_add, star_add, smul_add]
  abel

lemma saImagPart_add {A : Type*} [NonUnitalCStarAlgebra A] (x y : A) :
    saImagPart (x + y) = saImagPart x + saImagPart y := by
  ext
  change (2⁻¹ : ℝ) • (-(I • ((x + y) - star (x + y)))) =
    (2⁻¹ : ℝ) • (-(I • (x - star x))) + (2⁻¹ : ℝ) • (-(I • (y - star y)))
  have h : x + y - (star x + star y) = (x - star x) + (y - star y) := by abel
  rw [star_add, h, smul_add, neg_add, smul_add]

lemma saRealPart_smul_real {A : Type*} [NonUnitalCStarAlgebra A] (r : ℝ) (x : A) :
    saRealPart (r • x) = r • saRealPart x := by
  ext
  change (2⁻¹ : ℝ) • (r • x + star (r • x)) = r • ((2⁻¹ : ℝ) • (x + star x))
  rw [star_smul, star_trivial, smul_add, smul_add]
  simp_rw [smul_comm (2⁻¹ : ℝ) r]
  rw [← smul_add]

lemma saImagPart_smul_real {A : Type*} [NonUnitalCStarAlgebra A] (r : ℝ) (x : A) :
    saImagPart (r • x) = r • saImagPart x := by
  ext
  change (2⁻¹ : ℝ) • (-(I • (r • x - star (r • x)))) = r • ((2⁻¹ : ℝ) • (-(I • (x - star x))))
  rw [star_smul, star_trivial, ← smul_sub, smul_comm I r]
  simp only [smul_neg]
  rw [smul_comm (2⁻¹ : ℝ) r]

lemma saRealPart_I_smul {A : Type*} [NonUnitalCStarAlgebra A] (x : A) :
    saRealPart (I • x) = -saImagPart x := by
  ext
  change (2⁻¹ : ℝ) • (I • x + star (I • x)) = -((2⁻¹ : ℝ) • (-(I • (x - star x))))
  rw [star_smul, Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg, ← smul_sub,
    smul_neg, neg_neg]

lemma saImagPart_I_smul {A : Type*} [NonUnitalCStarAlgebra A] (x : A) :
    saImagPart (I • x) = saRealPart x := by
  ext
  change (2⁻¹ : ℝ) • (-(I • (I • x - star (I • x)))) = (2⁻¹ : ℝ) • (x + star x)
  rw [star_smul, Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add,
    smul_add, smul_smul, I_mul_I, neg_one_smul, smul_smul, I_mul_I, neg_one_smul,
    ← neg_add, neg_neg]

lemma saRealPart_of_nonneg {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {x : A} (hx : 0 ≤ x) : (saRealPart x : A) = x := by
  simp [saRealPart, hx.isSelfAdjoint.star_eq, ← two_smul ℝ, smul_smul]

lemma saImagPart_of_nonneg {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {x : A} (hx : 0 ≤ x) : saImagPart x = 0 := by
  ext
  simp [saImagPart, hx.isSelfAdjoint.star_eq]

/-- Bound on real spectrum implies norm bound for self-adjoint elements of a unital C*-algebra. -/
lemma norm_le_of_le_algebraMap_and_neg_le {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {y : A} (hy : IsSelfAdjoint y) {c : ℝ} (hc : 0 ≤ c)
    (hlo : -(algebraMap ℝ A c) ≤ y) (hhi : y ≤ algebraMap ℝ A c) :
    ‖y‖ ≤ c := by
  by_cases hnt : Nontrivial A
  · rw [← hy.toReal_spectralRadius_eq_norm]
    have hle : spectralRadius ℝ y ≤ (Real.toNNReal c : ENNReal) := by
      refine iSup₂_le fun r hr => ?_
      have hr1 : 0 ≤ algebraMap ℝ A c - y := sub_nonneg.mpr hhi
      have hr2 : 0 ≤ y + algebraMap ℝ A c := by
        simpa [sub_neg_eq_add] using sub_nonneg.mpr hlo
      have hrc : r ≤ c := by
        have hmem : c - r ∈ spectrum ℝ (algebraMap ℝ A c - y) := by
          rw [spectrum.mem_iff] at hr ⊢
          rw [map_sub]
          have heq : algebraMap ℝ A c - algebraMap ℝ A r - (algebraMap ℝ A c - y) =
              -(algebraMap ℝ A r - y) := by abel
          rw [heq]
          intro hu
          exact hr (by simpa using hu.neg)
        exact sub_nonneg.mp (spectrum_nonneg_of_nonneg hr1 hmem)
      have hcr : -c ≤ r := by
        have hmem : r + c ∈ spectrum ℝ (y + algebraMap ℝ A c) := by
          rw [spectrum.mem_iff] at hr ⊢
          rw [map_add, add_sub_add_right_eq_sub]
          exact hr
        linarith [spectrum_nonneg_of_nonneg hr2 hmem]
      rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal c hc]
      exact abs_le.mpr ⟨hcr, hrc⟩
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top hle).trans_eq (by simp [Real.coe_toNNReal c hc])
  · rw [not_nontrivial_iff_subsingleton] at hnt
    simpa [Subsingleton.elim y 0] using hc

/-- Complexify a positive bounded R-linear functional on `selfAdjoint A` to a positive
C-linear functional `A →ₚ[ℂ] ℂ`. -/
noncomputable def positiveOfSelfAdjoint {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (L : selfAdjoint A →L[ℝ] ℝ)
    (hL1 : L 1 = 1) (hLnorm : ‖L‖ ≤ 1) : A →ₚ[ℂ] ℂ :=
  have hLpos : ∀ x : selfAdjoint A, 0 ≤ (x : A) → 0 ≤ L x := fun x hx => by
    have hnorm : ‖(x : A)‖ ≤ ‖(x : A)‖ := le_rfl
    let t : ℝ := ‖(x : A)‖
    have ht0 : 0 ≤ t := norm_nonneg _
    let y : selfAdjoint A := x - (2⁻¹ * t) • (1 : selfAdjoint A)
    have hy_sa : IsSelfAdjoint (y : A) := y.2
    have hle_t : (x : A) ≤ algebraMap ℝ A t :=
      x.2.le_algebraMap_norm_self
    have hy_hi : (y : A) ≤ algebraMap ℝ A (2⁻¹ * t) := by
      change (x : A) - (2⁻¹ * t) • (1 : A) ≤ algebraMap ℝ A (2⁻¹ * t)
      rw [← Algebra.algebraMap_eq_smul_one, sub_le_iff_le_add]
      have h2t : algebraMap ℝ A t = algebraMap ℝ A (2⁻¹ * t) + algebraMap ℝ A (2⁻¹ * t) := by
        rw [← map_add]; congr 1; ring
      exact hle_t.trans_eq h2t
    have hy_lo : -(algebraMap ℝ A (2⁻¹ * t)) ≤ (y : A) := by
      change -(algebraMap ℝ A (2⁻¹ * t)) ≤ (x : A) - (2⁻¹ * t) • (1 : A)
      rw [← Algebra.algebraMap_eq_smul_one, neg_le_sub_iff_le_add']
      exact le_add_of_nonneg_right hx
    have hynorm : ‖y‖ ≤ 2⁻¹ * t := by
      change ‖(y : A)‖ ≤ 2⁻¹ * t
      exact norm_le_of_le_algebraMap_and_neg_le hy_sa (by positivity) hy_lo hy_hi
    have hLy : |L y| ≤ 2⁻¹ * t := by
      calc |L y| = ‖L y‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖L‖ * ‖y‖ := L.le_opNorm y
        _ ≤ 1 * (2⁻¹ * t) := mul_le_mul hLnorm hynorm (norm_nonneg _) zero_le_one
        _ = 2⁻¹ * t := one_mul _
    have hLval : L y = L x - 2⁻¹ * t := by
      simp [y, map_sub, map_smul, hL1]
    rw [hLval, abs_le] at hLy
    linarith [hLy.1]
  have hnonneg : ∀ x : A, 0 ≤ x → 0 ≤ (L (saRealPart x) : ℂ) + I * (L (saImagPart x) : ℂ) := by
    intro x hx
    have him : saImagPart x = 0 := saImagPart_of_nonneg hx
    simp only [him, map_zero, Complex.ofReal_zero, mul_zero, add_zero]
    rw [Complex.nonneg_iff]
    refine ⟨?_, by simp⟩
    simpa using hLpos (saRealPart x) (by simpa [saRealPart_of_nonneg hx] using hx)
  { toFun := fun x => (L (saRealPart x) : ℂ) + I * (L (saImagPart x) : ℂ)
    map_add' := fun x y => by
      simp only [saRealPart_add, saImagPart_add, map_add, Complex.ofReal_add]
      ring
    map_smul' := fun c x => by
      have hc : c = (c.re : ℂ) + (c.im : ℂ) * I := (Complex.re_add_im c).symm
      rw [hc]
      have h1 : (c.re : ℂ) • x = c.re • x := Complex.coe_smul c.re x
      have h2 : ((c.im : ℂ) * I) • x = c.im • (I • x) := by
        rw [mul_smul, Complex.coe_smul]
      rw [add_smul, h1, h2, saRealPart_add, saImagPart_add, saRealPart_smul_real,
        saImagPart_smul_real, saRealPart_smul_real, saImagPart_smul_real,
        saRealPart_I_smul, saImagPart_I_smul]
      simp only [map_add, map_smul, map_neg, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_neg, RingHom.id_apply]
      ring_nf
      rw [I_sq]
      ring
    monotone' := fun x y hxy => by
      have hpos := hnonneg (y - x) (sub_nonneg.mpr hxy)
      have hsub : (L (saRealPart (y - x)) : ℂ) + I * (L (saImagPart (y - x)) : ℂ) =
          ((L (saRealPart y) : ℂ) + I * (L (saImagPart y) : ℂ)) -
            ((L (saRealPart x) : ℂ) + I * (L (saImagPart x) : ℂ)) := by
        have hs1 : saRealPart (y - x) = saRealPart y - saRealPart x := by
          ext
          change (2⁻¹ : ℝ) • ((y - x) + star (y - x)) =
            (2⁻¹ : ℝ) • (y + star y) - (2⁻¹ : ℝ) • (x + star x)
          have h : (y - x) + (star y - star x) = (y + star y) - (x + star x) := by abel
          rw [star_sub, h, smul_sub]
        have hs2 : saImagPart (y - x) = saImagPart y - saImagPart x := by
          ext
          change (2⁻¹ : ℝ) • (-(I • ((y - x) - star (y - x)))) =
            (2⁻¹ : ℝ) • (-(I • (y - star y))) - (2⁻¹ : ℝ) • (-(I • (x - star x)))
          have h : (y - x) - (star y - star x) = (y - star y) - (x - star x) := by abel
          have h2 : -(I • ((y - star y) - (x - star x))) =
              -(I • (y - star y)) - -(I • (x - star x)) := by
            rw [smul_sub]; abel
          rw [star_sub, h, h2, smul_sub]
        simp only [hs1, hs2, map_sub, Complex.ofReal_sub]
        ring
      rw [hsub] at hpos
      exact sub_nonneg.mp hpos }

/-- Existence of a state on a unital C*-algebra attaining `‖a‖` on `0 ≤ a ≠ 0`. -/
lemma exists_state_norm_eq {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {a : A} (ha0 : 0 ≤ a) (hane : a ≠ 0) :
    ∃ (L : selfAdjoint A →L[ℝ] ℝ), L 1 = 1 ∧ ‖L‖ ≤ 1 ∧ L ⟨a, ha0.isSelfAdjoint⟩ = ‖a‖ := by
  have : Nontrivial A := ⟨⟨a, 0, hane⟩⟩
  have hnorm_mem : ‖a‖ ∈ spectrum ℝ a := by
    have hne : (spectrum ℝ a).Nonempty :=
      ContinuousFunctionalCalculus.spectrum_nonempty a ha0.isSelfAdjoint
    obtain ⟨r₀, hr₀, hmax⟩ := (spectrum.isCompact a).exists_isMaxOn hne continuous_abs.continuousOn
    have hrad : (spectralRadius ℝ a).toReal = ‖r₀‖ := by
      have hle : spectralRadius ℝ a ≤ ‖r₀‖₊ := by
        refine iSup₂_le fun r hr => ?_
        rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
        exact hmax hr
      have hge : (‖r₀‖₊ : ENNReal) ≤ spectralRadius ℝ a :=
        le_iSup₂ (f := fun r (_ : r ∈ spectrum ℝ a) => (‖r‖₊ : ℝ≥0∞)) r₀ hr₀
      rw [le_antisymm hle hge]
      rfl
    have habs : |r₀| = ‖a‖ := by
      rw [← Real.norm_eq_abs, ← hrad, ha0.isSelfAdjoint.toReal_spectralRadius_eq_norm]
    have hr0_nonneg : 0 ≤ r₀ := spectrum_nonneg_of_nonneg ha0 hr₀
    rwa [← habs, abs_of_nonneg hr0_nonneg]
  have hbound : ∀ c₁ c₂ : ℝ, |c₁ + c₂ * ‖a‖| ≤ ‖c₁ • (1 : A) + c₂ • a‖ := fun c₁ c₂ => by
    by_cases hc₂ : c₂ = 0
    · subst hc₂
      simp [norm_smul, Real.norm_eq_abs]
    · have hmem : c₁ + c₂ * ‖a‖ ∈ spectrum ℝ (c₁ • (1 : A) + c₂ • a) := by
        rw [spectrum.mem_iff, ← Algebra.algebraMap_eq_smul_one, map_add, map_mul]
        have heq : algebraMap ℝ A c₁ + algebraMap ℝ A c₂ * algebraMap ℝ A ‖a‖ -
            (algebraMap ℝ A c₁ + c₂ • a) = c₂ • (algebraMap ℝ A ‖a‖ - a) := by
          rw [← Algebra.smul_def, smul_sub]
          abel
        rw [heq]
        intro hu
        have hu' : IsUnit (algebraMap ℝ A ‖a‖ - a) := by
          have hinv : IsUnit (algebraMap ℝ A c₂⁻¹) :=
            (Ne.isUnit (inv_ne_zero hc₂)).map (algebraMap ℝ A)
          simpa [← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hc₂] using hinv.mul hu
        exact (spectrum.mem_iff.mp hnorm_mem) hu'
      rw [← Real.norm_eq_abs]
      exact spectrum.norm_le_norm_of_mem hmem
  let S : Submodule ℝ (selfAdjoint A) :=
    Submodule.span ℝ {(1 : selfAdjoint A), ⟨a, ha0.isSelfAdjoint⟩}
  have hex : ∀ x ∈ S, ∃! r : ℝ, ∃ c₁ c₂ : ℝ,
      (x : selfAdjoint A) = c₁ • 1 + c₂ • ⟨a, ha0.isSelfAdjoint⟩ ∧ r = c₁ + c₂ * ‖a‖ := by
    intro x hx
    rw [Submodule.mem_span_pair] at hx
    rcases hx with ⟨c₁, c₂, hceq⟩
    refine ⟨c₁ + c₂ * ‖a‖, ⟨c₁, c₂, hceq.symm, rfl⟩, ?_⟩
    rintro r' ⟨c₁', c₂', hceq', rfl⟩
    have hdiff : (c₁ - c₁') • (1 : A) + (c₂ - c₂') • a = 0 := by
      have hval := congrArg (fun z : selfAdjoint A => (z : A)) (hceq'.symm.trans hceq.symm)
      change c₁' • (1 : A) + c₂' • a = c₁ • (1 : A) + c₂ • a at hval
      calc (c₁ - c₁') • (1 : A) + (c₂ - c₂') • a
          = (c₁ • 1 + c₂ • a) - (c₁' • 1 + c₂' • a) := by
            simp only [sub_smul]; abel
        _ = 0 := sub_eq_zero.mpr hval.symm
    have h0 := hbound (c₁ - c₁') (c₂ - c₂')
    rw [hdiff, norm_zero, abs_nonpos_iff] at h0
    linarith
  let f₀Fun : S → ℝ := fun x => Classical.choose (hex x.1 x.2)
  have hf₀_spec : ∀ x : S, ∃ c₁ c₂ : ℝ,
      (x : selfAdjoint A) = c₁ • 1 + c₂ • ⟨a, ha0.isSelfAdjoint⟩ ∧
        f₀Fun x = c₁ + c₂ * ‖a‖ := fun x =>
    (Classical.choose_spec (hex x.1 x.2)).1
  have hf₀_uniq : ∀ (x : S) (c₁ c₂ : ℝ),
      (x : selfAdjoint A) = c₁ • 1 + c₂ • ⟨a, ha0.isSelfAdjoint⟩ →
        f₀Fun x = c₁ + c₂ * ‖a‖ := fun x c₁ c₂ hx =>
    ((Classical.choose_spec (hex x.1 x.2)).2 _ ⟨c₁, c₂, hx, rfl⟩).symm
  let L₀LM : S →ₗ[ℝ] ℝ :=
    { toFun := f₀Fun
      map_add' := fun x y => by
        obtain ⟨c₁, c₂, hx, hfx⟩ := hf₀_spec x
        obtain ⟨d₁, d₂, hy, hfy⟩ := hf₀_spec y
        have hxy : ((x + y : S) : selfAdjoint A) =
            (c₁ + d₁) • 1 + (c₂ + d₂) • ⟨a, ha0.isSelfAdjoint⟩ := by
          simp only [Submodule.coe_add, hx, hy, add_smul]
          abel
        rw [hf₀_uniq (x + y) (c₁ + d₁) (c₂ + d₂) hxy, hfx, hfy]
        ring
      map_smul' := fun r x => by
        obtain ⟨c₁, c₂, hx, hfx⟩ := hf₀_spec x
        have hrx : ((r • x : S) : selfAdjoint A) =
            (r * c₁) • 1 + (r * c₂) • ⟨a, ha0.isSelfAdjoint⟩ := by
          simp only [Submodule.coe_smul, hx, smul_add, smul_smul]
        rw [hf₀_uniq (r • x) (r * c₁) (r * c₂) hrx, RingHom.id_apply, smul_eq_mul, hfx]
        ring }
  let L₀ : StrongDual ℝ S :=
    L₀LM.mkContinuous 1 fun x => by
      obtain ⟨c₁, c₂, hx, hfx⟩ := hf₀_spec x
      have hxA : ((x : S) : A) = c₁ • (1 : A) + c₂ • a := by
        have := congrArg (fun z : selfAdjoint A => (z : A)) hx
        exact this
      change |f₀Fun x| ≤ 1 * ‖(x : selfAdjoint A)‖
      rw [one_mul, hfx]
      change |c₁ + c₂ * ‖a‖| ≤ ‖((x : S) : A)‖
      rw [hxA]
      exact hbound c₁ c₂
  obtain ⟨L, hL_ext, hL_norm⟩ := exists_extension_norm_eq S L₀
  have h1S : (1 : selfAdjoint A) ∈ S := Submodule.subset_span (Or.inl rfl)
  have haS : (⟨a, ha0.isSelfAdjoint⟩ : selfAdjoint A) ∈ S :=
    Submodule.subset_span (Or.inr (Set.mem_singleton _))
  refine ⟨L, ?_, hL_norm.trans_le (LinearMap.mkContinuous_norm_le _ zero_le_one _), ?_⟩
  · have hL0_1 : L₀ ⟨1, h1S⟩ = 1 := by
      change f₀Fun ⟨1, h1S⟩ = 1
      rw [hf₀_uniq ⟨1, h1S⟩ 1 0 (by simp)]
      ring
    simpa [hL_ext ⟨1, h1S⟩] using hL0_1
  · have hL0_a : L₀ ⟨⟨a, ha0.isSelfAdjoint⟩, haS⟩ = ‖a‖ := by
      change f₀Fun ⟨⟨a, ha0.isSelfAdjoint⟩, haS⟩ = ‖a‖
      rw [hf₀_uniq ⟨⟨a, ha0.isSelfAdjoint⟩, haS⟩ 0 1 (by simp)]
      ring
    simpa [hL_ext ⟨⟨a, ha0.isSelfAdjoint⟩, haS⟩] using hL0_a

/-- For any nonzero `a : A` in a non-unital C*-algebra, there exists a representation in `Type u`
on which `a` acts nonzero on some vector. -/
lemma exists_gns_vector_ne_zero {A : Type u} [NonUnitalCStarAlgebra A] {a : A} (ha : a ≠ 0) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H), π a ξ ≠ 0 := by
  have hsq : star (a : Unitization ℂ A) * (a : Unitization ℂ A) ≠ 0 := by
    intro h0
    have hnorm : ‖(a : Unitization ℂ A)‖ * ‖(a : Unitization ℂ A)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    rw [Unitization.norm_inr] at hnorm
    rcases mul_eq_zero.mp hnorm with h | h <;> exact ha (norm_eq_zero.mp h)
  obtain ⟨L, hL1, hLnorm, hLa⟩ :=
    exists_state_norm_eq (star_mul_self_nonneg (a : Unitization ℂ A)) hsq
  let f : Unitization ℂ A →ₚ[ℂ] ℂ := positiveOfSelfAdjoint L hL1 hLnorm
  let π₁ : Unitization ℂ A →⋆ₐ[ℂ] (f.GNS →L[ℂ] f.GNS) := f.gnsStarAlgHom
  let π : A →⋆ₙₐ[ℂ] (f.GNS →L[ℂ] f.GNS) :=
    π₁.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A)
  let ξ : f.GNS := (f.toPreGNS (1 : Unitization ℂ A) : f.GNS)
  refine ⟨f.GNS, inferInstance, inferInstance, inferInstance, π, ξ, ?_⟩
  intro hzero
  have hnorm_sq : ‖π a ξ‖ ^ 2 = ‖a‖ ^ 2 := by
    have h1 : π a ξ = ((f.toPreGNS (a : Unitization ℂ A) : f.PreGNS) : f.GNS) := by
      change (f.gnsNonUnitalStarAlgHom (a : Unitization ℂ A))
        ((f.toPreGNS 1 : f.PreGNS) : f.GNS) = _
      simp [PositiveLinearMap.gnsNonUnitalStarAlgHom,
        ContinuousLinearMap.completion_apply_coe, PositiveLinearMap.leftMulMapPreGNS]
    rw [h1, Completion.norm_coe]
    have hsq2 : (‖f.toPreGNS (a : Unitization ℂ A)‖ ^ 2 : ℂ) =
        f (star (a : Unitization ℂ A) * (a : Unitization ℂ A)) :=
      PositiveLinearMap.preGNS_norm_sq f _
    have hre := congrArg Complex.re hsq2
    have hfre : (f (star (a : Unitization ℂ A) * (a : Unitization ℂ A))).re =
        ‖star (a : Unitization ℂ A) * (a : Unitization ℂ A)‖ := by
      have him0 : saImagPart (star (a : Unitization ℂ A) * (a : Unitization ℂ A)) = 0 :=
        saImagPart_of_nonneg (star_mul_self_nonneg (a : Unitization ℂ A))
      have hsr : saRealPart (star (a : Unitization ℂ A) * (a : Unitization ℂ A)) =
          ⟨star (a : Unitization ℂ A) * (a : Unitization ℂ A),
            (star_mul_self_nonneg (a : Unitization ℂ A)).isSelfAdjoint⟩ :=
        Subtype.ext (saRealPart_of_nonneg (star_mul_self_nonneg (a : Unitization ℂ A)))
      change (↑(L (saRealPart (star (a : Unitization ℂ A) * (a : Unitization ℂ A)))) +
        I * ↑(L (saImagPart (star (a : Unitization ℂ A) * (a : Unitization ℂ A))))).re = _
      rw [him0, hsr, map_zero, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_re, hLa]
    norm_cast at hre
    rw [Unitization.inr_mul, Unitization.inr_star] at hre
    rw [hre, hfre, CStarRing.norm_star_mul_self, Unitization.norm_inr, sq]
  rw [hzero, norm_zero, zero_pow two_ne_zero] at hnorm_sq
  exact ha (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq.symm))

/-- Faithfulness of `minSeminorm`: `minSeminorm u = 0 → u = 0`. -/
lemma eq_zero_of_minSeminorm_eq_zero {A B : Type u}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] {u : A ⊗[ℂ] B}
    (hu : minSeminorm u = 0) : u = 0 := by
  -- Express any `v : A ⊗[ℂ] B` as a finite sum `∑ i : Fin m, a i ⊗ₜ e i` with `e` linearly independent.
  have hexp : ∀ v : A ⊗[ℂ] B, ∃ (m : ℕ) (a : Fin m → A) (e : Fin m → B),
      LinearIndependent ℂ e ∧ v = ∑ i : Fin m, a i ⊗ₜ[ℂ] e i := fun v => by
    induction v using TensorProduct.induction_on with
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, linearIndependent_empty_type, by simp⟩
    | tmul x y =>
      by_cases hy : y = 0
      · subst hy; exact ⟨0, Fin.elim0, Fin.elim0, linearIndependent_empty_type, by simp⟩
      · exact ⟨1, fun _ => x, fun _ => y, linearIndependent_unique_iff.mpr hy, by simp⟩
    | add x y hx hy =>
      rcases hx with ⟨m₁, a₁, e₁, _, rfl⟩
      rcases hy with ⟨m₂, a₂, e₂, _, rfl⟩
      let S : Submodule ℂ B := Submodule.span ℂ (Set.range e₁ ∪ Set.range e₂)
      have hfin : FiniteDimensional ℂ S :=
        FiniteDimensional.span_of_finite ℂ (Set.Finite.union (Set.finite_range e₁) (Set.finite_range e₂))
      let bas := Module.Basis.ofVectorSpace ℂ S
      let m := Fintype.card (Module.Basis.ofVectorSpaceIndex ℂ S)
      let ebas : Module.Basis (Fin m) ℂ S := bas.reindex (Fintype.equivFin _)
      let e : Fin m → B := fun k => (ebas k : B)
      have he : LinearIndependent ℂ e :=
        (ebas.linearIndependent).map' S.subtype (Submodule.ker_subtype S)
      have hmem₁ : ∀ i, e₁ i ∈ S := fun i => Submodule.subset_span (Or.inl ⟨i, rfl⟩)
      have hmem₂ : ∀ j, e₂ j ∈ S := fun j => Submodule.subset_span (Or.inr ⟨j, rfl⟩)
      let c₁ : Fin m₁ → Fin m → ℂ := fun i k => (ebas.coord k) ⟨e₁ i, hmem₁ i⟩
      let c₂ : Fin m₂ → Fin m → ℂ := fun j k => (ebas.coord k) ⟨e₂ j, hmem₂ j⟩
      have he₁ : ∀ i, e₁ i = ∑ k : Fin m, c₁ i k • e k := fun i => by
        calc e₁ i = ((⟨e₁ i, hmem₁ i⟩ : S) : B) := rfl
          _ = ((∑ k : Fin m, (ebas.repr ⟨e₁ i, hmem₁ i⟩) k • ebas k : S) : B) :=
              congrArg Subtype.val (ebas.sum_repr ⟨e₁ i, hmem₁ i⟩).symm
          _ = ∑ k : Fin m, c₁ i k • e k := by
              rw [AddSubmonoidClass.coe_finset_sum]
              rfl
      have he₂ : ∀ j, e₂ j = ∑ k : Fin m, c₂ j k • e k := fun j => by
        calc e₂ j = ((⟨e₂ j, hmem₂ j⟩ : S) : B) := rfl
          _ = ((∑ k : Fin m, (ebas.repr ⟨e₂ j, hmem₂ j⟩) k • ebas k : S) : B) :=
              congrArg Subtype.val (ebas.sum_repr ⟨e₂ j, hmem₂ j⟩).symm
          _ = ∑ k : Fin m, c₂ j k • e k := by
              rw [AddSubmonoidClass.coe_finset_sum]
              rfl
      refine ⟨m, fun k => (∑ i, c₁ i k • a₁ i) + (∑ j, c₂ j k • a₂ j), e, he, ?_⟩
      simp_rw [TensorProduct.add_tmul, TensorProduct.sum_tmul, TensorProduct.smul_tmul,
        Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      conv_rhs => arg 1; arg 2; ext i; rw [← TensorProduct.tmul_sum, ← he₁ i]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      conv_rhs => arg 2; arg 2; ext j; rw [← TensorProduct.tmul_sum, ← he₂ j]
  by_contra hune
  rcases hexp u with ⟨m, a, e, he, rfl⟩
  have hne_idx : ∃ i₀ : Fin m, a i₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hune
    simp [h0]
  rcases hne_idx with ⟨i₀, ha₀⟩
  obtain ⟨H, _, _, _, πA, ξ, hAξ⟩ := exists_gns_vector_ne_zero ha₀
  let w : Fin m → H := fun i => πA (a i) ξ
  let bstar : B := ∑ i : Fin m, ⟪w i₀, w i⟫_ℂ • e i
  have hbstar : bstar ≠ 0 := by
    intro hb0
    have hcoeff := (linearIndependent_iff'.mp he) Finset.univ (fun i => ⟪w i₀, w i⟫_ℂ) hb0 i₀
      (Finset.mem_univ i₀)
    have hnorm0 : w i₀ = 0 := by
      have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (w i₀)
      rw [hcoeff] at h1
      exact norm_eq_zero.mp (Complex.ofReal_eq_zero.mp (sq_eq_zero_iff.mp h1.symm))
    exact hAξ hnorm0
  obtain ⟨K, _, _, _, πB, η, hBη⟩ := exists_gns_vector_ne_zero hbstar
  have hpos : 0 < ‖tensorRep πA πB (∑ i : Fin m, a i ⊗ₜ[ℂ] e i)‖ := by
    by_contra hle
    push Not at hle
    have hnorm0 : ‖tensorRep πA πB (∑ i : Fin m, a i ⊗ₜ[ℂ] e i)‖ = 0 :=
      le_antisymm hle (ContinuousLinearMap.opNorm_nonneg _)
    have h0 : tensorRep πA πB (∑ i : Fin m, a i ⊗ₜ[ℂ] e i) = 0 :=
      norm_eq_zero (a := tensorRep πA πB (∑ i : Fin m, a i ⊗ₜ[ℂ] e i)) |>.mp hnorm0
    have happ := congrArg (fun T =>
      ⟪(((w i₀) ⊗ₜ[ℂ] (πB bstar η) : H ⊗[ℂ] K) : HilbertTensor H K),
        T (((ξ ⊗ₜ[ℂ] η : H ⊗[ℂ] K) : HilbertTensor H K))⟫_ℂ) h0
    simp only [zero_apply, inner_zero_right, map_sum] at happ
    have hterm : ∀ i : Fin m,
        ((tensorRep πA πB) (a i ⊗ₜ[ℂ] e i)) (((ξ ⊗ₜ[ℂ] η : H ⊗[ℂ] K) : HilbertTensor H K)) =
          (((w i) ⊗ₜ[ℂ] (πB (e i) η) : H ⊗[ℂ] K) : HilbertTensor H K) := fun i => by
      have hrep : (tensorRep πA πB) (a i ⊗ₜ[ℂ] e i) = tensorOp (πA (a i)) (πB (e i)) := by
        change tensorRepLM πA πB (a i ⊗ₜ[ℂ] e i) = tensorOp (πA (a i)) (πB (e i))
        exact TensorProduct.lift.tmul _ _
      rw [hrep]
      dsimp only [tensorOp]
      rw [ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul]
    simp only [sum_apply, hterm, inner_sum, Completion.inner_coe] at happ
    have hcalc : ∑ i : Fin m, ⟪w i₀ ⊗ₜ[ℂ] πB bstar η, w i ⊗ₜ[ℂ] πB (e i) η⟫_ℂ =
        ((‖πB bstar η‖ : ℂ) ^ 2) := by
      simp only [TensorProduct.inner_tmul]
      calc ∑ i : Fin m, ⟪w i₀, w i⟫_ℂ * ⟪πB bstar η, πB (e i) η⟫_ℂ
          = ∑ i : Fin m, ⟪πB bstar η, ⟪w i₀, w i⟫_ℂ • πB (e i) η⟫_ℂ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [inner_smul_right]
        _ = ⟪πB bstar η, ∑ i : Fin m, ⟪w i₀, w i⟫_ℂ • πB (e i) η⟫_ℂ := by
            rw [inner_sum]
        _ = ⟪πB bstar η, πB bstar η⟫_ℂ := by
            congr 1
            simp [bstar, map_sum, map_smul]
        _ = (‖πB bstar η‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
    rw [hcalc] at happ
    have hre := congrArg Complex.re happ
    norm_cast at hre
    exact hBη (norm_eq_zero.mp (sq_eq_zero_iff.mp hre))
  have hle_min : ‖tensorRep πA πB (∑ i : Fin m, a i ⊗ₜ[ℂ] e i)‖ ≤
      minSeminorm (∑ i : Fin m, a i ⊗ₜ[ℂ] e i) :=
    MinSeminormed.norm_tensorRep_le πA πB
  linarith

end StatesAndGNS

section CStarSeminormCompletion

/-- Bundled C*-seminorm on `A ⊗[ℂ] B`. -/
structure CStarSeminormData (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] where
  N : Seminorm ℂ (A ⊗[ℂ] B)
  hN : IsCStarSeminorm N

/-- Type wrapper equipping `A ⊗[ℂ] B` with the seminorm from `CStarSeminormData`. -/
def SeminormTensor {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (_ : CStarSeminormData A B) := A ⊗[ℂ] B

section SeminormTensorInst

variable {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
variable (D : CStarSeminormData A B)

instance : NonUnitalRing (SeminormTensor D) := inferInstanceAs (NonUnitalRing (A ⊗[ℂ] B))
instance : StarRing (SeminormTensor D) := inferInstanceAs (StarRing (A ⊗[ℂ] B))
instance : Module ℂ (SeminormTensor D) := inferInstanceAs (Module ℂ (A ⊗[ℂ] B))
instance : IsScalarTower ℂ (SeminormTensor D) (SeminormTensor D) :=
  inferInstanceAs (IsScalarTower ℂ (A ⊗[ℂ] B) (A ⊗[ℂ] B))
instance : SMulCommClass ℂ (SeminormTensor D) (SeminormTensor D) :=
  inferInstanceAs (SMulCommClass ℂ (A ⊗[ℂ] B) (A ⊗[ℂ] B))
instance : StarModule ℂ (SeminormTensor D) := inferInstanceAs (StarModule ℂ (A ⊗[ℂ] B))

noncomputable instance : SeminormedAddCommGroup (SeminormTensor D) :=
  AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := fun x => D.N (x : A ⊗[ℂ] B)
      map_zero' := map_zero D.N
      add_le' := fun x y => D.N.add_le' x y
      neg' := fun x => D.N.neg' x }

noncomputable instance : NonUnitalSeminormedRing (SeminormTensor D) where
  __ := (inferInstance : SeminormedAddCommGroup (SeminormTensor D))
  __ := (inferInstance : NonUnitalRing (SeminormTensor D))
  norm_mul_le x y := D.hN.mul_le x y

noncomputable instance : NormedSpace ℂ (SeminormTensor D) where
  norm_smul_le c x := (map_smul_eq_mul D.N c x).le

end SeminormTensorInst

/-- Separation quotient of `A ⊗[ℂ] B` by the kernel of `D.N`. -/
abbrev PreTensorN {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) :=
  SeparationQuotient (SeminormTensor D)

section PreTensorNInst

variable {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
variable {D : CStarSeminormData A B}

noncomputable instance : Star (PreTensorN D) where
  star := SeparationQuotient.lift
    (fun x : SeminormTensor D => (SeparationQuotient.mk (star x) : PreTensorN D))
    fun x₁ x₂ hx => SeparationQuotient.mk_eq_mk.mpr <| by
      rw [Metric.inseparable_iff, dist_eq_norm] at hx ⊢
      let x₁' : A ⊗[ℂ] B := x₁
      let x₂' : A ⊗[ℂ] B := x₂
      change D.N (star x₁' - star x₂') = 0
      rw [← star_sub, D.hN.star_eq]
      exact hx

noncomputable instance : StarRing (PreTensorN D) where
  star_involutive q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    have hs1 : star (SeparationQuotient.mk x) = SeparationQuotient.mk (star x) :=
      SeparationQuotient.lift_mk _ x
    have hs2 : star (SeparationQuotient.mk (star x)) = SeparationQuotient.mk (star (star x)) :=
      SeparationQuotient.lift_mk _ (star x)
    rw [hs1, hs2, star_star]
  star_mul q₁ q₂ := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q₁
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q₂
    have hm1 : SeparationQuotient.mk x * SeparationQuotient.mk y =
        SeparationQuotient.mk (x * y) := (SeparationQuotient.mk_mul x y).symm
    have hs1 : star (SeparationQuotient.mk (x * y)) = SeparationQuotient.mk (star (x * y)) :=
      SeparationQuotient.lift_mk _ (x * y)
    have hsx : star (SeparationQuotient.mk x) = SeparationQuotient.mk (star x) :=
      SeparationQuotient.lift_mk _ x
    have hsy : star (SeparationQuotient.mk y) = SeparationQuotient.mk (star y) :=
      SeparationQuotient.lift_mk _ y
    have hm2 : SeparationQuotient.mk (star y) * SeparationQuotient.mk (star x) =
        SeparationQuotient.mk (star y * star x) := (SeparationQuotient.mk_mul _ _).symm
    rw [hm1, hs1, hsx, hsy, hm2, star_mul]
  star_add q₁ q₂ := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q₁
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q₂
    have ha1 : SeparationQuotient.mk x + SeparationQuotient.mk y =
        SeparationQuotient.mk (x + y) := (SeparationQuotient.mk_add x y).symm
    have hs1 : star (SeparationQuotient.mk (x + y)) = SeparationQuotient.mk (star (x + y)) :=
      SeparationQuotient.lift_mk _ (x + y)
    have hsx : star (SeparationQuotient.mk x) = SeparationQuotient.mk (star x) :=
      SeparationQuotient.lift_mk _ x
    have hsy : star (SeparationQuotient.mk y) = SeparationQuotient.mk (star y) :=
      SeparationQuotient.lift_mk _ y
    have ha2 : SeparationQuotient.mk (star x) + SeparationQuotient.mk (star y) =
        SeparationQuotient.mk (star x + star y) := (SeparationQuotient.mk_add (star x) (star y)).symm
    rw [ha1, hs1, hsx, hsy, ha2, star_add]

noncomputable instance : StarModule ℂ (PreTensorN D) where
  star_smul c q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    have hsm : c • SeparationQuotient.mk x = SeparationQuotient.mk (c • x) :=
      (SeparationQuotient.mk_smul c x).symm
    have hs1 : star (SeparationQuotient.mk (c • x)) = SeparationQuotient.mk (star (c • x)) :=
      SeparationQuotient.lift_mk _ (c • x)
    have hsx : star (SeparationQuotient.mk x) = SeparationQuotient.mk (star x) :=
      SeparationQuotient.lift_mk _ x
    have hsm2 : star c • SeparationQuotient.mk (star x) =
        SeparationQuotient.mk (star c • star x) := (SeparationQuotient.mk_smul (star c) (star x)).symm
    rw [hsm, hs1, hsx, hsm2, star_smul]

noncomputable instance : IsScalarTower ℂ (PreTensorN D) (PreTensorN D) where
  smul_assoc c q₁ q₂ := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q₁
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q₂
    have hsm : c • SeparationQuotient.mk x = SeparationQuotient.mk (c • x) :=
      (SeparationQuotient.mk_smul c x).symm
    have hm1 : SeparationQuotient.mk (c • x) * SeparationQuotient.mk y =
        SeparationQuotient.mk ((c • x) * y) := (SeparationQuotient.mk_mul _ _).symm
    have hm2 : SeparationQuotient.mk x * SeparationQuotient.mk y =
        SeparationQuotient.mk (x * y) := (SeparationQuotient.mk_mul _ _).symm
    have hsm2 : c • SeparationQuotient.mk (x * y) = SeparationQuotient.mk (c • (x * y)) :=
      (SeparationQuotient.mk_smul c (x * y)).symm
    change (c • SeparationQuotient.mk x) * SeparationQuotient.mk y =
      c • (SeparationQuotient.mk x * SeparationQuotient.mk y)
    rw [hsm, hm1, hm2, hsm2, smul_mul_assoc]

noncomputable instance : SMulCommClass ℂ (PreTensorN D) (PreTensorN D) where
  smul_comm c q₁ q₂ := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q₁
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q₂
    have hsm : c • SeparationQuotient.mk y = SeparationQuotient.mk (c • y) :=
      (SeparationQuotient.mk_smul c y).symm
    have hm1 : SeparationQuotient.mk x * SeparationQuotient.mk (c • y) =
        SeparationQuotient.mk (x * (c • y)) := (SeparationQuotient.mk_mul _ _).symm
    have hm2 : SeparationQuotient.mk x * SeparationQuotient.mk y =
        SeparationQuotient.mk (x * y) := (SeparationQuotient.mk_mul _ _).symm
    have hsm2 : c • SeparationQuotient.mk (x * y) = SeparationQuotient.mk (c • (x * y)) :=
      (SeparationQuotient.mk_smul c (x * y)).symm
    change c • (SeparationQuotient.mk x * SeparationQuotient.mk y) =
      SeparationQuotient.mk x * (c • SeparationQuotient.mk y)
    rw [hm2, hsm2, hsm, hm1, mul_smul_comm]

noncomputable instance : CStarRing (PreTensorN D) where
  norm_mul_self_le q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    have hs : star (SeparationQuotient.mk x) = SeparationQuotient.mk (star x) :=
      SeparationQuotient.lift_mk _ x
    have hm : SeparationQuotient.mk (star x) * SeparationQuotient.mk x =
        SeparationQuotient.mk (star x * x) := (SeparationQuotient.mk_mul _ _).symm
    rw [hs, hm, SeparationQuotient.norm_mk, SeparationQuotient.norm_mk]
    let x' : A ⊗[ℂ] B := x
    change D.N x' * D.N x' ≤ D.N (star x' * x')
    rw [← sq, D.hN.star_mul_self x']

end PreTensorNInst

/-- C*-algebra completion of `A ⊗[ℂ] B` with respect to a C*-seminorm `D.N`. -/
abbrev TensorN {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) :=
  UniformSpace.Completion (PreTensorN D)

section TensorNInst

variable {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
variable {D : CStarSeminormData A B}

open IsDenseInducing

private noncomputable def mulHomPreN :
    PreTensorN D →+ PreTensorN D →+ TensorN D :=
  (AddMonoidHom.mul : PreTensorN D →+ PreTensorN D →+ PreTensorN D).compr₂
    Completion.toCompl

noncomputable instance : Mul (TensorN D) where
  mul := Function.curry <|
    ((Completion.isDenseInducing_toCompl (PreTensorN D)).prodMap
      (Completion.isDenseInducing_toCompl (PreTensorN D))).extend
      (fun p => mulHomPreN p.1 p.2)

instance : ContinuousMul (TensorN D) where
  continuous_mul := by
    have hcont : Continuous fun p : PreTensorN D × PreTensorN D =>
        mulHomPreN p.1 p.2 :=
      (Completion.continuous_coe _).comp continuous_mul
    exact (Completion.isDenseInducing_toCompl (PreTensorN D)).extend_Z_bilin
      (Completion.isDenseInducing_toCompl (PreTensorN D)) hcont

noncomputable instance : Star (TensorN D) where
  star := Completion.map star

instance : ContinuousStar (TensorN D) where
  continuous_star := Completion.continuous_map

private lemma coe_mul_tensorN (x y : PreTensorN D) :
    ((x * y : PreTensorN D) : TensorN D) = (x : TensorN D) * (y : TensorN D) := by
  have hcont : Continuous fun p : PreTensorN D × PreTensorN D =>
      mulHomPreN p.1 p.2 :=
    (Completion.continuous_coe _).comp continuous_mul
  change (mulHomPreN x y : TensorN D) =
    ((Completion.isDenseInducing_toCompl (PreTensorN D)).prodMap
      (Completion.isDenseInducing_toCompl (PreTensorN D))).extend
      (fun p => mulHomPreN p.1 p.2) (x, y)
  exact (((Completion.isDenseInducing_toCompl (PreTensorN D)).prodMap
    (Completion.isDenseInducing_toCompl (PreTensorN D))).extend_eq hcont (x, y)).symm

private lemma coe_star_tensorN (x : PreTensorN D) :
    ((star x : PreTensorN D) : TensorN D) = star (x : TensorN D) :=
  (Completion.map_coe (star_isometry (E := PreTensorN D)).uniformContinuous x).symm

noncomputable instance : NonUnitalNormedRing (TensorN D) where
  __ := (inferInstance : NormedAddCommGroup (TensorN D))
  __ := (inferInstance : Mul (TensorN D))
  zero_mul a :=
    Completion.induction_on a (isClosed_eq (continuous_const.mul continuous_id) continuous_const)
      fun x => by rw [← Completion.coe_zero, ← coe_mul_tensorN, zero_mul]
  mul_zero a :=
    Completion.induction_on a (isClosed_eq (continuous_id.mul continuous_const) continuous_const)
      fun x => by rw [← Completion.coe_zero, ← coe_mul_tensorN, mul_zero]
  mul_assoc a b c :=
    Completion.induction_on₃ a b c
      (isClosed_eq
        ((continuous_fst.mul (continuous_fst.comp continuous_snd)).mul (continuous_snd.comp continuous_snd))
        (continuous_fst.mul ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd))))
      fun x y z => by rw [← coe_mul_tensorN, ← coe_mul_tensorN, ← coe_mul_tensorN, ← coe_mul_tensorN, mul_assoc]
  left_distrib a b c :=
    Completion.induction_on₃ a b c
      (isClosed_eq
        (continuous_fst.mul ((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd)))
        ((continuous_fst.mul (continuous_fst.comp continuous_snd)).add
          (continuous_fst.mul (continuous_snd.comp continuous_snd))))
      fun x y z => by
        rw [← Completion.coe_add, ← coe_mul_tensorN, ← coe_mul_tensorN, ← coe_mul_tensorN,
          ← Completion.coe_add, left_distrib]
  right_distrib a b c :=
    Completion.induction_on₃ a b c
      (isClosed_eq
        ((continuous_fst.add (continuous_fst.comp continuous_snd)).mul (continuous_snd.comp continuous_snd))
        ((continuous_fst.mul (continuous_snd.comp continuous_snd)).add
          ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd))))
      fun x y z => by
        rw [← Completion.coe_add, ← coe_mul_tensorN, ← coe_mul_tensorN, ← coe_mul_tensorN,
          ← Completion.coe_add, right_distrib]
  norm_mul_le a b :=
    Completion.induction_on₂ a b
      (isClosed_le (continuous_norm.comp continuous_mul)
        ((continuous_norm.comp continuous_fst).mul (continuous_norm.comp continuous_snd)))
      fun x y => by simpa only [← coe_mul_tensorN, Completion.norm_coe] using norm_mul_le x y

noncomputable instance : StarRing (TensorN D) where
  star_involutive a :=
    Completion.induction_on a (isClosed_eq (continuous_star.comp continuous_star) continuous_id)
      fun x => by rw [← coe_star_tensorN, ← coe_star_tensorN, star_star]
  star_mul a b :=
    Completion.induction_on₂ a b
      (isClosed_eq (continuous_star.comp continuous_mul)
        ((continuous_star.comp continuous_snd).mul (continuous_star.comp continuous_fst)))
      fun x y => by
        rw [← coe_mul_tensorN, ← coe_star_tensorN, ← coe_star_tensorN, ← coe_star_tensorN,
          ← coe_mul_tensorN, star_mul]
  star_add a b :=
    Completion.induction_on₂ a b
      (isClosed_eq (continuous_star.comp continuous_add)
        ((continuous_star.comp continuous_fst).add (continuous_star.comp continuous_snd)))
      fun x y => by
        rw [← Completion.coe_add, ← coe_star_tensorN, ← coe_star_tensorN, ← coe_star_tensorN,
          ← Completion.coe_add, star_add]

noncomputable instance : IsScalarTower ℂ (TensorN D) (TensorN D) where
  smul_assoc c a b :=
    Completion.induction_on₂ a b
      (isClosed_eq
        (Continuous.mul ((continuous_const_smul c).comp continuous_fst) continuous_snd)
        ((continuous_const_smul c).comp continuous_mul))
      fun x y => by
        change (c • (x : TensorN D)) * (y : TensorN D) =
          c • ((x : TensorN D) * (y : TensorN D))
        rw [← Completion.coe_smul, ← coe_mul_tensorN, ← coe_mul_tensorN, ← Completion.coe_smul,
          smul_mul_assoc]

noncomputable instance : SMulCommClass ℂ (TensorN D) (TensorN D) where
  smul_comm c a b :=
    Completion.induction_on₂ a b
      (isClosed_eq
        ((continuous_const_smul c).comp continuous_mul)
        (Continuous.mul continuous_fst ((continuous_const_smul c).comp continuous_snd)))
      fun x y => by
        change c • ((x : TensorN D) * (y : TensorN D)) =
          (x : TensorN D) * (c • (y : TensorN D))
        rw [← Completion.coe_smul, ← coe_mul_tensorN, ← coe_mul_tensorN, ← Completion.coe_smul,
          mul_smul_comm]

noncomputable instance : StarModule ℂ (TensorN D) where
  star_smul c a :=
    Completion.induction_on a
      (isClosed_eq (continuous_star.comp (continuous_const_smul c))
        ((continuous_const_smul (star c)).comp continuous_star))
      fun x => by
        rw [← Completion.coe_smul, ← coe_star_tensorN, ← coe_star_tensorN, ← Completion.coe_smul,
          star_smul]

noncomputable instance : CStarRing (TensorN D) where
  norm_mul_self_le a :=
    Completion.induction_on a
      (isClosed_le ((continuous_norm.comp continuous_id).mul (continuous_norm.comp continuous_id))
        (continuous_norm.comp (continuous_star.mul continuous_id)))
      fun x => by
        simpa only [← coe_star_tensorN, ← coe_mul_tensorN, Completion.norm_coe] using
          CStarRing.norm_mul_self_le x

noncomputable instance : NonUnitalCStarAlgebra (TensorN D) where

/-- Canonical *-homomorphism `(A ⊗[ℂ] B) →⋆ₙₐ[ℂ] TensorN D`. -/
noncomputable def toTensorN (D : CStarSeminormData A B) : (A ⊗[ℂ] B) →⋆ₙₐ[ℂ] TensorN D where
  toFun u := ((SeparationQuotient.mk (u : SeminormTensor D) : PreTensorN D) : TensorN D)
  map_zero' := by
    have h0 : (SeparationQuotient.mk (0 : SeminormTensor D) : PreTensorN D) = 0 :=
      SeparationQuotient.mk_zero
    change ((SeparationQuotient.mk (0 : SeminormTensor D) : PreTensorN D) : TensorN D) = 0
    rw [h0, Completion.coe_zero]
  map_add' x y := by
    let x' : SeminormTensor D := x
    let y' : SeminormTensor D := y
    have ha : (SeparationQuotient.mk (x' + y') : PreTensorN D) =
        (SeparationQuotient.mk x' : PreTensorN D) +
          (SeparationQuotient.mk y' : PreTensorN D) :=
      SeparationQuotient.mk_add x' y'
    change ((SeparationQuotient.mk (x' + y') : PreTensorN D) : TensorN D) =
      ((SeparationQuotient.mk x' : PreTensorN D) : TensorN D) +
        ((SeparationQuotient.mk y' : PreTensorN D) : TensorN D)
    rw [ha, Completion.coe_add]
  map_mul' x y := by
    let x' : SeminormTensor D := x
    let y' : SeminormTensor D := y
    have hm : (SeparationQuotient.mk (x' * y') : PreTensorN D) =
        (SeparationQuotient.mk x' : PreTensorN D) *
          (SeparationQuotient.mk y' : PreTensorN D) :=
      SeparationQuotient.mk_mul x' y'
    change ((SeparationQuotient.mk (x' * y') : PreTensorN D) : TensorN D) =
      ((SeparationQuotient.mk x' : PreTensorN D) : TensorN D) *
        ((SeparationQuotient.mk y' : PreTensorN D) : TensorN D)
    rw [hm, coe_mul_tensorN]
  map_smul' c x := by
    let x' : SeminormTensor D := x
    have hs : (SeparationQuotient.mk (c • x') : PreTensorN D) =
        c • (SeparationQuotient.mk x' : PreTensorN D) :=
      SeparationQuotient.mk_smul c x'
    change ((SeparationQuotient.mk (c • x') : PreTensorN D) : TensorN D) =
      c • ((SeparationQuotient.mk x' : PreTensorN D) : TensorN D)
    rw [hs, Completion.coe_smul]
  map_star' x := by
    let x' : SeminormTensor D := x
    have hst : (SeparationQuotient.mk (star x') : PreTensorN D) =
        star (SeparationQuotient.mk x' : PreTensorN D) :=
      (SeparationQuotient.lift_mk
        (f := fun w : SeminormTensor D => (SeparationQuotient.mk (star w) : PreTensorN D))
        _ x').symm
    change ((SeparationQuotient.mk (star x') : PreTensorN D) : TensorN D) =
      star ((SeparationQuotient.mk x' : PreTensorN D) : TensorN D)
    rw [hst, coe_star_tensorN]

lemma norm_toTensorN (D : CStarSeminormData A B) (u : A ⊗[ℂ] B) :
    ‖toTensorN D u‖ = D.N u := by
  let u' : SeminormTensor D := u
  change ‖((SeparationQuotient.mk u' : PreTensorN D) : TensorN D)‖ = D.N u
  rw [Completion.norm_coe, SeparationQuotient.norm_mk]
  rfl

end TensorNInst

private lemma cfcₙ_sqrt_mul_sqrt {R : Type*} [NonUnitalCStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] {x : R} (hx : 0 ≤ x) :
    cfcₙ Real.sqrt x * cfcₙ Real.sqrt x = x := by
  have hcont : ContinuousOn Real.sqrt (quasispectrum ℝ x) :=
    Real.continuous_sqrt.continuousOn
  have hmul := cfcₙ_mul (f := Real.sqrt) (g := Real.sqrt) (a := x)
  rw [← hmul]
  calc cfcₙ (fun t => Real.sqrt t * Real.sqrt t) x
      = cfcₙ (fun t => t) x := by
        refine cfcₙ_congr fun t ht => ?_
        have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg x hx t ht
        exact Real.mul_self_sqrt ht0
    _ = x := cfcₙ_id' ℝ x

private lemma linear_bound_left_of_cstarSeminorm {A B : Type u}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) (b : B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : A, D.N (a ⊗ₜ[ℂ] b) ≤ C * ‖a‖ := by
  letI := CStarAlgebra.spectralOrder A
  haveI := CStarAlgebra.spectralOrderedRing A
  letI := CStarAlgebra.spectralOrder B
  haveI := CStarAlgebra.spectralOrderedRing B
  letI := CStarAlgebra.spectralOrder (TensorN D)
  haveI := CStarAlgebra.spectralOrderedRing (TensorN D)
  letI := CStarAlgebra.spectralOrder (TensorN D)⁺¹
  haveI := CStarAlgebra.spectralOrderedRing (TensorN D)⁺¹
  have hpos_bound : ∀ b₀ : B, 0 ≤ b₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : { L : selfAdjoint (TensorN D)⁺¹ →L[ℝ] ℝ // L 1 = 1 ∧ ‖L‖ ≤ 1 })
        (a : A), ‖(positiveOfSelfAdjoint L.1 L.2.1 L.2.2)
          ((toTensorN D (a ⊗ₜ[ℂ] b₀) : (TensorN D)⁺¹))‖ ≤ C * ‖a‖ := by
    intro b₀ hb₀
    let sb₀ : B := cfcₙ Real.sqrt b₀
    have hsb₀_sa : IsSelfAdjoint sb₀ := IsSelfAdjoint.cfcₙ
    have hsb₀_sq : star sb₀ * sb₀ = b₀ := by
      rw [hsb₀_sa.star_eq]
      exact cfcₙ_sqrt_mul_sqrt hb₀
    let StateData := { L : selfAdjoint (TensorN D)⁺¹ →L[ℝ] ℝ // L 1 = 1 ∧ ‖L‖ ≤ 1 }
    let g : StateData → (A →L[ℂ] ℂ) := fun L =>
      let f : (TensorN D)⁺¹ →ₚ[ℂ] ℂ := positiveOfSelfAdjoint L.1 L.2.1 L.2.2
      let F : A →ₚ[ℂ] ℂ :=
        { toFun := fun a => f ((toTensorN D (a ⊗ₜ[ℂ] b₀) : (TensorN D)⁺¹))
          map_add' := fun a₁ a₂ => by
            simp only [TensorProduct.add_tmul, map_add, Unitization.inr_add]
          map_smul' := fun c a => by
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [← TensorProduct.smul_tmul', map_smul, Unitization.inr_smul, map_smul, smul_eq_mul]
          monotone' := fun a₁ a₂ ha => by
            rw [← sub_nonneg]
            have ha0 : 0 ≤ a₂ - a₁ := sub_nonneg.mpr ha
            let r : A := cfcₙ Real.sqrt (a₂ - a₁)
            have hr_sa : IsSelfAdjoint r := IsSelfAdjoint.cfcₙ
            have hr_sq : star r * r = a₂ - a₁ := by
              rw [hr_sa.star_eq]
              exact cfcₙ_sqrt_mul_sqrt ha0
            have htens : (a₂ - a₁) ⊗ₜ[ℂ] b₀ =
                star (r ⊗ₜ[ℂ] sb₀) * (r ⊗ₜ[ℂ] sb₀) := by
              have hs : star (r ⊗ₜ[ℂ] sb₀) = star r ⊗ₜ[ℂ] star sb₀ := rfl
              rw [hs, Algebra.TensorProduct.tmul_mul_tmul, hr_sq, hsb₀_sq]
            have hsub : ((toTensorN D (a₂ ⊗ₜ[ℂ] b₀) : (TensorN D)⁺¹)) -
                ((toTensorN D (a₁ ⊗ₜ[ℂ] b₀) : (TensorN D)⁺¹)) =
                ((toTensorN D (star (r ⊗ₜ[ℂ] sb₀) * (r ⊗ₜ[ℂ] sb₀) : A ⊗[ℂ] B) : (TensorN D)⁺¹)) := by
              rw [← htens, TensorProduct.sub_tmul, map_sub, Unitization.inr_sub]
            have hfnn : 0 ≤ ((toTensorN D (star (r ⊗ₜ[ℂ] sb₀) * (r ⊗ₜ[ℂ] sb₀)) : TensorN D) :
                (TensorN D)⁺¹) := by
              rw [map_mul, map_star, Unitization.inr_nonneg_iff]
              exact star_mul_self_nonneg _
            show 0 ≤ f ((toTensorN D (a₂ ⊗ₜ[ℂ] b₀) : (TensorN D)⁺¹)) -
              f ((toTensorN D (a₁ ⊗ₜ[ℂ] b₀) : (TensorN D)⁺¹))
            rw [← map_sub, hsub]
            exact f.map_nonneg hfnn }
      (F.toLinearMap.mkContinuous (PositiveLinearMap.exists_norm_apply_le F).choose
        fun a => (PositiveLinearMap.exists_norm_apply_le F).choose_spec a)
    have hpt : ∀ a : A, ∃ C, ∀ L : StateData, ‖g L a‖ ≤ C := fun a => by
      refine ⟨2 * D.N (a ⊗ₜ[ℂ] b₀), fun L => ?_⟩
      let z : (TensorN D)⁺¹ := ((toTensorN D (a ⊗ₜ[ℂ] b₀) : TensorN D) : (TensorN D)⁺¹)
      have hz_norm : ‖z‖ = D.N (a ⊗ₜ[ℂ] b₀) := by
        rw [Unitization.norm_inr, norm_toTensorN]
      have hre_norm : ‖(saRealPart z : (TensorN D)⁺¹)‖ ≤ ‖z‖ := by
        change ‖(2⁻¹ : ℝ) • (z + star z)‖ ≤ ‖z‖
        calc ‖(2⁻¹ : ℝ) • (z + star z)‖
            = 2⁻¹ * ‖z + star z‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          _ ≤ 2⁻¹ * (‖z‖ + ‖star z‖) := by gcongr; exact norm_add_le _ _
          _ = ‖z‖ := by rw [norm_star]; ring
      have him_norm : ‖(saImagPart z : (TensorN D)⁺¹)‖ ≤ ‖z‖ := by
        change ‖(2⁻¹ : ℝ) • (-(I • (z - star z)))‖ ≤ ‖z‖
        calc ‖(2⁻¹ : ℝ) • (-(I • (z - star z)))‖
            = 2⁻¹ * ‖z - star z‖ := by
              rw [norm_smul, norm_neg, norm_smul, norm_I, one_mul,
                Real.norm_of_nonneg (by positivity)]
          _ ≤ 2⁻¹ * (‖z‖ + ‖star z‖) := by gcongr; exact norm_sub_le _ _
          _ = ‖z‖ := by rw [norm_star]; ring
      have hLre : |L.1 (saRealPart z)| ≤ ‖z‖ := by
        calc |L.1 (saRealPart z)| = ‖L.1 (saRealPart z)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖L.1‖ * ‖saRealPart z‖ := L.1.le_opNorm _
          _ ≤ 1 * ‖z‖ := mul_le_mul L.2.2 hre_norm (norm_nonneg _) zero_le_one
          _ = ‖z‖ := one_mul _
      have hLim : |L.1 (saImagPart z)| ≤ ‖z‖ := by
        calc |L.1 (saImagPart z)| = ‖L.1 (saImagPart z)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖L.1‖ * ‖saImagPart z‖ := L.1.le_opNorm _
          _ ≤ 1 * ‖z‖ := mul_le_mul L.2.2 him_norm (norm_nonneg _) zero_le_one
          _ = ‖z‖ := one_mul _
      calc ‖g L a‖ = ‖(L.1 (saRealPart z) : ℂ) + I * (L.1 (saImagPart z) : ℂ)‖ := rfl
        _ ≤ ‖(L.1 (saRealPart z) : ℂ)‖ + ‖I * (L.1 (saImagPart z) : ℂ)‖ := norm_add_le _ _
        _ = |L.1 (saRealPart z)| + |L.1 (saImagPart z)| := by
            rw [Complex.norm_real, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs]
        _ ≤ ‖z‖ + ‖z‖ := add_le_add hLre hLim
        _ = 2 * D.N (a ⊗ₜ[ℂ] b₀) := by rw [hz_norm]; ring
    obtain ⟨C', hC'⟩ := banach_steinhaus hpt
    refine ⟨max C' 0, le_max_right _ _, fun L a => ?_⟩
    calc ‖(positiveOfSelfAdjoint L.1 L.2.1 L.2.2) ((toTensorN D (a ⊗ₜ[ℂ] b₀) : (TensorN D)⁺¹))‖
        = ‖g L a‖ := rfl
      _ ≤ ‖g L‖ * ‖a‖ := (g L).le_opNorm a
      _ ≤ max C' 0 * ‖a‖ :=
          mul_le_mul_of_nonneg_right ((hC' L).trans (le_max_left _ _)) (norm_nonneg a)
  obtain ⟨C, hC0, hC⟩ := hpos_bound (star b * b) (star_mul_self_nonneg b)
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun a => ?_⟩
  by_cases h0 : toTensorN D (a ⊗ₜ[ℂ] b) = 0
  · have hN0 : D.N (a ⊗ₜ[ℂ] b) = 0 := by rw [← norm_toTensorN, h0, norm_zero]
    rw [hN0]
    exact mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg a)
  · let u : (TensorN D)⁺¹ := ((toTensorN D (a ⊗ₜ[ℂ] b) : TensorN D) : (TensorN D)⁺¹)
    let x : (TensorN D)⁺¹ := star u * u
    have hx0 : 0 ≤ x := star_mul_self_nonneg u
    have hxne : x ≠ 0 := by
      intro hx
      have hx' : star u * u = 0 := hx
      have hn : ‖u‖ * ‖u‖ = 0 := by rw [← CStarRing.norm_star_mul_self, hx', norm_zero]
      have hu0 : u = 0 := by
        rcases mul_eq_zero.mp hn with h | h <;> exact norm_eq_zero.mp h
      exact h0 (Unitization.inr_injective hu0)
    obtain ⟨L, hL1, hLnorm, hLx⟩ := exists_state_norm_eq hx0 hxne
    have hxtens : x = ((toTensorN D ((star a * a) ⊗ₜ[ℂ] (star b * b)) : TensorN D) : (TensorN D)⁺¹) := by
      dsimp [x, u]
      rw [← Unitization.inr_star, ← Unitization.inr_mul, ← map_star, ← map_mul]
      have hs : star (a ⊗ₜ[ℂ] b) = star a ⊗ₜ[ℂ] star b := rfl
      rw [hs, Algebra.TensorProduct.tmul_mul_tmul]
    have hnormx : ‖x‖ = D.N (a ⊗ₜ[ℂ] b) ^ 2 := by
      dsimp [x, u]
      rw [CStarRing.norm_star_mul_self, Unitization.norm_inr, norm_toTensorN, sq]
    have hval : D.N (a ⊗ₜ[ℂ] b) ^ 2 =
        ((positiveOfSelfAdjoint L hL1 hLnorm)
          ((toTensorN D ((star a * a) ⊗ₜ[ℂ] (star b * b)) : (TensorN D)⁺¹))).re := by
      rw [← hnormx, ← hLx, ← hxtens]
      have him0 : saImagPart x = 0 := saImagPart_of_nonneg hx0
      have hsr : saRealPart x = ⟨x, hx0.isSelfAdjoint⟩ :=
        Subtype.ext (saRealPart_of_nonneg hx0)
      have hre_eq : L (saRealPart x) = L ⟨x, hx0.isSelfAdjoint⟩ := congrArg L hsr
      change L ⟨x, hx0.isSelfAdjoint⟩ = (↑(L (saRealPart x)) + I * ↑(L (saImagPart x))).re
      rw [him0, L.map_zero, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_re, hre_eq]
    have hleC : D.N (a ⊗ₜ[ℂ] b) ^ 2 ≤ C * ‖a‖ ^ 2 := by
      calc D.N (a ⊗ₜ[ℂ] b) ^ 2
          = ((positiveOfSelfAdjoint L hL1 hLnorm)
              ((toTensorN D ((star a * a) ⊗ₜ[ℂ] (star b * b)) : (TensorN D)⁺¹))).re := hval
        _ ≤ ‖(positiveOfSelfAdjoint L hL1 hLnorm)
              ((toTensorN D ((star a * a) ⊗ₜ[ℂ] (star b * b)) : (TensorN D)⁺¹))‖ :=
            Complex.re_le_norm _
        _ ≤ C * ‖star a * a‖ := hC ⟨L, hL1, hLnorm⟩ (star a * a)
        _ = C * ‖a‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]
    have hsq : D.N (a ⊗ₜ[ℂ] b) ^ 2 ≤ (Real.sqrt C * ‖a‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC0]
      exact hleC
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg a))).2

private noncomputable def swapCStarSeminormData {A B : Type u}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) : CStarSeminormData B A :=
  let e : (B ⊗[ℂ] A) ≃ₗ[ℂ] (A ⊗[ℂ] B) := TensorProduct.comm ℂ B A
  have he_mul : ∀ x y : B ⊗[ℂ] A, e (x * y) = e x * e y := fun x y => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b₁ a₁ =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul b₂ a₂ =>
        change e ((b₁ ⊗ₜ[ℂ] a₁) * (b₂ ⊗ₜ[ℂ] a₂)) = e (b₁ ⊗ₜ[ℂ] a₁) * e (b₂ ⊗ₜ[ℂ] a₂)
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        change (a₁ * a₂) ⊗ₜ[ℂ] (b₁ * b₂) = (a₁ ⊗ₜ[ℂ] b₁) * (a₂ ⊗ₜ[ℂ] b₂)
        rw [Algebra.TensorProduct.tmul_mul_tmul]
      | add y₁ y₂ hy₁ hy₂ => simp [mul_add, map_add, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp [add_mul, map_add, hx₁, hx₂]
  have he_star : ∀ x : B ⊗[ℂ] A, e (star x) = star (e x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b₁ a₁ => rfl
    | add x₁ x₂ hx₁ hx₂ => simp [star_add, map_add, hx₁, hx₂]
  { N := D.N.comp e.toLinearMap
    hN :=
      { mul_le := fun x y => by
          change D.N (e (x * y)) ≤ D.N (e x) * D.N (e y)
          rw [he_mul]
          exact D.hN.mul_le _ _
        star_eq := fun x => by
          change D.N (e (star x)) = D.N (e x)
          rw [he_star]
          exact D.hN.star_eq _
        star_mul_self := fun x => by
          change D.N (e (star x * x)) = D.N (e x) ^ 2
          rw [he_mul, he_star]
          exact D.hN.star_mul_self _ } }

private noncomputable def sqPow {R : Type*} [Mul R] : ℕ → R → R
  | 0, x => x
  | n + 1, x => sqPow n x * sqPow n x

private lemma sqPow_isSelfAdjoint {R : Type*} [NonUnitalCStarAlgebra R] {x : R}
    (hx : IsSelfAdjoint x) : ∀ n : ℕ, IsSelfAdjoint (sqPow n x)
  | 0 => hx
  | n + 1 => by
    dsimp [sqPow]
    change star (sqPow n x * sqPow n x) = sqPow n x * sqPow n x
    rw [star_mul, (sqPow_isSelfAdjoint hx n).star_eq]

private lemma sqPow_norm {R : Type*} [NonUnitalCStarAlgebra R] {x : R}
    (hx : IsSelfAdjoint x) : ∀ n : ℕ, ‖sqPow n x‖ = ‖x‖ ^ (2 ^ n)
  | 0 => by simp [sqPow]
  | n + 1 => by
    dsimp [sqPow]
    calc ‖sqPow n x * sqPow n x‖
        = ‖star (sqPow n x) * sqPow n x‖ := by rw [(sqPow_isSelfAdjoint hx n).star_eq]
      _ = ‖sqPow n x‖ * ‖sqPow n x‖ := CStarRing.norm_star_mul_self
      _ = ‖x‖ ^ (2 ^ n) * ‖x‖ ^ (2 ^ n) := by rw [sqPow_norm hx n]
      _ = ‖x‖ ^ (2 ^ (n + 1)) := by rw [pow_succ, mul_two, pow_add]

private lemma sqPow_tmul {A B : Type*} [NonUnitalRing A] [NonUnitalRing B]
    [Module ℂ A] [Module ℂ B] [IsScalarTower ℂ A A] [IsScalarTower ℂ B B]
    [SMulCommClass ℂ A A] [SMulCommClass ℂ B B] (x : A) (y : B) :
    ∀ n : ℕ, sqPow n (x ⊗ₜ[ℂ] y) = sqPow n x ⊗ₜ[ℂ] sqPow n y
  | 0 => rfl
  | n + 1 => by
    dsimp [sqPow]
    rw [sqPow_tmul x y n, Algebra.TensorProduct.tmul_mul_tmul]

private lemma cstarSeminorm_sqPow {A B : Type u} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (D : CStarSeminormData A B) {x : A} {y : B}
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    ∀ n : ℕ, D.N (sqPow n x ⊗ₜ[ℂ] sqPow n y) = D.N (x ⊗ₜ[ℂ] y) ^ (2 ^ n)
  | 0 => by simp [sqPow]
  | n + 1 => by
    dsimp [sqPow]
    have hs : star (sqPow n x ⊗ₜ[ℂ] sqPow n y) = sqPow n x ⊗ₜ[ℂ] sqPow n y := by
      change star (sqPow n x) ⊗ₜ[ℂ] star (sqPow n y) = sqPow n x ⊗ₜ[ℂ] sqPow n y
      rw [(sqPow_isSelfAdjoint hx n).star_eq, (sqPow_isSelfAdjoint hy n).star_eq]
    have hmul : (sqPow n x * sqPow n x) ⊗ₜ[ℂ] (sqPow n y * sqPow n y) =
        star (sqPow n x ⊗ₜ[ℂ] sqPow n y) * (sqPow n x ⊗ₜ[ℂ] sqPow n y) := by
      rw [hs, Algebra.TensorProduct.tmul_mul_tmul]
    rw [hmul, D.hN.star_mul_self, cstarSeminorm_sqPow D hx hy n, ← pow_mul, pow_succ]

/-- Any C*-seminorm on `A ⊗[ℂ] B` is bounded by the projective cross norm `‖a‖ * ‖b‖`. -/
lemma cstarSeminorm_tmul_le {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) (a : A) (b : B) :
    D.N (a ⊗ₜ[ℂ] b) ≤ ‖a‖ * ‖b‖ := by
  have hS_cont : ∀ x : A, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : B, D.N (x ⊗ₜ[ℂ] y) ≤ C * ‖y‖ := fun x =>
    linear_bound_left_of_cstarSeminorm (swapCStarSeminormData D) x
  let A_ball := { x : A // ‖x‖ ≤ 1 }
  let S : A_ball → (B →L[ℂ] TensorN D) := fun x =>
    let lm : B →ₗ[ℂ] TensorN D :=
      { toFun := fun y => toTensorN D (x.1 ⊗ₜ[ℂ] y)
        map_add' := fun y₁ y₂ => by simp [TensorProduct.tmul_add, map_add]
        map_smul' := fun c y => by simp [TensorProduct.tmul_smul, map_smul] }
    lm.mkContinuous (Classical.choose (hS_cont x.1)) fun y => by
      change ‖toTensorN D (x.1 ⊗ₜ[ℂ] y)‖ ≤ _
      rw [norm_toTensorN]
      exact (Classical.choose_spec (hS_cont x.1)).2 y
  have hptB : ∀ y : B, ∃ C, ∀ x : A_ball, ‖S x y‖ ≤ C := fun y => by
    obtain ⟨C, hC0, hC⟩ := linear_bound_left_of_cstarSeminorm D y
    refine ⟨C, fun x => ?_⟩
    change ‖toTensorN D (x.1 ⊗ₜ[ℂ] y)‖ ≤ C
    rw [norm_toTensorN]
    calc D.N (x.1 ⊗ₜ[ℂ] y) ≤ C * ‖x.1‖ := hC x.1
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left x.2 hC0
      _ = C := mul_one C
  obtain ⟨K', hK'⟩ := banach_steinhaus hptB
  let K := max K' 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hbound : ∀ x : A, ∀ y : B, D.N (x ⊗ₜ[ℂ] y) ≤ K * ‖x‖ * ‖y‖ := fun x y => by
    by_cases hx0 : x = 0
    · subst hx0; simp [map_zero]
    · have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let x₁ : A_ball := ⟨‖x‖⁻¹ • x, by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxnorm.ne']⟩
      have hSx := (S x₁).le_opNorm y
      have hK1 : ‖S x₁‖ ≤ K := (hK' x₁).trans (le_max_left _ _)
      have h1 : D.N ((‖x‖⁻¹ • x) ⊗ₜ[ℂ] y) ≤ K * ‖y‖ := by
        calc D.N ((‖x‖⁻¹ • x) ⊗ₜ[ℂ] y) = ‖S x₁ y‖ := (norm_toTensorN D _).symm
          _ ≤ ‖S x₁‖ * ‖y‖ := hSx
          _ ≤ K * ‖y‖ := mul_le_mul_of_nonneg_right hK1 (norm_nonneg y)
      have hsmul : (‖x‖⁻¹ • x) ⊗ₜ[ℂ] y = (‖x‖⁻¹ : ℂ) • (x ⊗ₜ[ℂ] y) := by
        rw [← Complex.coe_smul, TensorProduct.smul_tmul', Complex.ofReal_inv]
      rw [hsmul, map_smul_eq_mul D.N, norm_inv, Complex.norm_real, norm_norm] at h1
      calc D.N (x ⊗ₜ[ℂ] y) = ‖x‖ * (‖x‖⁻¹ * D.N (x ⊗ₜ[ℂ] y)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hxnorm.ne', one_mul]
        _ ≤ ‖x‖ * (K * ‖y‖) := mul_le_mul_of_nonneg_left h1 hxnorm.le
        _ = K * ‖x‖ * ‖y‖ := by ring
  letI := CStarAlgebra.spectralOrder A
  haveI := CStarAlgebra.spectralOrderedRing A
  letI := CStarAlgebra.spectralOrder B
  haveI := CStarAlgebra.spectralOrderedRing B
  let xa : A := star a * a
  let yb : B := star b * b
  have hxa_sa : IsSelfAdjoint xa := (star_mul_self_nonneg a).isSelfAdjoint
  have hyb_sa : IsSelfAdjoint yb := (star_mul_self_nonneg b).isSelfAdjoint
  have hpow_le : ∀ n : ℕ, D.N (xa ⊗ₜ[ℂ] yb) ^ (2 ^ n) ≤ K * (‖xa‖ * ‖yb‖) ^ (2 ^ n) := fun n => by
    calc D.N (xa ⊗ₜ[ℂ] yb) ^ (2 ^ n)
        = D.N (sqPow n xa ⊗ₜ[ℂ] sqPow n yb) := (cstarSeminorm_sqPow D hxa_sa hyb_sa n).symm
      _ ≤ K * ‖sqPow n xa‖ * ‖sqPow n yb‖ := hbound _ _
      _ = K * (‖xa‖ ^ (2 ^ n) * ‖yb‖ ^ (2 ^ n)) := by
          rw [sqPow_norm hxa_sa n, sqPow_norm hyb_sa n, mul_assoc]
      _ = K * (‖xa‖ * ‖yb‖) ^ (2 ^ n) := by rw [mul_pow]
  have hNxy_le : D.N (xa ⊗ₜ[ℂ] yb) ≤ ‖xa‖ * ‖yb‖ := by
    by_contra! hgt
    by_cases hM : ‖xa‖ * ‖yb‖ = 0
    · have h1 := hpow_le 0
      simp only [pow_zero, pow_one, hM, mul_zero] at h1
      linarith
    · have hMpos : 0 < ‖xa‖ * ‖yb‖ :=
        lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hM)
      have hq : 1 < D.N (xa ⊗ₜ[ℂ] yb) / (‖xa‖ * ‖yb‖) := (one_lt_div hMpos).mpr hgt
      obtain ⟨n, hn⟩ :=
        ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop K).exists
      have hpow : (D.N (xa ⊗ₜ[ℂ] yb) / (‖xa‖ * ‖yb‖)) ^ n ≤
          (D.N (xa ⊗ₜ[ℂ] yb) / (‖xa‖ * ‖yb‖)) ^ (2 ^ n) :=
        pow_le_pow_right₀ hq.le Nat.lt_two_pow_self.le
      have hle : (D.N (xa ⊗ₜ[ℂ] yb) / (‖xa‖ * ‖yb‖)) ^ (2 ^ n) ≤ K := by
        rw [div_pow, div_le_iff₀ (pow_pos hMpos _)]
        exact hpow_le n
      linarith
  have hsq_ab : D.N (a ⊗ₜ[ℂ] b) ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    calc D.N (a ⊗ₜ[ℂ] b) ^ 2
        = D.N (star (a ⊗ₜ[ℂ] b) * (a ⊗ₜ[ℂ] b)) := (D.hN.star_mul_self _).symm
      _ = D.N (xa ⊗ₜ[ℂ] yb) := by
          have hs : star (a ⊗ₜ[ℂ] b) = star a ⊗ₜ[ℂ] star b := rfl
          rw [hs, Algebra.TensorProduct.tmul_mul_tmul]
      _ ≤ ‖xa‖ * ‖yb‖ := hNxy_le
      _ = (‖a‖ * ‖a‖) * (‖b‖ * ‖b‖) := by
          dsimp [xa, yb]
          rw [CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self]
      _ = (‖a‖ * ‖b‖) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq_ab (mul_nonneg (norm_nonneg a) (norm_nonneg b))).2

end CStarSeminormCompletion

section UnitalTakesaki

/-- Every continuous linear functional on `WeakDual ℝ E` is evaluation at some `k : E`. -/
private lemma weakDual_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : StrongDual ℝ (WeakDual ℝ E)) :
    ∃ k : E, ∀ ψ : WeakDual ℝ E, l ψ = ψ k := by
  classical
  have hmem : l ⁻¹' Metric.ball 0 1 ∈ nhds (0 : WeakDual ℝ E) := by
    have h0 : l 0 = 0 := map_zero l
    exact l.continuous.continuousAt.preimage_mem_nhds
      (by simpa [h0] using Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  obtain ⟨s, δ, hδ, hsub⟩ :=
    ((WeakDual.withSeminorms ℝ E).mem_nhds_iff 0 (l ⁻¹' Metric.ball 0 1)).mp hmem
  have hker : ∀ ψ : WeakDual ℝ E, (∀ x ∈ s, ψ x = 0) → l ψ = 0 := by
    intro ψ hψ
    by_contra hne
    have hpos : 0 < |l ψ| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / |l ψ|)
    have hn_mem : ((n : ℝ) • ψ) ∈ (s.sup (WeakDual.seminormFamily ℝ E)).ball 0 δ := by
      rw [Seminorm.mem_ball_zero]
      have hsup : (s.sup (WeakDual.seminormFamily ℝ E)) ((n : ℝ) • ψ) = 0 := by
        clear hsub
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sup_insert, Seminorm.sup_apply]
          have ha0 : WeakDual.seminormFamily ℝ E a ((n : ℝ) • ψ) = 0 := by
            rw [map_smul_eq_mul]
            have ha0' : WeakDual.seminormFamily ℝ E a ψ = 0 := by
              change ‖ψ a‖ = 0
              rw [hψ a (Finset.mem_insert_self a s), norm_zero]
            rw [ha0', mul_zero]
          have hs0 : (s.sup (WeakDual.seminormFamily ℝ E)) ((n : ℝ) • ψ) = 0 :=
            ih fun x hx => hψ x (Finset.mem_insert_of_mem hx)
          rw [ha0, hs0, max_self]
      rw [hsup]
      exact hδ
    have hlt : ‖l ((n : ℝ) • ψ)‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hsub hn_mem
    rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hlt
    have hn1 : 1 < (n : ℝ) * |l ψ| := (div_lt_iff₀ hpos).mp (by simpa [one_div] using hn)
    linarith
  let Φ : WeakDual ℝ E →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun ψ x => ψ x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΦ_ker : ∀ ψ₁ ψ₂ : WeakDual ℝ E, Φ ψ₁ = Φ ψ₂ → l ψ₁ = l ψ₂ := by
    intro ψ₁ ψ₂ h
    have hdiff : ∀ x ∈ s, (ψ₁ - ψ₂) x = 0 := fun x hx => by
      have := congrFun h ⟨x, hx⟩
      exact sub_eq_zero.mpr this
    have hl0 := hker (ψ₁ - ψ₂) hdiff
    rw [map_sub, sub_eq_zero] at hl0
    exact hl0
  let g₀Fun : LinearMap.range Φ → ℝ := fun y => l (Classical.choose y.2)
  have hg₀_eq : ∀ ψ : WeakDual ℝ E, ∀ y : LinearMap.range Φ,
      (y : s → ℝ) = Φ ψ → g₀Fun y = l ψ := fun ψ y hy =>
    hΦ_ker _ ψ ((Classical.choose_spec y.2).trans (congrArg id hy))
  let g₀ : LinearMap.range Φ →ₗ[ℝ] ℝ :=
    { toFun := g₀Fun
      map_add' := fun y₁ y₂ => by
        obtain ⟨ψ₁, h₁⟩ := y₁.2
        obtain ⟨ψ₂, h₂⟩ := y₂.2
        have h12 : ((y₁ + y₂ : LinearMap.range Φ) : s → ℝ) = Φ (ψ₁ + ψ₂) := by
          simp [map_add, h₁, h₂]
        rw [hg₀_eq (ψ₁ + ψ₂) _ h12, hg₀_eq ψ₁ y₁ h₁.symm, hg₀_eq ψ₂ y₂ h₂.symm, map_add]
      map_smul' := fun r y => by
        obtain ⟨ψ, h⟩ := y.2
        have hr : ((r • y : LinearMap.range Φ) : s → ℝ) = Φ (r • ψ) := by
          simp [map_smul, h]
        rw [hg₀_eq (r • ψ) _ hr, hg₀_eq ψ y h.symm, map_smul, RingHom.id_apply] }
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range Φ)
  let L : (s → ℝ) →ₗ[ℝ] ℝ := g₀ ∘ₗ (LinearMap.range Φ).projectionOnto W hW
  have hL : ∀ ψ : WeakDual ℝ E, L (Φ ψ) = l ψ := fun ψ => by
    have hp : (LinearMap.range Φ).projectionOnto W hW (Φ ψ) = ⟨Φ ψ, ψ, rfl⟩ :=
      Submodule.projectionOnto_apply_left (p := LinearMap.range Φ) (q := W) hW ⟨Φ ψ, ψ, rfl⟩
    change g₀ ((LinearMap.range Φ).projectionOnto W hW (Φ ψ)) = l ψ
    rw [hp]
    exact hg₀_eq ψ ⟨Φ ψ, ψ, rfl⟩ rfl
  refine ⟨∑ x : s, L (Pi.single (M := fun _ => ℝ) x 1) • x.1, fun ψ => ?_⟩
  have hdecomp : Φ ψ = ∑ x : s, ψ x.1 • Pi.single (M := fun _ => ℝ) x (1 : ℝ) := by
    ext y
    have hcoe : Φ ψ y = ψ y.1 := rfl
    rw [hcoe]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    simp [eq_comm]
  calc l ψ = L (Φ ψ) := (hL ψ).symm
    _ = L (∑ x : s, ψ x.1 • Pi.single (M := fun _ => ℝ) x (1 : ℝ)) := by rw [hdecomp]
    _ = ∑ x : s, ψ x.1 * L (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) := by
        simp [map_sum, map_smul, smul_eq_mul]
    _ = ψ (∑ x : s, L (Pi.single (M := fun _ => ℝ) x (1 : ℝ)) • x.1) := by
        simp [map_sum, map_smul, smul_eq_mul, mul_comm]

private noncomputable def directSumOp {B : Type*} [CStarAlgebra B]
    {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    [∀ i, CompleteSpace (G i)]
    (π : ∀ i, B →⋆ₐ[ℂ] (G i →L[ℂ] G i)) (b : B) :
    lp G 2 →L[ℂ] lp G 2 :=
  let hle_op : ∀ i, ‖π i b‖ ≤ ‖b‖ := fun i =>
    NonUnitalStarAlgHom.norm_apply_le (π i).toNonUnitalStarAlgHom b
  let lm : lp G 2 →ₗ[ℂ] lp G 2 :=
    { toFun := fun v => ⟨fun i => π i b (v i), by
        have hv : Memℓp (fun i => ‖b‖ * ‖v i‖) 2 := (lp.memℓp v).norm.const_mul ‖b‖
        refine hv.mono fun i => ?_
        have h1 : ‖π i b (v i)‖ ≤ ‖b‖ * ‖v i‖ :=
          ((π i b).le_opNorm (v i)).trans
            (mul_le_mul_of_nonneg_right (hle_op i) (norm_nonneg _))
        simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg b) (norm_nonneg (v i)))]
          using h1⟩
      map_add' := fun v w => by ext i; simp [map_add]; rfl
      map_smul' := fun r v => by ext i; simp [map_smul] }
  lm.mkContinuous ‖b‖ fun v => by
    have h2r : (2 : ENNReal).toReal = 2 := rfl
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (norm_nonneg b) (norm_nonneg v))]
    refine Real.sqrt_le_sqrt ?_
    have hv_tsum : ‖v‖ ^ 2 = ∑' i : ι, ‖v i‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
      simpa [h2r] using h
    have hlv_tsum : ‖lm v‖ ^ 2 = ∑' i : ι, ‖π i b (v i)‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (lm v)
      simpa [h2r, lm] using h
    have hsumm_v : Summable (fun i : ι => ‖v i‖ ^ 2) := by
      have h := (lp.memℓp v).summable (by norm_num)
      simpa [h2r] using h
    have hsumm_rhs : Summable (fun i : ι => ‖b‖ ^ 2 * ‖v i‖ ^ 2) := hsumm_v.mul_left _
    have hle_pt : ∀ i : ι, ‖π i b (v i)‖ ^ 2 ≤ ‖b‖ ^ 2 * ‖v i‖ ^ 2 := fun i => by
      have h1 : ‖π i b (v i)‖ ≤ ‖b‖ * ‖v i‖ :=
        ((π i b).le_opNorm (v i)).trans
          (mul_le_mul_of_nonneg_right (hle_op i) (norm_nonneg _))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      simpa [mul_pow] using h2
    have hsumm_lhs : Summable (fun i : ι => ‖π i b (v i)‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle_pt hsumm_rhs
    have htsum := hsumm_lhs.tsum_le_tsum hle_pt hsumm_rhs
    rw [hlv_tsum]
    calc ∑' i : ι, ‖π i b (v i)‖ ^ 2 ≤ ∑' i : ι, ‖b‖ ^ 2 * ‖v i‖ ^ 2 := htsum
      _ = ‖b‖ ^ 2 * ∑' i : ι, ‖v i‖ ^ 2 := tsum_mul_left
      _ = (‖b‖ * ‖v‖) ^ 2 := by rw [← hv_tsum, mul_pow]

private noncomputable def directSumHom {B : Type*} [CStarAlgebra B]
    {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    [∀ i, CompleteSpace (G i)]
    (π : ∀ i, B →⋆ₐ[ℂ] (G i →L[ℂ] G i)) :
    B →⋆ₐ[ℂ] (lp G 2 →L[ℂ] lp G 2) where
  toFun := directSumOp π
  map_one' := by ext v i; simp [directSumOp, map_one]
  map_mul' b₁ b₂ := by ext v i; simp [directSumOp, map_mul]
  map_zero' := by ext v i; simp [directSumOp, map_zero]
  map_add' b₁ b₂ := by ext v i; simp [directSumOp, map_add]; rfl
  commutes' c := by
    ext v i
    simp only [directSumOp, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
    rfl
  map_star' b := by
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    simp only [lp.inner_eq_tsum]
    refine tsum_congr fun i' => ?_
    have hs : π i' (star b) = star (π i' b) := map_star (π i') b
    change ⟪w i', (π i' (star b)) (v i')⟫_ℂ = ⟪(π i' b) (w i'), v i'⟫_ℂ
    rw [hs, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma norm_sq_le_of_starAlgHom_family {B : Type*} [CStarAlgebra B]
    {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    [∀ i, CompleteSpace (G i)]
    (π : ∀ i, B →⋆ₐ[ℂ] (G i →L[ℂ] G i))
    (hinj : ∀ b : B, (∀ i : ι, π i b = 0) → b = 0)
    {x sx : B} (hsx_sa : IsSelfAdjoint sx) (hsx_sq : sx * sx = x)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ i : ι, ‖π i sx‖ ^ 2 ≤ M) :
    ‖x‖ ≤ M := by
  classical
  let πF := directSumHom π
  have hπF_inj : Function.Injective πF := by
    intro b₁ b₂ h
    by_contra hne
    have h0 : πF (b₁ - b₂) = 0 := by rw [map_sub, h, sub_self]
    apply hne
    rw [← sub_eq_zero]
    refine hinj (b₁ - b₂) fun i => ?_
    ext u
    have hu := congrFun (congrArg (fun T : lp G 2 →L[ℂ] lp G 2 =>
      (T (lp.single 2 i u) : ∀ i', G i')) h0) i
    simpa [πF, directSumHom, directSumOp, lp.single_apply] using hu
  have hnorm_sx : ‖sx‖ = ‖πF sx‖ :=
    (NonUnitalStarAlgHom.norm_map πF.toNonUnitalStarAlgHom hπF_inj sx).symm
  have hπF_sx_le : ‖πF sx‖ ≤ Real.sqrt M := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    have hsq : ‖πF sx v‖ ^ 2 ≤ (Real.sqrt M * ‖v‖) ^ 2 := by
      have h2r : (2 : ENNReal).toReal = 2 := rfl
      have hv_tsum : ‖v‖ ^ 2 = ∑' i : ι, ‖v i‖ ^ 2 := by
        have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
        simpa [h2r] using h
      have hp_tsum : ‖πF sx v‖ ^ 2 = ∑' i : ι, ‖π i sx (v i)‖ ^ 2 := by
        have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (πF sx v)
        simpa [h2r, πF, directSumHom, directSumOp] using h
      rw [mul_pow, Real.sq_sqrt hM, hv_tsum, hp_tsum]
      have hsumm_v : Summable (fun i : ι => ‖v i‖ ^ 2) := by
        have h := (lp.memℓp v).summable (by norm_num)
        simpa [h2r] using h
      have hle_pt : ∀ i : ι, ‖π i sx (v i)‖ ^ 2 ≤ M * ‖v i‖ ^ 2 := fun i => by
        have h1 := (π i sx).le_opNorm (v i)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right (hbound i) (sq_nonneg _))
      have hsumm_lhs : Summable (fun i : ι => ‖π i sx (v i)‖ ^ 2) :=
        Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle_pt (hsumm_v.mul_left M)
      have htsum := hsumm_lhs.tsum_le_tsum hle_pt (hsumm_v.mul_left M)
      calc ∑' i : ι, ‖π i sx (v i)‖ ^ 2
          ≤ ∑' i : ι, M * ‖v i‖ ^ 2 := htsum
        _ = M * ∑' i : ι, ‖v i‖ ^ 2 := tsum_mul_left
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).2
  calc ‖x‖ = ‖star sx * sx‖ := by rw [hsx_sa.star_eq, hsx_sq]
    _ = ‖sx‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]
    _ = ‖πF sx‖ ^ 2 := by rw [hnorm_sx]
    _ ≤ Real.sqrt M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hπF_sx_le 2
    _ = M := Real.sq_sqrt hM

/-- Opaque unital wrapper around `TensorN D` when `A` and `B` are unital C*-algebras. -/
def UnitalTensorN {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) := TensorN D

section UnitalTensorWrap

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] (D : CStarSeminormData A B)

noncomputable instance : NormedAddCommGroup (UnitalTensorN D) :=
  inferInstanceAs (NormedAddCommGroup (TensorN D))
noncomputable instance : Mul (UnitalTensorN D) :=
  inferInstanceAs (Mul (TensorN D))
noncomputable instance : NonUnitalRing (UnitalTensorN D) :=
  inferInstanceAs (NonUnitalRing (TensorN D))
noncomputable instance : Star (UnitalTensorN D) :=
  inferInstanceAs (Star (TensorN D))
noncomputable instance : StarRing (UnitalTensorN D) :=
  inferInstanceAs (StarRing (TensorN D))
noncomputable instance : NonUnitalNormedRing (UnitalTensorN D) :=
  inferInstanceAs (NonUnitalNormedRing (TensorN D))
noncomputable instance : CStarRing (UnitalTensorN D) :=
  inferInstanceAs (CStarRing (TensorN D))
noncomputable instance : SMul ℂ (UnitalTensorN D) :=
  inferInstanceAs (SMul ℂ (TensorN D))
noncomputable instance : Module ℂ (UnitalTensorN D) :=
  inferInstanceAs (Module ℂ (TensorN D))
noncomputable instance : NormedSpace ℂ (UnitalTensorN D) :=
  inferInstanceAs (NormedSpace ℂ (TensorN D))
noncomputable instance : IsScalarTower ℂ (UnitalTensorN D) (UnitalTensorN D) :=
  inferInstanceAs (IsScalarTower ℂ (TensorN D) (TensorN D))
noncomputable instance : SMulCommClass ℂ (UnitalTensorN D) (UnitalTensorN D) :=
  inferInstanceAs (SMulCommClass ℂ (TensorN D) (TensorN D))
noncomputable instance : StarModule ℂ (UnitalTensorN D) :=
  inferInstanceAs (StarModule ℂ (TensorN D))

noncomputable instance : One (UnitalTensorN D) where
  one := toTensorN D (1 ⊗ₜ[ℂ] 1)

private lemma denseRange_toTensorN : DenseRange (toTensorN D) := by
  have hpre : DenseRange (fun u : SeminormTensor D =>
      (SeparationQuotient.mk u : PreTensorN D)) :=
    SeparationQuotient.surjective_mk.denseRange
  exact (Completion.denseRange_coe (α := PreTensorN D)).comp hpre
    (Completion.continuous_coe _)

noncomputable instance : NormedRing (UnitalTensorN D) where
  __ := (inferInstance : NonUnitalNormedRing (UnitalTensorN D))
  __ := (inferInstance : One (UnitalTensorN D))
  one_mul a := by
    let a' : TensorN D := a
    change toTensorN D (1 ⊗ₜ[ℂ] 1) * a' = a'
    refine (denseRange_toTensorN D).induction_on a'
      (isClosed_eq (continuous_const.mul continuous_id) continuous_id) fun u => ?_
    rw [← map_mul]
    congr 1
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]
    | add x y hx hy => simp [mul_add, hx, hy]
  mul_one a := by
    let a' : TensorN D := a
    change a' * toTensorN D (1 ⊗ₜ[ℂ] 1) = a'
    refine (denseRange_toTensorN D).induction_on a'
      (isClosed_eq (continuous_id.mul continuous_const) continuous_id) fun u => ?_
    rw [← map_mul]
    congr 1
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
    | add x y hx hy => simp [add_mul, hx, hy]

noncomputable instance : Algebra ℂ (UnitalTensorN D) :=
  Algebra.ofModule (fun c x y => smul_mul_assoc c x y) (fun c x y => mul_smul_comm c x y)

noncomputable instance : NormedAlgebra ℂ (UnitalTensorN D) where
  norm_smul_le c x := norm_smul_le c x

noncomputable instance : CStarAlgebra (UnitalTensorN D) where
  __ := (inferInstance : NormedRing (UnitalTensorN D))
  __ := (inferInstance : StarRing (UnitalTensorN D))
  __ := (inferInstance : CompleteSpace (TensorN D))
  __ := (inferInstance : CStarRing (UnitalTensorN D))
  __ := (inferInstance : NormedAlgebra ℂ (UnitalTensorN D))
  __ := (inferInstance : StarModule ℂ (UnitalTensorN D))

noncomputable def toUnitalTensor (D : CStarSeminormData A B) :
    (A ⊗[ℂ] B) →⋆ₙₐ[ℂ] UnitalTensorN D where
  toFun u := (toTensorN D u : TensorN D)
  map_zero' := map_zero (toTensorN D)
  map_add' x y := map_add (toTensorN D) x y
  map_mul' x y := map_mul (toTensorN D) x y
  map_smul' c x := map_smul (toTensorN D) c x
  map_star' x := map_star (toTensorN D) x

noncomputable def unitalInl (D : CStarSeminormData A B) : A →⋆ₐ[ℂ] UnitalTensorN D where
  toFun a := toUnitalTensor D (a ⊗ₜ[ℂ] 1)
  map_one' := rfl
  map_mul' x y := by
    change toUnitalTensor D ((x * y) ⊗ₜ[ℂ] 1) =
      toUnitalTensor D (x ⊗ₜ[ℂ] 1) * toUnitalTensor D (y ⊗ₜ[ℂ] 1)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  map_zero' := by simp [map_zero]
  map_add' x y := by simp [TensorProduct.add_tmul, map_add]
  commutes' c := by
    change toUnitalTensor D ((algebraMap ℂ A c) ⊗ₜ[ℂ] 1) = algebraMap ℂ (UnitalTensorN D) c
    have hs : (c • (1 : A)) ⊗ₜ[ℂ] (1 : B) = c • ((1 : A) ⊗ₜ[ℂ] (1 : B)) :=
      TensorProduct.smul_tmul' c (1 : A) (1 : B)
    rw [Algebra.algebraMap_eq_smul_one, hs, map_smul, Algebra.algebraMap_eq_smul_one]
    rfl
  map_star' x := by
    change toUnitalTensor D (star x ⊗ₜ[ℂ] 1) = star (toUnitalTensor D (x ⊗ₜ[ℂ] 1))
    conv_lhs => arg 2; rw [← star_one (R := B)]
    exact map_star (toUnitalTensor D) (x ⊗ₜ[ℂ] 1)

noncomputable def unitalInr (D : CStarSeminormData A B) : B →⋆ₐ[ℂ] UnitalTensorN D where
  toFun b := toUnitalTensor D (1 ⊗ₜ[ℂ] b)
  map_one' := rfl
  map_mul' x y := by
    change toUnitalTensor D (1 ⊗ₜ[ℂ] (x * y)) =
      toUnitalTensor D (1 ⊗ₜ[ℂ] x) * toUnitalTensor D (1 ⊗ₜ[ℂ] y)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  map_zero' := by simp [map_zero]
  map_add' x y := by simp [TensorProduct.tmul_add, map_add]
  commutes' c := by
    change toUnitalTensor D (1 ⊗ₜ[ℂ] (algebraMap ℂ B c)) = algebraMap ℂ (UnitalTensorN D) c
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, map_smul,
      Algebra.algebraMap_eq_smul_one]
    rfl
  map_star' x := by
    change toUnitalTensor D (1 ⊗ₜ[ℂ] star x) = star (toUnitalTensor D (1 ⊗ₜ[ℂ] x))
    conv_lhs => arg 2; rw [← star_one (R := A)]
    exact map_star (toUnitalTensor D) (1 ⊗ₜ[ℂ] x)

lemma unitalInl_mul_unitalInr (a : A) (b : B) :
    unitalInl D a * unitalInr D b = toUnitalTensor D (a ⊗ₜ[ℂ] b) := by
  have hl : unitalInl D a = toUnitalTensor D (a ⊗ₜ[ℂ] 1) := rfl
  have hr : unitalInr D b = toUnitalTensor D (1 ⊗ₜ[ℂ] b) := rfl
  rw [hl, hr, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

lemma unitalInr_mul_unitalInl (b : B) (a : A) :
    unitalInr D b * unitalInl D a = toUnitalTensor D (a ⊗ₜ[ℂ] b) := by
  have hl : unitalInl D a = toUnitalTensor D (a ⊗ₜ[ℂ] 1) := rfl
  have hr : unitalInr D b = toUnitalTensor D (1 ⊗ₜ[ℂ] b) := rfl
  rw [hl, hr, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

lemma unitalInl_isometry (hpos : ∀ a : A, ∀ b : B, a ≠ 0 → b ≠ 0 → 0 < D.N (a ⊗ₜ[ℂ] b))
    [Nontrivial B] :
    Isometry (unitalInl D) := by
  have hinj : Function.Injective (unitalInl D) := by
    intro a₁ a₂ h
    by_contra hne
    have hsub : unitalInl D (a₁ - a₂) = 0 := by rw [map_sub, h, sub_self]
    have hnorm : D.N ((a₁ - a₂) ⊗ₜ[ℂ] 1) = 0 := by
      have hn : ‖unitalInl D (a₁ - a₂)‖ = 0 := by rw [hsub, norm_zero]
      have heq : ‖unitalInl D (a₁ - a₂)‖ = ‖toTensorN D ((a₁ - a₂) ⊗ₜ[ℂ] 1)‖ := rfl
      rw [heq, norm_toTensorN] at hn
      exact hn
    have hlt := hpos (a₁ - a₂) 1 (sub_ne_zero.mpr hne) one_ne_zero
    linarith
  refine AddMonoidHomClass.isometry_of_norm (unitalInl D) fun a => ?_
  exact NonUnitalStarAlgHom.norm_map (unitalInl D).toNonUnitalStarAlgHom hinj a

lemma unitalInr_isometry (hpos : ∀ a : A, ∀ b : B, a ≠ 0 → b ≠ 0 → 0 < D.N (a ⊗ₜ[ℂ] b))
    [Nontrivial A] :
    Isometry (unitalInr D) := by
  have hinj : Function.Injective (unitalInr D) := by
    intro b₁ b₂ h
    by_contra hne
    have hsub : unitalInr D (b₁ - b₂) = 0 := by rw [map_sub, h, sub_self]
    have hnorm : D.N (1 ⊗ₜ[ℂ] (b₁ - b₂)) = 0 := by
      have hn : ‖unitalInr D (b₁ - b₂)‖ = 0 := by rw [hsub, norm_zero]
      have heq : ‖unitalInr D (b₁ - b₂)‖ = ‖toTensorN D (1 ⊗ₜ[ℂ] (b₁ - b₂))‖ := rfl
      rw [heq, norm_toTensorN] at hn
      exact hn
    have hlt := hpos 1 (b₁ - b₂) one_ne_zero (sub_ne_zero.mpr hne)
    linarith
  refine AddMonoidHomClass.isometry_of_norm (unitalInr D) fun b => ?_
  exact NonUnitalStarAlgHom.norm_map (unitalInr D).toNonUnitalStarAlgHom hinj b

end UnitalTensorWrap

section StateSpaces

/-- Set of states on `E` viewed inside `WeakDual ℝ (selfAdjoint E)`. -/
def StateSet (E : Type*) [CStarAlgebra E] : Set (WeakDual ℝ (selfAdjoint E)) :=
  { L : WeakDual ℝ (selfAdjoint E) | L 1 = 1 ∧ ∀ x : selfAdjoint E, |L x| ≤ ‖x‖ }

noncomputable def stateToStrong {E : Type*} [CStarAlgebra E]
    (L : StateSet E) : selfAdjoint E →L[ℝ] ℝ :=
  (L.1 : selfAdjoint E →ₗ[ℝ] ℝ).mkContinuous 1 fun x => by
    rw [one_mul]
    exact L.2.2 x

noncomputable def stateToPos {E : Type*} [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]
    (L : StateSet E) : E →ₚ[ℂ] ℂ :=
  positiveOfSelfAdjoint (stateToStrong L) L.2.1
    ((stateToStrong L).opNorm_le_bound zero_le_one fun x => by
      rw [one_mul]
      exact L.2.2 x)

lemma stateToPos_apply_sa {E : Type*} [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]
    (L : StateSet E) (x : selfAdjoint E) :
    stateToPos L (x : E) = (L.1 x : ℂ) := by
  have him : saImagPart (x : E) = 0 := by
    ext
    change (2⁻¹ : ℝ) • (-(I • ((x : E) - star (x : E)))) = 0
    simp [x.2.star_eq]
  have hre : saRealPart (x : E) = x := by
    ext
    change (2⁻¹ : ℝ) • ((x : E) + star (x : E)) = x
    simp [x.2.star_eq, ← two_smul ℝ, smul_smul]
  change (stateToStrong L (saRealPart (x : E)) : ℂ) +
    I * (stateToStrong L (saImagPart (x : E)) : ℂ) = (L.1 x : ℂ)
  rw [him, hre, map_zero, Complex.ofReal_zero, mul_zero, add_zero]
  rfl

lemma stateToPos_one {E : Type*} [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]
    (L : StateSet E) : stateToPos L 1 = 1 := by
  have h := stateToPos_apply_sa L (1 : selfAdjoint E)
  rw [show ((1 : selfAdjoint E) : E) = 1 from rfl] at h
  rw [h, L.2.1]
  simp

lemma stateToPos_star {E : Type*} [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]
    (L : StateSet E) (x : E) : stateToPos L (star x) = star (stateToPos L x) := by
  have hdecomp := coe_saRealPart_add_I_smul_saImagPart x
  have h1 : stateToPos L x = (L.1 (saRealPart x) : ℂ) + I * (L.1 (saImagPart x) : ℂ) := rfl
  have hstar : star x = (saRealPart x : E) - I • (saImagPart x : E) := by
    conv_lhs => rw [← hdecomp]
    simp [star_add, star_smul, (saRealPart x).2.star_eq, (saImagPart x).2.star_eq,
      Complex.conj_I, neg_smul, sub_eq_add_neg]
  have h2 : stateToPos L (star x) =
      (L.1 (saRealPart x) : ℂ) - I * (L.1 (saImagPart x) : ℂ) := by
    rw [hstar, map_sub, map_smul, stateToPos_apply_sa, stateToPos_apply_sa, smul_eq_mul]
  rw [h1, h2]
  simp [Complex.conj_I]
  ring

lemma positiveLinearMap_cs {E : Type*} [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]
    (f : E →ₚ[ℂ] ℂ) (x y : E) :
    ‖f (star x * y)‖ ^ 2 ≤ (f (star x * x)).re * (f (star y * y)).re := by
  have hf_star : ∀ z : E, (f (star z * z)).im = 0 ∧ 0 ≤ (f (star z * z)).re := fun z => by
    have h0 := f.map_nonneg (star_mul_self_nonneg z)
    rw [Complex.nonneg_iff] at h0
    exact ⟨h0.2.symm, h0.1⟩
  have hcross : ∀ c : ℂ, 0 ≤ (f (star (x + c • y) * (x + c • y))).re := fun c =>
    (hf_star (x + c • y)).2
  by_cases h0 : f (star x * y) = 0
  · rw [h0, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (hf_star x).2 (hf_star y).2
  · let u : ℂ := star (f (star x * y)) / (‖f (star x * y)‖ : ℂ)
    have hunorm : ‖u‖ = 1 := by
      rw [norm_div, norm_star, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h0)]
    have hu_mul : u * f (star x * y) = (‖f (star x * y)‖ : ℂ) := by
      dsimp [u]
      rw [div_mul_eq_mul_div, Complex.conj_mul']
      norm_cast
      rw [sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h0)]
    have hquad : ∀ t : ℝ, 0 ≤ (f (star x * x)).re + 2 * ‖f (star x * y)‖ * t +
        (f (star y * y)).re * t ^ 2 := fun t => by
      have hpos := hcross ((t : ℂ) * u)
      have hexp : star (x + ((t : ℂ) * u) • y) * (x + ((t : ℂ) * u) • y) =
          star x * x + ((t : ℂ) * u) • (star x * y) +
            star ((t : ℂ) * u) • (star y * x) +
            (star ((t : ℂ) * u) * ((t : ℂ) * u)) • (star y * y) := by
        simp only [star_add, star_smul, add_mul, mul_add, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, smul_add, smul_smul]
        rw [mul_comm ((t : ℂ) * u) (star ((t : ℂ) * u))]
        abel
      have hsyx : f (star y * x) = star (f (star x * y)) := by
        have hsy : star y * x = star (star x * y) := by simp [star_mul]
        have hpol : ∀ w : E, f (star w) = star (f w) := fun w => by
          have h1 : ∀ a : E, 0 ≤ a → f a = star (f a) := fun a ha => by
            have := Complex.nonneg_iff.mp (f.map_nonneg ha)
            exact Complex.ext rfl (by simp [← this.2])
          obtain ⟨v, hv0, _, hv⟩ := CStarAlgebra.exists_sum_four_nonneg w
          rw [hv]
          simp only [star_sum, star_smul, map_sum, map_smul]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hvi : f (v i) = star (f (v i)) := h1 (v i) (hv0 i)
          rw [(hv0 i).isSelfAdjoint.star_eq, ← hvi]
        rw [hsy, hpol]
      have hu1 : star u * u = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunorm]
        norm_num
      have htu : star ((t : ℂ) * u) * ((t : ℂ) * u) = ((t ^ 2 : ℝ) : ℂ) := by
        rw [star_mul, Complex.star_def, Complex.conj_ofReal]
        simp only [Complex.star_def] at hu1 ⊢
        calc ((starRingEnd ℂ) u * (t : ℂ)) * ((t : ℂ) * u)
            = ((t : ℂ) * (t : ℂ)) * ((starRingEnd ℂ) u * u) := by ring
          _ = (t : ℂ) ^ 2 * 1 := by rw [hu1, sq]
          _ = ((t ^ 2 : ℝ) : ℂ) := by rw [mul_one]; norm_cast
      have hcross_term : ((t : ℂ) * u * f (star x * y) +
          star ((t : ℂ) * u) * star (f (star x * y))).re =
          2 * ‖f (star x * y)‖ * t := by
        have h1 : (t : ℂ) * u * f (star x * y) = (t : ℂ) * (u * f (star x * y)) := by ring
        have h2 : star ((t : ℂ) * u) * star (f (star x * y)) =
            star ((t : ℂ) * u * f (star x * y)) := by
          simp only [Complex.star_def, map_mul]
        rw [h2, h1, hu_mul]
        have hr : star ((t : ℂ) * (‖f (star x * y)‖ : ℂ)) =
            ((t * ‖f (star x * y)‖ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]
          exact Complex.conj_ofReal _
        have hl : (t : ℂ) * (‖f (star x * y)‖ : ℂ) = ((t * ‖f (star x * y)‖ : ℝ) : ℂ) := by
          norm_cast
        rw [hr, hl]
        simp [Complex.add_re, Complex.ofReal_re]
        ring
      have hlast : (((t ^ 2 : ℝ) : ℂ) * f (star y * y)).re = (f (star y * y)).re * t ^ 2 := by
        have him0 : (f (star y * y)).im = 0 := (hf_star y).1
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him0]
        ring
      have hre : (f (star (x + ((t : ℂ) * u) • y) * (x + ((t : ℂ) * u) • y))).re =
          (f (star x * x)).re + 2 * ‖f (star x * y)‖ * t + (f (star y * y)).re * t ^ 2 := by
        rw [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul, hsyx, htu]
        simp only [Complex.add_re, smul_eq_mul]
        have hre2 : (↑t * u * f (star x * y)).re +
            (star (↑t * u) * star (f (star x * y))).re = 2 * ‖f (star x * y)‖ * t := by
          rw [← Complex.add_re]
          exact hcross_term
        linarith [hre2, hlast]
      linarith
    have hdisc := discrim_le_zero fun t => by
      have := hquad t
      calc (f (star y * y)).re * (t * t) + 2 * ‖f (star x * y)‖ * t + (f (star x * x)).re
          = (f (star x * x)).re + 2 * ‖f (star x * y)‖ * t + (f (star y * y)).re * t ^ 2 := by
            ring
        _ ≥ 0 := this
    dsimp [discrim] at hdisc
    nlinarith

lemma isCompact_stateSet (E : Type*) [CStarAlgebra E] :
    IsCompact (StateSet E) := by
  have hsub : StateSet E ⊆ WeakDual.polar ℝ (Metric.closedBall (0 : selfAdjoint E) 1) := by
    intro L hL x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Real.norm_eq_abs]
    exact (hL.2 x).trans hx
  have hclosed : IsClosed (StateSet E) := by
    have h1 : IsClosed { L : WeakDual ℝ (selfAdjoint E) | L 1 = 1 } :=
      isClosed_eq (WeakBilin.eval_continuous _ 1) continuous_const
    have h2 : IsClosed { L : WeakDual ℝ (selfAdjoint E) | ∀ x : selfAdjoint E, |L x| ≤ ‖x‖ } := by
      have : { L : WeakDual ℝ (selfAdjoint E) | ∀ x : selfAdjoint E, |L x| ≤ ‖x‖ } =
          ⋂ x : selfAdjoint E, { L : WeakDual ℝ (selfAdjoint E) | |L x| ≤ ‖x‖ } := by
        ext L; simp
      rw [this]
      refine isClosed_iInter fun x => ?_
      exact isClosed_le (continuous_abs.comp (WeakBilin.eval_continuous _ x)) continuous_const
    exact h1.inter h2
  exact (WeakDual.isCompact_polar (𝕜 := ℝ) (E := selfAdjoint E)
    (Metric.closedBall_mem_nhds (0 : selfAdjoint E) zero_lt_one)).of_isClosed_subset hclosed hsub

lemma convex_stateSet (E : Type*) [CStarAlgebra E] : Convex ℝ (StateSet E) := by
  intro L₁ h₁ L₂ h₂ a b ha hb hab
  refine ⟨?_, fun x => ?_⟩
  · change a * L₁ 1 + b * L₂ 1 = 1
    rw [h₁.1, h₂.1]
    linarith
  · change |a * L₁ x + b * L₂ x| ≤ ‖x‖
    calc |a * L₁ x + b * L₂ x|
        ≤ |a * L₁ x| + |b * L₂ x| := abs_add_le _ _
      _ = a * |L₁ x| + b * |L₂ x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * ‖x‖ + b * ‖x‖ := by
          gcongr
          · exact h₁.2 x
          · exact h₂.2 x
      _ = (a + b) * ‖x‖ := by ring
      _ = ‖x‖ := by rw [hab, one_mul]

lemma stateSet_nonempty (E : Type*) [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]
    [Nontrivial E] : (StateSet E).Nonempty := by
  obtain ⟨L, hL1, hLnorm, _⟩ := exists_state_norm_eq (zero_le_one : (0 : E) ≤ 1) one_ne_zero
  refine ⟨StrongDual.toWeakDual L, hL1, fun x => ?_⟩
  calc |L x| = ‖L x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hLnorm (norm_nonneg x)
    _ = ‖x‖ := one_mul _

end StateSpaces

section PureStateExtension

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]

/-- Map on self-adjoint parts induced by a unital *-homomorphism. -/
noncomputable def saMap {E F : Type*} [CStarAlgebra E] [CStarAlgebra F] (φ : E →⋆ₐ[ℂ] F) :
    selfAdjoint E →ₗ[ℝ] selfAdjoint F where
  toFun x := ⟨φ x, x.2.map φ⟩
  map_add' _ _ := by ext; simp [map_add]
  map_smul' r x := by
    ext
    change φ (r • (x : E)) = r • φ (x : E)
    rw [← Complex.coe_smul r (x : E), map_smul, Complex.coe_smul]

lemma saMap_one {E F : Type*} [CStarAlgebra E] [CStarAlgebra F] (φ : E →⋆ₐ[ℂ] F) :
    saMap φ 1 = 1 := by
  ext
  change φ 1 = 1
  exact map_one φ

lemma saMap_apply_le_norm {E F : Type*} [CStarAlgebra E] [CStarAlgebra F] (φ : E →⋆ₐ[ℂ] F)
    (x : selfAdjoint E) : ‖saMap φ x‖ ≤ ‖x‖ := by
  change ‖φ (x : E)‖ ≤ ‖(x : E)‖
  exact NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom (x : E)

noncomputable def saMapL {E F : Type*} [CStarAlgebra E] [CStarAlgebra F] (φ : E →⋆ₐ[ℂ] F) :
    selfAdjoint E →L[ℝ] selfAdjoint F :=
  (saMap φ).mkContinuous 1 fun x => by
    rw [one_mul]
    exact saMap_apply_le_norm φ x

noncomputable def precomposeWeakDual {E F : Type*} [CStarAlgebra E] [CStarAlgebra F]
    (φ : E →⋆ₐ[ℂ] F) : WeakDual ℝ (selfAdjoint F) →L[ℝ] WeakDual ℝ (selfAdjoint E) :=
  let lm : WeakDual ℝ (selfAdjoint F) →ₗ[ℝ] WeakDual ℝ (selfAdjoint E) :=
    { toFun := fun ω => StrongDual.toWeakDual ((ω : selfAdjoint F →L[ℝ] ℝ).comp (saMapL φ))
      map_add' := fun ω₁ ω₂ => DFunLike.ext _ _ fun x => rfl
      map_smul' := fun r ω => DFunLike.ext _ _ fun x => rfl }
  { toLinearMap := lm
    cont := WeakDual.continuous_of_continuous_eval_re fun x => by
      change Continuous fun ω : WeakDual ℝ (selfAdjoint F) => ω (saMapL φ x)
      exact WeakBilin.eval_continuous _ (saMapL φ x) }

/-- Set of state extensions of `φ ∈ StateSet A` to `UnitalTensorN D`. -/
def extStateSet (D : CStarSeminormData A B) (φ : WeakDual ℝ (selfAdjoint A)) :
    Set (WeakDual ℝ (selfAdjoint (UnitalTensorN D))) :=
  { ω ∈ StateSet (UnitalTensorN D) | ∀ a : selfAdjoint A, ω (saMap (unitalInl D) a) = φ a }

lemma extStateSet_nonempty (D : CStarSeminormData A B) [Nontrivial B]
    (hpos : ∀ a : A, ∀ b : B, a ≠ 0 → b ≠ 0 → 0 < D.N (a ⊗ₜ[ℂ] b))
    {φ : WeakDual ℝ (selfAdjoint A)} (hφ : φ ∈ StateSet A) :
    (extStateSet D φ).Nonempty := by
  let S : Submodule ℝ (selfAdjoint (UnitalTensorN D)) :=
    LinearMap.range (saMap (unitalInl D))
  have hiso : Isometry (unitalInl D) := unitalInl_isometry D hpos
  have hinj : Function.Injective (saMap (unitalInl D)) := fun a₁ a₂ h => by
    ext
    exact hiso.injective (congrArg Subtype.val h)
  have hnorm_sa : ∀ a : selfAdjoint A, ‖saMap (unitalInl D) a‖ = ‖a‖ := fun a => by
    change ‖unitalInl D (a : A)‖ = ‖(a : A)‖
    exact hiso.norm_map_of_map_zero (map_zero _) _
  let e : selfAdjoint A ≃ₗ[ℝ] S := LinearEquiv.ofInjective (saMap (unitalInl D)) hinj
  let L₀ : StrongDual ℝ S :=
    ((φ : selfAdjoint A →ₗ[ℝ] ℝ).comp e.symm.toLinearMap).mkContinuous 1 fun y => by
      obtain ⟨a, rfl⟩ := e.surjective y
      have he1 : (e.symm (e a)) = a := e.symm_apply_apply a
      change |φ (e.symm (e a))| ≤ 1 * ‖(e a : selfAdjoint (UnitalTensorN D))‖
      rw [he1, one_mul]
      have hna : ‖(e a : selfAdjoint (UnitalTensorN D))‖ = ‖a‖ := hnorm_sa a
      rw [hna]
      exact hφ.2 a
  obtain ⟨ω, hω_ext, hω_norm⟩ := exists_extension_norm_eq S L₀
  have hω_apply : ∀ a : selfAdjoint A, ω (saMap (unitalInl D) a) = φ a := fun a => by
    have h1 := hω_ext ⟨saMap (unitalInl D) a, a, rfl⟩
    change ω (saMap (unitalInl D) a) = L₀ (e a) at h1
    rw [h1]
    change φ (e.symm (e a)) = φ a
    rw [e.symm_apply_apply]
  refine ⟨StrongDual.toWeakDual ω, ⟨?_, fun z => ?_⟩, hω_apply⟩
  · change ω 1 = 1
    rw [← saMap_one (unitalInl D), hω_apply 1, hφ.1]
  · calc |ω z| = ‖ω z‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ω‖ * ‖z‖ := ω.le_opNorm z
      _ ≤ 1 * ‖z‖ :=
          mul_le_mul_of_nonneg_right
            (hω_norm.trans_le (LinearMap.mkContinuous_norm_le _ zero_le_one _))
            (norm_nonneg z)
      _ = ‖z‖ := one_mul ‖z‖

lemma isCompact_extStateSet (D : CStarSeminormData A B) (φ : WeakDual ℝ (selfAdjoint A)) :
    IsCompact (extStateSet D φ) := by
  have hclosed : IsClosed { ω : WeakDual ℝ (selfAdjoint (UnitalTensorN D)) |
      ∀ a : selfAdjoint A, ω (saMap (unitalInl D) a) = φ a } := by
    have : { ω : WeakDual ℝ (selfAdjoint (UnitalTensorN D)) |
        ∀ a : selfAdjoint A, ω (saMap (unitalInl D) a) = φ a } =
        ⋂ a : selfAdjoint A, { ω : WeakDual ℝ (selfAdjoint (UnitalTensorN D)) |
          ω (saMap (unitalInl D) a) = φ a } := by
      ext ω; simp
    rw [this]
    exact isClosed_iInter fun a => isClosed_eq (WeakBilin.eval_continuous _ _) continuous_const
  exact (isCompact_stateSet (UnitalTensorN D)).inter_right hclosed

lemma convex_extStateSet (D : CStarSeminormData A B) (φ : WeakDual ℝ (selfAdjoint A)) :
    Convex ℝ (extStateSet D φ) := by
  intro ω₁ h₁ ω₂ h₂ s t hs ht hst
  refine ⟨convex_stateSet _ h₁.1 h₂.1 hs ht hst, fun a => ?_⟩
  change s * ω₁ (saMap (unitalInl D) a) + t * ω₂ (saMap (unitalInl D) a) = φ a
  rw [h₁.2 a, h₂.2 a]
  calc s * φ a + t * φ a = (s + t) * φ a := by ring
    _ = φ a := by rw [hst, one_mul]

private lemma cfc_sqrt_mul_sqrt {E : Type*} [CStarAlgebra E] [PartialOrder E] [StarOrderedRing E]
    {x : E} (hx : 0 ≤ x) :
    cfc Real.sqrt x * cfc Real.sqrt x = x := by
  have hcont : ContinuousOn Real.sqrt (spectrum ℝ x) := Real.continuous_sqrt.continuousOn
  have hmul := cfc_mul Real.sqrt Real.sqrt x hcont hcont
  rw [← hmul]
  calc cfc (fun t => Real.sqrt t * Real.sqrt t) x
      = cfc (fun t => t) x := by
        refine cfc_congr fun t ht => ?_
        exact Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hx ht)
    _ = x := cfc_id' ℝ x

private lemma mul_nonneg_comm {D : CStarSeminormData A B} {a : A} {b : B}
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    [PartialOrder (UnitalTensorN D)] [StarOrderedRing (UnitalTensorN D)]
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (0 : UnitalTensorN D) ≤ unitalInl D a * unitalInr D b := by
  let r := cfc Real.sqrt a
  let s := cfc Real.sqrt b
  have hr_sa : IsSelfAdjoint r := IsSelfAdjoint.cfc
  have hs_sa : IsSelfAdjoint s := IsSelfAdjoint.cfc
  have hsq : star (unitalInl D r * unitalInr D s) * (unitalInl D r * unitalInr D s) =
      unitalInl D a * unitalInr D b := by
    have hcomm : unitalInr D s * unitalInl D r = unitalInl D r * unitalInr D s := by
      rw [unitalInr_mul_unitalInl, unitalInl_mul_unitalInr]
    calc star (unitalInl D r * unitalInr D s) * (unitalInl D r * unitalInr D s)
        = (star (unitalInr D s) * star (unitalInl D r)) * (unitalInl D r * unitalInr D s) := by
          rw [star_mul]
      _ = (unitalInr D s * unitalInl D r) * (unitalInl D r * unitalInr D s) := by
          rw [← map_star, hs_sa.star_eq, ← map_star, hr_sa.star_eq]
      _ = (unitalInl D r * unitalInr D s) * (unitalInl D r * unitalInr D s) := by rw [hcomm]
      _ = (unitalInl D r * (unitalInr D s * unitalInl D r)) * unitalInr D s := by noncomm_ring
      _ = (unitalInl D r * (unitalInl D r * unitalInr D s)) * unitalInr D s := by rw [hcomm]
      _ = (unitalInl D r * unitalInl D r) * (unitalInr D s * unitalInr D s) := by noncomm_ring
      _ = unitalInl D a * unitalInr D b := by
          rw [← map_mul, ← map_mul, cfc_sqrt_mul_sqrt ha, cfc_sqrt_mul_sqrt hb]
  rw [← hsq]
  exact star_mul_self_nonneg _

lemma pure_state_factorization (D : CStarSeminormData A B)
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    [PartialOrder (UnitalTensorN D)] [StarOrderedRing (UnitalTensorN D)]
    {φ : WeakDual ℝ (selfAdjoint A)} (hφ : φ ∈ Set.extremePoints ℝ (StateSet A))
    {ω : WeakDual ℝ (selfAdjoint (UnitalTensorN D))} (hω : ω ∈ extStateSet D φ)
    (a : A) (b : B) :
    stateToPos ⟨ω, hω.1⟩ (toUnitalTensor D (a ⊗ₜ[ℂ] b)) =
      stateToPos ⟨φ, hφ.1⟩ a * stateToPos ⟨ω, hω.1⟩ (unitalInr D b) := by
  let f : UnitalTensorN D →ₚ[ℂ] ℂ := stateToPos ⟨ω, hω.1⟩
  let fA : A →ₚ[ℂ] ℂ := stateToPos ⟨φ, hφ.1⟩
  have hunit : ∀ b₀ : B, 0 ≤ b₀ → b₀ ≤ 1 →
      ∀ x : selfAdjoint A,
        (f (unitalInl D (x : A) * unitalInr D b₀)).re = (f (unitalInr D b₀)).re * φ x := by
    intro b₀ hb0 hb1 x
    have hf_sa : ∀ z : UnitalTensorN D, IsSelfAdjoint z →
        (f z).im = 0 ∧ (f z = ((f z).re : ℂ)) := fun z hz => by
      have him : saImagPart z = 0 := by
        ext
        change (2⁻¹ : ℝ) • (-(I • (z - star z))) = 0
        simp [hz.star_eq]
      have hre : saRealPart z = ⟨z, hz⟩ := by
        ext
        change (2⁻¹ : ℝ) • (z + star z) = z
        simp [hz.star_eq, ← two_smul ℝ, smul_smul]
      have hval : f z = (ω (saRealPart z) : ℂ) := by
        change (stateToStrong ⟨ω, hω.1⟩ (saRealPart z) : ℂ) +
          I * (stateToStrong ⟨ω, hω.1⟩ (saImagPart z) : ℂ) = _
        rw [him, map_zero, Complex.ofReal_zero, mul_zero, add_zero]
        rfl
      rw [hval]
      exact ⟨by simp, by simp⟩
    have hb0_im : (f (unitalInr D b₀)).im = 0 :=
      (hf_sa _ (hb0.isSelfAdjoint.map (unitalInr D))).1
    let t : ℝ := (f (unitalInr D b₀)).re
    have ht0 : 0 ≤ t := (Complex.nonneg_iff.mp (f.map_nonneg
      (by simpa only [map_zero] using OrderHomClass.mono (unitalInr D) hb0))).1
    have ht1 : t ≤ 1 := by
      have hle : f (unitalInr D b₀) ≤ f 1 :=
        f.monotone (by simpa [map_one] using OrderHomClass.mono (unitalInr D) hb1)
      have h1 : f 1 = 1 := stateToPos_one ⟨ω, hω.1⟩
      rw [h1] at hle
      exact (Complex.le_def.mp hle).1
    by_cases ht_zero : t = 0
    · change (f (unitalInl D (x : A) * unitalInr D b₀)).re = t * φ x
      rw [ht_zero, zero_mul]
      have hfb0 : f (unitalInr D b₀) = 0 := Complex.ext ht_zero hb0_im
      -- Actually use `(x, unitalInr √b₀)` with `cs`!
      let sb₀ := cfc Real.sqrt b₀
      have hsb0_sa : IsSelfAdjoint sb₀ := IsSelfAdjoint.cfc
      have hcs := positiveLinearMap_cs f
        (unitalInl D (x : A) * unitalInr D sb₀) (unitalInr D sb₀)
      have hmul_lhs : star (unitalInl D (x : A) * unitalInr D sb₀) * (unitalInr D sb₀) =
          unitalInl D (x : A) * unitalInr D b₀ := by
        have hcomm : unitalInr D sb₀ * unitalInl D (x : A) =
            unitalInl D (x : A) * unitalInr D sb₀ := by
          rw [unitalInr_mul_unitalInl, unitalInl_mul_unitalInr]
        calc star (unitalInl D (x : A) * unitalInr D sb₀) * (unitalInr D sb₀)
            = (unitalInr D sb₀ * unitalInl D (x : A)) * unitalInr D sb₀ := by
              rw [star_mul, ← map_star, ← map_star, x.2.star_eq, hsb0_sa.star_eq]
          _ = unitalInl D (x : A) * (unitalInr D sb₀ * unitalInr D sb₀) := by
              rw [hcomm, mul_assoc]
          _ = unitalInl D (x : A) * unitalInr D b₀ := by
              rw [← map_mul, cfc_sqrt_mul_sqrt hb0]
      have hmul_rhs : star (unitalInr D sb₀) * unitalInr D sb₀ = unitalInr D b₀ := by
        rw [← map_star, hsb0_sa.star_eq, ← map_mul, cfc_sqrt_mul_sqrt hb0]
      rw [hmul_lhs, hmul_rhs, hfb0, Complex.zero_re, mul_zero] at hcs
      have hnorm0 : f (unitalInl D (x : A) * unitalInr D b₀) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
      rw [hnorm0, Complex.zero_re]
    · by_cases ht_one : t = 1
      · change (f (unitalInl D (x : A) * unitalInr D b₀)).re = t * φ x
        rw [ht_one, one_mul]
        have hb0' : 0 ≤ 1 - b₀ := sub_nonneg.mpr hb1
        have hfb0' : f (unitalInr D (1 - b₀)) = 0 := by
          have h1 : f (unitalInr D (1 - b₀)) = 1 - f (unitalInr D b₀) := by
            rw [map_sub, map_one, map_sub f, show f 1 = 1 from stateToPos_one ⟨ω, hω.1⟩]
          have him' : (f (unitalInr D (1 - b₀))).im = 0 :=
            (hf_sa _ (hb0'.isSelfAdjoint.map (unitalInr D))).1
          have ht1' : (f (unitalInr D b₀)).re = 1 := ht_one
          rw [h1]
          exact Complex.ext (by simp [ht1']) (by simp [hb0_im])
        let sb₀' := cfc Real.sqrt (1 - b₀)
        have hsb0'_sa : IsSelfAdjoint sb₀' := IsSelfAdjoint.cfc
        have hcs := positiveLinearMap_cs f
          (unitalInl D (x : A) * unitalInr D sb₀') (unitalInr D sb₀')
        have hmul_lhs : star (unitalInl D (x : A) * unitalInr D sb₀') * (unitalInr D sb₀') =
            unitalInl D (x : A) * unitalInr D (1 - b₀) := by
          have hcomm : unitalInr D sb₀' * unitalInl D (x : A) =
              unitalInl D (x : A) * unitalInr D sb₀' := by
            rw [unitalInr_mul_unitalInl, unitalInl_mul_unitalInr]
          calc star (unitalInl D (x : A) * unitalInr D sb₀') * (unitalInr D sb₀')
              = (unitalInr D sb₀' * unitalInl D (x : A)) * unitalInr D sb₀' := by
                rw [star_mul, ← map_star, ← map_star, x.2.star_eq, hsb0'_sa.star_eq]
            _ = unitalInl D (x : A) * (unitalInr D sb₀' * unitalInr D sb₀') := by
                rw [hcomm, mul_assoc]
            _ = unitalInl D (x : A) * unitalInr D (1 - b₀) := by
                rw [← map_mul, cfc_sqrt_mul_sqrt hb0']
        have hmul_rhs : star (unitalInr D sb₀') * unitalInr D sb₀' = unitalInr D (1 - b₀) := by
          rw [← map_star, hsb0'_sa.star_eq, ← map_mul, cfc_sqrt_mul_sqrt hb0']
        rw [hmul_lhs, hmul_rhs, hfb0', Complex.zero_re, mul_zero] at hcs
        have h0' : f (unitalInl D (x : A) * unitalInr D (1 - b₀)) = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
        have hsplit : unitalInl D (x : A) * unitalInr D b₀ =
            unitalInl D (x : A) - unitalInl D (x : A) * unitalInr D (1 - b₀) := by
          rw [map_sub, map_one, mul_sub, mul_one, sub_sub_cancel]
        rw [hsplit, map_sub, h0', sub_zero]
        have hx_eq : f (unitalInl D (x : A)) = (φ x : ℂ) := by
          have := stateToPos_apply_sa ⟨ω, hω.1⟩ (saMap (unitalInl D) x)
          change f (unitalInl D (x : A)) = (ω (saMap (unitalInl D) x) : ℂ) at this
          rw [this, hω.2 x]
        rw [hx_eq, Complex.ofReal_re]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
        have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht_one)
        let gFun : selfAdjoint A → ℝ := fun y => (f (unitalInl D (y : A) * unitalInr D b₀)).re
        have hg_lin : ∀ y₁ y₂ : selfAdjoint A, gFun (y₁ + y₂) = gFun y₁ + gFun y₂ := fun y₁ y₂ => by
          dsimp [gFun]
          simp [map_add, add_mul]
        have hg_smul : ∀ (r : ℝ) (y : selfAdjoint A), gFun (r • y) = r * gFun y := fun r y => by
          dsimp [gFun]
          have h1 : (r • (y : A)) = (r : ℂ) • (y : A) := (Complex.coe_smul r (y : A)).symm
          change (f (unitalInl D (r • (y : A)) * unitalInr D b₀)).re = _
          rw [h1, map_smul, Algebra.smul_mul_assoc, map_smul, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hg_nonneg : ∀ y : selfAdjoint A, 0 ≤ (y : A) → 0 ≤ gFun y := by
          intro y hy
          have hnn : (0 : UnitalTensorN D) ≤ unitalInl D (y : A) * unitalInr D b₀ :=
            mul_nonneg_comm hy hb0
          exact (Complex.nonneg_iff.mp (f.map_nonneg hnn)).1
        have hg_le : ∀ y : selfAdjoint A, 0 ≤ (y : A) → gFun y ≤ φ y := by
          intro y hy
          have hnn : (0 : UnitalTensorN D) ≤ unitalInl D (y : A) * unitalInr D (1 - b₀) :=
            mul_nonneg_comm hy (sub_nonneg.mpr hb1)
          have h0 : 0 ≤ (f (unitalInl D (y : A) * unitalInr D (1 - b₀))).re :=
            (Complex.nonneg_iff.mp (f.map_nonneg hnn)).1
          have hsplit : unitalInl D (y : A) * unitalInr D (1 - b₀) =
              unitalInl D (y : A) - unitalInl D (y : A) * unitalInr D b₀ := by
            rw [map_sub, map_one, mul_sub, mul_one]
          have hy_eq : (f (unitalInl D (y : A))).re = φ y := by
            have := stateToPos_apply_sa ⟨ω, hω.1⟩ (saMap (unitalInl D) y)
            change f (unitalInl D (y : A)) = (ω (saMap (unitalInl D) y) : ℂ) at this
            rw [this, hω.2 y, Complex.ofReal_re]
          rw [hsplit, map_sub, Complex.sub_re, hy_eq] at h0
          change (f (unitalInl D (y : A) * unitalInr D b₀)).re ≤ φ y
          linarith
        have hg_abs : ∀ y : selfAdjoint A, |gFun y| ≤ ‖y‖ := fun y => by
          let cy : selfAdjoint A := ‖y‖ • 1 - y
          let dy : selfAdjoint A := ‖y‖ • 1 + y
          have hcy0 : 0 ≤ (cy : A) := by
            change 0 ≤ ‖(y : A)‖ • (1 : A) - (y : A)
            rw [sub_nonneg, ← Algebra.algebraMap_eq_smul_one]
            exact y.2.le_algebraMap_norm_self
          have hdy0 : 0 ≤ (dy : A) := by
            change 0 ≤ ‖(y : A)‖ • (1 : A) + (y : A)
            rw [← Algebra.algebraMap_eq_smul_one]
            have hny := y.2.neg.le_algebraMap_norm_self
            rw [norm_neg, ← sub_nonneg, sub_neg_eq_add] at hny
            exact hny
          have hg1 : gFun cy ≤ φ cy := hg_le cy hcy0
          have hg2 : gFun dy ≤ φ dy := hg_le dy hdy0
          have h1nonneg : 0 ≤ gFun cy := hg_nonneg cy hcy0
          have h2nonneg : 0 ≤ gFun dy := hg_nonneg dy hdy0
          have hφ_le : |φ y| ≤ ‖y‖ := hφ.1.2 y
          rw [abs_le] at hφ_le ⊢
          have hcy_eq : gFun cy = ‖y‖ * t - gFun y := by
            have : gFun (‖y‖ • (1 : selfAdjoint A) - y) =
                gFun (‖y‖ • (1 : selfAdjoint A)) - gFun y := by
              rw [sub_eq_add_neg, hg_lin]
              have hneg : gFun (-y) = -gFun y := by
                have := hg_smul (-1) y
                simpa using this
              rw [hneg, sub_eq_add_neg]
            rw [show cy = ‖y‖ • 1 - y from rfl, this, hg_smul]
            simp [gFun, t]
          have hdy_eq : gFun dy = ‖y‖ * t + gFun y := by
            rw [show dy = ‖y‖ • 1 + y from rfl, hg_lin, hg_smul]
            simp [gFun, t]
          have hφcy : φ cy = ‖y‖ - φ y := by simp [cy, map_sub, map_smul, hφ.1.1]
          have hφdy : φ dy = ‖y‖ + φ y := by simp [dy, map_add, map_smul, hφ.1.1]
          constructor
          · linarith [hdy_eq, h2nonneg, hφ_le.1, ht0]
          · linarith [hcy_eq, h1nonneg, hφ_le.2, ht0]
        let gLM : StrongDual ℝ (selfAdjoint A) :=
          ({ toFun := gFun
             map_add' := hg_lin
             map_smul' := hg_smul } : selfAdjoint A →ₗ[ℝ] ℝ).mkContinuous 1 fun y => by
            rw [one_mul]; exact hg_abs y
        let ψ₁ : WeakDual ℝ (selfAdjoint A) := StrongDual.toWeakDual (t⁻¹ • gLM)
        let ψ₂ : WeakDual ℝ (selfAdjoint A) :=
          StrongDual.toWeakDual ((1 - t)⁻¹ • (stateToStrong ⟨φ, hφ.1⟩ - gLM))
        have hψ₁ : ψ₁ ∈ StateSet A := by
          refine ⟨?_, fun y => ?_⟩
          · change t⁻¹ * gFun 1 = 1
            have hg1 : gFun 1 = t := by simp [gFun, t]
            rw [hg1, inv_mul_cancel₀ ht_pos.ne']
          · have hcy : 0 ≤ (‖y‖ • (1 : selfAdjoint A) - y : A) := by
              change 0 ≤ ‖(y : A)‖ • (1 : A) - (y : A)
              rw [sub_nonneg, ← Algebra.algebraMap_eq_smul_one]
              exact y.2.le_algebraMap_norm_self
            have hdy : 0 ≤ (‖y‖ • (1 : selfAdjoint A) + y : A) := by
              change 0 ≤ ‖(y : A)‖ • (1 : A) + (y : A)
              rw [← Algebra.algebraMap_eq_smul_one]
              have hny := y.2.neg.le_algebraMap_norm_self
              rw [norm_neg, ← sub_nonneg, sub_neg_eq_add] at hny
              exact hny
            have hgn1 : 0 ≤ gFun (‖y‖ • 1 - y) := hg_nonneg _ hcy
            have hgn2 : 0 ≤ gFun (‖y‖ • 1 + y) := hg_nonneg _ hdy
            have h1' : gFun (‖y‖ • 1 - y) = ‖y‖ * t - gFun y := by
              rw [sub_eq_add_neg, hg_lin, hg_smul]
              have hneg : gFun (-y) = -gFun y := by
                have := hg_smul (-1) y
                simpa using this
              rw [hneg]
              simp [gFun, t, sub_eq_add_neg]
            have h2' : gFun (‖y‖ • 1 + y) = ‖y‖ * t + gFun y := by
              rw [hg_lin, hg_smul]
              simp [gFun, t]
            change |t⁻¹ * gFun y| ≤ ‖y‖
            have habs : |gFun y| ≤ ‖y‖ * t := abs_le.mpr ⟨by linarith, by linarith⟩
            calc |t⁻¹ * gFun y| = t⁻¹ * |gFun y| := by
                  rw [abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
              _ ≤ t⁻¹ * (‖y‖ * t) := mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr ht_pos.le)
              _ = ‖y‖ := by field_simp [ht_pos.ne']
        have hψ₂ : ψ₂ ∈ StateSet A := by
          refine ⟨?_, fun y => ?_⟩
          · change (1 - t)⁻¹ * (φ 1 - gFun 1) = 1
            have hg1 : gFun 1 = t := by simp [gFun, t]
            rw [hφ.1.1, hg1, inv_mul_cancel₀ h1t_pos.ne']
          · have hcy : 0 ≤ (‖y‖ • (1 : selfAdjoint A) - y : A) := by
              change 0 ≤ ‖(y : A)‖ • (1 : A) - (y : A)
              rw [sub_nonneg, ← Algebra.algebraMap_eq_smul_one]
              exact y.2.le_algebraMap_norm_self
            have hdy : 0 ≤ (‖y‖ • (1 : selfAdjoint A) + y : A) := by
              change 0 ≤ ‖(y : A)‖ • (1 : A) + (y : A)
              rw [← Algebra.algebraMap_eq_smul_one]
              have hny := y.2.neg.le_algebraMap_norm_self
              rw [norm_neg, ← sub_nonneg, sub_neg_eq_add] at hny
              exact hny
            have h1' : gFun (‖y‖ • 1 - y) ≤ φ (‖y‖ • 1 - y) := hg_le _ hcy
            have h2' : gFun (‖y‖ • 1 + y) ≤ φ (‖y‖ • 1 + y) := hg_le _ hdy
            have he1 : gFun (‖y‖ • 1 - y) = ‖y‖ * t - gFun y := by
              rw [sub_eq_add_neg, hg_lin, hg_smul]
              have hneg : gFun (-y) = -gFun y := by
                have := hg_smul (-1) y
                simpa using this
              rw [hneg]
              simp [gFun, t, sub_eq_add_neg]
            have he2 : gFun (‖y‖ • 1 + y) = ‖y‖ * t + gFun y := by
              rw [hg_lin, hg_smul]
              simp [gFun, t]
            have hp1 : φ (‖y‖ • 1 - y) = ‖y‖ - φ y := by simp [map_sub, map_smul, hφ.1.1]
            have hp2 : φ (‖y‖ • 1 + y) = ‖y‖ + φ y := by simp [map_add, map_smul, hφ.1.1]
            change |(1 - t)⁻¹ * (φ y - gFun y)| ≤ ‖y‖
            have habs : |φ y - gFun y| ≤ ‖y‖ * (1 - t) :=
              abs_le.mpr ⟨by linarith, by linarith⟩
            calc |(1 - t)⁻¹ * (φ y - gFun y)| = (1 - t)⁻¹ * |φ y - gFun y| := by
                  rw [abs_mul, abs_of_pos (inv_pos.mpr h1t_pos)]
              _ ≤ (1 - t)⁻¹ * (‖y‖ * (1 - t)) :=
                  mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr h1t_pos.le)
              _ = ‖y‖ := by field_simp [h1t_pos.ne']
        have hconv : φ = t • ψ₁ + (1 - t) • ψ₂ := by
          refine DFunLike.ext _ _ fun y => ?_
          change φ y = t * (t⁻¹ * gFun y) + (1 - t) * ((1 - t)⁻¹ * (φ y - gFun y))
          field_simp [ht_pos.ne', h1t_pos.ne']
          ring
        have hmem_seg : φ ∈ openSegment ℝ ψ₁ ψ₂ := ⟨t, 1 - t, ht_pos, h1t_pos, by ring, hconv.symm⟩
        have hψ₁_eq : ψ₁ = φ := hφ.2 hψ₁ hψ₂ hmem_seg
        have hx1 := congrFun (congrArg DFunLike.coe hψ₁_eq) x
        change t⁻¹ * gFun x = φ x at hx1
        have hgx : gFun x = t * φ x := by
          calc gFun x = t * (t⁻¹ * gFun x) := by rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
            _ = t * φ x := by rw [hx1]
        exact hgx
  have hnonneg_b : ∀ b₀ : B, 0 ≤ b₀ → ∀ x : selfAdjoint A,
      f (unitalInl D (x : A) * unitalInr D b₀) = (φ x : ℂ) * f (unitalInr D b₀) := by
    intro b₀ hb0 x
    let c : ℝ := ‖b₀‖ + 1
    have hc : 0 < c := by positivity
    let b₁ : B := c⁻¹ • b₀
    have hb1_0 : 0 ≤ b₁ := smul_nonneg (inv_nonneg.mpr hc.le) hb0
    have hb1_1 : b₁ ≤ 1 := by
      have hle : b₀ ≤ algebraMap ℝ B ‖b₀‖ := hb0.isSelfAdjoint.le_algebraMap_norm_self
      have hle' : b₀ ≤ algebraMap ℝ B c := hle.trans (by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact smul_le_smul_of_nonneg_right (by linarith) zero_le_one)
      calc b₁ = c⁻¹ • b₀ := rfl
        _ ≤ c⁻¹ • algebraMap ℝ B c := smul_le_smul_of_nonneg_left hle' (inv_nonneg.mpr hc.le)
        _ = 1 := by
            rw [Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    have hre_eq := hunit b₁ hb1_0 hb1_1 x
    have hb1_sa : IsSelfAdjoint b₁ := hb1_0.isSelfAdjoint
    have hcomm_sa : IsSelfAdjoint (unitalInl D (x : A) * unitalInr D b₁) := by
      change star (unitalInl D (x : A) * unitalInr D b₁) = unitalInl D (x : A) * unitalInr D b₁
      rw [star_mul, ← map_star, ← map_star, x.2.star_eq, hb1_sa.star_eq,
        unitalInr_mul_unitalInl, unitalInl_mul_unitalInr]
    have him1 : (f (unitalInl D (x : A) * unitalInr D b₁)).im = 0 := by
      have hval := stateToPos_apply_sa ⟨ω, hω.1⟩ ⟨_, hcomm_sa⟩
      change f (unitalInl D (x : A) * unitalInr D b₁) = _ at hval
      rw [hval]
      simp
    have him2 : (f (unitalInr D b₁)).im = 0 := by
      have hval := stateToPos_apply_sa ⟨ω, hω.1⟩ ⟨_, hb1_sa.map (unitalInr D)⟩
      change f (unitalInr D b₁) = _ at hval
      rw [hval]
      simp
    have hb1_eq : f (unitalInl D (x : A) * unitalInr D b₁) = (φ x : ℂ) * f (unitalInr D b₁) := by
      apply Complex.ext
      · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
        exact hre_eq
      · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him1, him2,
          mul_zero]
    have hb0_smul : b₀ = (c : ℂ) • b₁ := by
      rw [Complex.coe_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    have hb0_eq : unitalInr D b₀ = (c : ℂ) • unitalInr D b₁ := by
      rw [hb0_smul, map_smul]
    have hfl : f ((c : ℂ) • (unitalInl D (x : A) * unitalInr D b₁)) =
        (c : ℂ) * f (unitalInl D (x : A) * unitalInr D b₁) := by
      rw [map_smul, smul_eq_mul]
    have hfr : f ((c : ℂ) • unitalInr D b₁) = (c : ℂ) * f (unitalInr D b₁) := by
      rw [map_smul, smul_eq_mul]
    rw [hb0_eq, mul_smul_comm, hfl, hfr, hb1_eq]
    ring
  have hall_b : ∀ (b' : B) (x : selfAdjoint A),
      f (unitalInl D (x : A) * unitalInr D b') = (φ x : ℂ) * f (unitalInr D b') := fun b' x => by
    obtain ⟨v, hv0, _, hv⟩ := CStarAlgebra.exists_sum_four_nonneg b'
    rw [hv, map_sum, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      hnonneg_b (v i) (hv0 i) x]
    ring
  rw [← unitalInl_mul_unitalInr]
  have hdecomp := coe_saRealPart_add_I_smul_saImagPart a
  conv_lhs => rw [← hdecomp]
  conv_rhs => rw [← hdecomp]
  rw [map_add, map_smul, add_mul, Algebra.smul_mul_assoc, map_add, map_smul, smul_eq_mul,
    map_add, map_smul, smul_eq_mul, add_mul]
  rw [hall_b b (saRealPart a), hall_b b (saImagPart a)]
  have h1 : fA ((saRealPart a : A)) = (φ (saRealPart a) : ℂ) := stateToPos_apply_sa ⟨φ, hφ.1⟩ _
  have h2 : fA ((saImagPart a : A)) = (φ (saImagPart a) : ℂ) := stateToPos_apply_sa ⟨φ, hφ.1⟩ _
  rw [h1, h2]
  ring

end PureStateExtension

section RightRestriction

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]

/-- Restrictions of state extensions of `φ` to `B`. -/
def resRightSet (D : CStarSeminormData A B) (φ : WeakDual ℝ (selfAdjoint A)) :
    Set (WeakDual ℝ (selfAdjoint B)) :=
  precomposeWeakDual (unitalInr D) '' extStateSet D φ

lemma resRightSet_subset (D : CStarSeminormData A B) (φ : WeakDual ℝ (selfAdjoint A)) :
    resRightSet D φ ⊆ StateSet B := by
  rintro ψ ⟨ω, hω, rfl⟩
  refine ⟨?_, fun y => ?_⟩
  · change ω (saMap (unitalInr D) 1) = 1
    rw [saMap_one, hω.1.1]
  · change |ω (saMap (unitalInr D) y)| ≤ ‖y‖
    exact (hω.1.2 _).trans (saMap_apply_le_norm (unitalInr D) y)

lemma isCompact_resRightSet (D : CStarSeminormData A B) (φ : WeakDual ℝ (selfAdjoint A)) :
    IsCompact (resRightSet D φ) :=
  (isCompact_extStateSet D φ).image (precomposeWeakDual (unitalInr D)).continuous

lemma convex_resRightSet (D : CStarSeminormData A B) (φ : WeakDual ℝ (selfAdjoint A)) :
    Convex ℝ (resRightSet D φ) :=
  (convex_extStateSet D φ).linear_image (precomposeWeakDual (unitalInr D)).toLinearMap

lemma resRightSet_nonempty (D : CStarSeminormData A B) [Nontrivial B]
    (hpos : ∀ a : A, ∀ b : B, a ≠ 0 → b ≠ 0 → 0 < D.N (a ⊗ₜ[ℂ] b))
    {φ : WeakDual ℝ (selfAdjoint A)} (hφ : φ ∈ StateSet A) :
    (resRightSet D φ).Nonempty :=
  (extStateSet_nonempty D hpos hφ).image _

lemma resRightSet_conj (D : CStarSeminormData A B)
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    [PartialOrder (UnitalTensorN D)] [StarOrderedRing (UnitalTensorN D)]
    {φ : WeakDual ℝ (selfAdjoint A)} (hφ : φ ∈ Set.extremePoints ℝ (StateSet A))
    {ψ : WeakDual ℝ (selfAdjoint B)} (hψ : ψ ∈ resRightSet D φ)
    {b : B} (hbpos : 0 < (stateToPos ⟨ψ, resRightSet_subset D φ hψ⟩ (star b * b)).re) :
    ∃ ψ' ∈ resRightSet D φ, ∀ x : selfAdjoint B,
      ψ' x = (stateToPos ⟨ψ, resRightSet_subset D φ hψ⟩ (star b * (x : B) * b)).re /
        (stateToPos ⟨ψ, resRightSet_subset D φ hψ⟩ (star b * b)).re := by
  rcases hψ with ⟨ω, hω, rfl⟩
  let r : ℝ := (stateToPos ⟨ω, hω.1⟩ (unitalInr D (star b * b))).re
  have hr_eq : r = (stateToPos ⟨precomposeWeakDual (unitalInr D) ω,
      resRightSet_subset D φ ⟨ω, hω, rfl⟩⟩ (star b * b)).re := by
    have hsa : IsSelfAdjoint (star b * b) := (star_mul_self_nonneg b).isSelfAdjoint
    have h1 := stateToPos_apply_sa ⟨ω, hω.1⟩ (saMap (unitalInr D) ⟨star b * b, hsa⟩)
    have h2 := stateToPos_apply_sa ⟨precomposeWeakDual (unitalInr D) ω,
      resRightSet_subset D φ ⟨ω, hω, rfl⟩⟩ ⟨star b * b, hsa⟩
    change stateToPos ⟨ω, hω.1⟩ (unitalInr D (star b * b)) = _ at h1
    change stateToPos ⟨precomposeWeakDual (unitalInr D) ω, _⟩ (star b * b) = _ at h2
    dsimp [r]
    rw [h1, h2]
    rfl
  have hr_pos : 0 < r := hr_eq.symm ▸ hbpos
  let f : UnitalTensorN D →ₚ[ℂ] ℂ := stateToPos ⟨ω, hω.1⟩
  let w : UnitalTensorN D := unitalInr D b
  let ω'Fun : selfAdjoint (UnitalTensorN D) → ℝ := fun z =>
    (f (star w * (z : UnitalTensorN D) * w)).re / r
  have hω'_lin : ∀ z₁ z₂, ω'Fun (z₁ + z₂) = ω'Fun z₁ + ω'Fun z₂ := fun z₁ z₂ => by
    dsimp [ω'Fun]
    simp [map_add, mul_add, add_mul, add_div]
  have hω'_smul : ∀ (c : ℝ) (z : selfAdjoint (UnitalTensorN D)),
      ω'Fun (c • z) = c * ω'Fun z := fun c z => by
    dsimp [ω'Fun]
    have h1 : c • (z : UnitalTensorN D) = (c : ℂ) • (z : UnitalTensorN D) :=
      (Complex.coe_smul c (z : UnitalTensorN D)).symm
    change (f (star w * (c • (z : UnitalTensorN D)) * w)).re / r = _
    rw [h1, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, map_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_div_assoc]
  have hω'_nonneg : ∀ z : selfAdjoint (UnitalTensorN D),
      0 ≤ (z : UnitalTensorN D) → 0 ≤ ω'Fun z := fun z hz => by
    have hconj : 0 ≤ star w * (z : UnitalTensorN D) * w :=
      star_left_conjugate_nonneg hz w
    have hre : 0 ≤ (f (star w * (z : UnitalTensorN D) * w)).re :=
      (Complex.nonneg_iff.mp (f.map_nonneg hconj)).1
    exact div_nonneg hre hr_pos.le
  have hω'_one : ω'Fun 1 = 1 := by
    dsimp [ω'Fun, r, w]
    change (f (star (unitalInr D b) * 1 * unitalInr D b)).re /
      (f (unitalInr D (star b * b))).re = 1
    rw [mul_one, ← map_star, ← map_mul]
    exact div_self hr_pos.ne'
  have hω'_abs : ∀ z : selfAdjoint (UnitalTensorN D), |ω'Fun z| ≤ ‖z‖ := fun z => by
    have h1 : 0 ≤ ω'Fun (‖z‖ • 1 - z) := by
      apply hω'_nonneg
      change 0 ≤ ‖(z : UnitalTensorN D)‖ • (1 : UnitalTensorN D) - (z : UnitalTensorN D)
      rw [sub_nonneg, ← Algebra.algebraMap_eq_smul_one]
      exact z.2.le_algebraMap_norm_self
    have h2 : 0 ≤ ω'Fun (‖z‖ • 1 + z) := by
      apply hω'_nonneg
      change 0 ≤ ‖(z : UnitalTensorN D)‖ • (1 : UnitalTensorN D) + (z : UnitalTensorN D)
      rw [← Algebra.algebraMap_eq_smul_one]
      have hny := z.2.neg.le_algebraMap_norm_self
      rw [norm_neg, ← sub_nonneg, sub_neg_eq_add] at hny
      exact hny
    have e1 : ω'Fun (‖z‖ • 1 - z) = ‖z‖ - ω'Fun z := by
      rw [sub_eq_add_neg, hω'_lin]
      have hneg : ω'Fun (-z) = -ω'Fun z := by simpa using hω'_smul (-1) z
      rw [hneg, hω'_smul, hω'_one, mul_one, sub_eq_add_neg]
    have e2 : ω'Fun (‖z‖ • 1 + z) = ‖z‖ + ω'Fun z := by
      rw [hω'_lin, hω'_smul, hω'_one, mul_one]
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  let ω'Strong : StrongDual ℝ (selfAdjoint (UnitalTensorN D)) :=
    ({ toFun := ω'Fun
       map_add' := hω'_lin
       map_smul' := hω'_smul } : selfAdjoint (UnitalTensorN D) →ₗ[ℝ] ℝ).mkContinuous 1 fun z => by
      rw [one_mul]; exact hω'_abs z
  let ω' : WeakDual ℝ (selfAdjoint (UnitalTensorN D)) := StrongDual.toWeakDual ω'Strong
  have hω'_mem : ω' ∈ extStateSet D φ := by
    refine ⟨⟨hω'_one, hω'_abs⟩, fun a => ?_⟩
    change (f (star w * unitalInl D (a : A) * w)).re / r = φ a
    have hcomm : star w * unitalInl D (a : A) * w =
        toUnitalTensor D ((a : A) ⊗ₜ[ℂ] (star b * b)) := by
      have hw : star w = unitalInr D (star b) := (map_star (unitalInr D) b).symm
      rw [hw, unitalInr_mul_unitalInl]
      have h1 : toUnitalTensor D ((a : A) ⊗ₜ[ℂ] star b) * unitalInr D b =
          (unitalInl D (a : A) * unitalInr D (star b)) * unitalInr D b := by
        rw [unitalInl_mul_unitalInr]
      rw [h1, mul_assoc, ← map_mul, unitalInl_mul_unitalInr]
    rw [hcomm, pure_state_factorization D hφ hω (a : A) (star b * b)]
    have hfa : stateToPos ⟨φ, hφ.1⟩ (a : A) = (φ a : ℂ) := stateToPos_apply_sa ⟨φ, hφ.1⟩ a
    have hfb_im : (f (unitalInr D (star b * b))).im = 0 := by
      have := Complex.nonneg_iff.mp (f.map_nonneg
        (by simpa only [map_zero] using OrderHomClass.mono (unitalInr D) (star_mul_self_nonneg b)))
      exact this.2.symm
    change ((stateToPos ⟨φ, hφ.1⟩ (a : A) * f (unitalInr D (star b * b))).re) / r = φ a
    rw [hfa, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change (φ a * r) / r = φ a
    rw [mul_div_cancel_right₀ _ hr_pos.ne']
  refine ⟨precomposeWeakDual (unitalInr D) ω', ⟨ω', hω'_mem, rfl⟩, fun x => ?_⟩
  change (f (star w * unitalInr D (x : B) * w)).re / r = _
  rw [← map_star (unitalInr D) b, ← map_mul, ← map_mul]
  have h1 := stateToPos_apply_sa ⟨ω, hω.1⟩
    (saMap (unitalInr D) ⟨star b * (x : B) * b, by
      change star (star b * (x : B) * b) = star b * (x : B) * b
      rw [star_mul, star_mul, star_star, x.2.star_eq, mul_assoc]⟩)
  have h2 := stateToPos_apply_sa ⟨precomposeWeakDual (unitalInr D) ω,
    resRightSet_subset D φ ⟨ω, hω, rfl⟩⟩ ⟨star b * (x : B) * b, by
      change star (star b * (x : B) * b) = star b * (x : B) * b
      rw [star_mul, star_mul, star_star, x.2.star_eq, mul_assoc]⟩
  change f (unitalInr D (star b * (x : B) * b)) = _ at h1
  change stateToPos ⟨precomposeWeakDual (unitalInr D) ω, _⟩ (star b * (x : B) * b) = _ at h2
  rw [h1, h2, hr_eq]
  rfl

private lemma starAlgHom_map_add_real_smul_one {E F : Type*} [CStarAlgebra E] [CStarAlgebra F]
    (φ : E →⋆ₐ[ℂ] F) (a : E) (r : ℝ) :
    φ (a + r • 1) = φ a + r • (1 : F) := by
  rw [map_add, ← Complex.coe_smul, map_smul, map_one, Complex.coe_smul]

private lemma unital_sub_le_add_quarter {E : Type*} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] {u v p o : E}
    (hp : 0 ≤ p) (h1 : u - (1 / 8 : ℝ) • o - (v - p) ≤ (1 / 8 : ℝ) • o) :
    u ≤ v + (1 / 4 : ℝ) • o := by
  haveI : IsOrderedAddMonoid E := StarOrderedRing.toIsOrderedAddMonoid
  rw [← sub_nonneg] at h1 ⊢
  have hadd : (1 / 4 : ℝ) • o = (1 / 8 : ℝ) • o + (1 / 8 : ℝ) • o := by
    rw [← add_smul]; norm_num
  have heq : v + (1 / 4 : ℝ) • o - u =
      ((1 / 8 : ℝ) • o - (u - (1 / 8 : ℝ) • o - (v - p))) + p := by
    rw [hadd]; abel
  rw [heq]
  exact add_nonneg h1 hp

private lemma resRightSet_null_majorant (D : CStarSeminormData A B)
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    [PartialOrder (UnitalTensorN D)] [StarOrderedRing (UnitalTensorN D)]
    {φ : WeakDual ℝ (selfAdjoint A)} (hφ : φ ∈ StateSet A)
    (b₀sa : selfAdjoint B)
    (hb₀_null : ∀ ω ∈ extStateSet D φ, ω (saMap (unitalInr D) b₀sa) = 0) :
    ∃ h : selfAdjoint A, φ h ≤ 1 / 4 ∧ unitalInr D (b₀sa : B) ≤ unitalInl D (h : A) := by
  let K₀ : Set (selfAdjoint (UnitalTensorN D)) :=
    { z | ∃ (a : selfAdjoint A) (p : selfAdjoint (UnitalTensorN D)),
      φ a ≤ 0 ∧ (0 : UnitalTensorN D) ≤ (p : UnitalTensorN D) ∧
      z = saMap (unitalInl D) a - p }
  have hK₀_conv : Convex ℝ K₀ := by
    rintro z₁ ⟨a₁, p₁, ha₁, hp₁, rfl⟩ z₂ ⟨a₂, p₂, ha₂, hp₂, rfl⟩ s t hs ht hst
    refine ⟨s • a₁ + t • a₂, s • p₁ + t • p₂, ?_, ?_, ?_⟩
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      nlinarith
    · change 0 ≤ s • (p₁ : UnitalTensorN D) + t • (p₂ : UnitalTensorN D)
      exact add_nonneg (smul_nonneg hs hp₁) (smul_nonneg ht hp₂)
    · rw [map_add, map_smul, map_smul]
      module
  have hK₀_zero : (0 : selfAdjoint (UnitalTensorN D)) ∈ K₀ :=
    ⟨0, 0, by simp, le_rfl, by simp⟩
  have hK₀_smul : ∀ (r : ℝ), 0 ≤ r → ∀ z ∈ K₀, r • z ∈ K₀ := by
    rintro r hr z ⟨a, p, ha, hp, rfl⟩
    refine ⟨r • a, r • p, ?_, ?_, ?_⟩
    · rw [map_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hr ha
    · change 0 ≤ r • (p : UnitalTensorN D)
      exact smul_nonneg hr hp
    · rw [map_smul, smul_sub]
  let z₀ : selfAdjoint (UnitalTensorN D) := saMap (unitalInr D) b₀sa - (1 / 8 : ℝ) • 1
  have hz₀_mem : z₀ ∈ closure K₀ := by
    by_contra hnotin
    obtain ⟨l, u, hlK, hlz⟩ :=
      geometric_hahn_banach_closed_point hK₀_conv.closure isClosed_closure hnotin
    have hu_pos : 0 < u := by
      have h0 : l 0 < u := hlK 0 (subset_closure hK₀_zero)
      simpa using h0
    have hl_nonpos : ∀ m ∈ K₀, l m ≤ 0 := by
      intro m hm
      by_contra hpos_m
      push Not at hpos_m
      let r : ℝ := (u + 1) / l m
      have hr : 0 ≤ r := div_nonneg (by linarith) hpos_m.le
      have hrm := hlK (r • m) (subset_closure (hK₀_smul r hr m hm))
      rw [map_smul, smul_eq_mul, show r * l m = u + 1 from div_mul_cancel₀ _ hpos_m.ne'] at hrm
      linarith
    have hl_neg_p : ∀ p : selfAdjoint (UnitalTensorN D),
        (0 : UnitalTensorN D) ≤ (p : UnitalTensorN D) → 0 ≤ l p := fun p hp => by
      have hm : -p ∈ K₀ := ⟨0, p, by simp, hp, by simp⟩
      have hle := hl_nonpos (-p) hm
      rw [map_neg] at hle
      linarith
    have hl_1_pos : 0 < l 1 := by
      by_contra hle
      have hl1_0 : l 1 = 0 := le_antisymm (not_lt.mp hle) (hl_neg_p 1 zero_le_one)
      have hl_zero : ∀ z : selfAdjoint (UnitalTensorN D), l z = 0 := fun z => by
        have hp1 : 0 ≤ (‖z‖ • (1 : selfAdjoint (UnitalTensorN D)) - z : UnitalTensorN D) := by
          change 0 ≤ ‖(z : UnitalTensorN D)‖ • (1 : UnitalTensorN D) - (z : UnitalTensorN D)
          rw [sub_nonneg, ← Algebra.algebraMap_eq_smul_one]
          exact z.2.le_algebraMap_norm_self
        have hp2 : 0 ≤ (‖z‖ • (1 : selfAdjoint (UnitalTensorN D)) + z : UnitalTensorN D) := by
          change 0 ≤ ‖(z : UnitalTensorN D)‖ • (1 : UnitalTensorN D) + (z : UnitalTensorN D)
          rw [← Algebra.algebraMap_eq_smul_one]
          have hny := z.2.neg.le_algebraMap_norm_self
          rw [norm_neg, ← sub_nonneg, sub_neg_eq_add] at hny
          exact hny
        have h1 := hl_neg_p (‖z‖ • 1 - z) hp1
        have h2 := hl_neg_p (‖z‖ • 1 + z) hp2
        simp only [map_sub, map_add, map_smul, smul_eq_mul, hl1_0, mul_zero, zero_sub,
          zero_add] at h1 h2
        linarith
      linarith [hl_zero z₀]
    let c : ℝ := l 1
    let ω'Strong : StrongDual ℝ (selfAdjoint (UnitalTensorN D)) := c⁻¹ • l
    let ω' : WeakDual ℝ (selfAdjoint (UnitalTensorN D)) := StrongDual.toWeakDual ω'Strong
    have hω'_state : ω' ∈ StateSet (UnitalTensorN D) := by
      refine ⟨?_, fun z => ?_⟩
      · change c⁻¹ * l 1 = 1
        exact inv_mul_cancel₀ hl_1_pos.ne'
      · have hp1 : 0 ≤ (‖z‖ • (1 : selfAdjoint (UnitalTensorN D)) - z : UnitalTensorN D) := by
          change 0 ≤ ‖(z : UnitalTensorN D)‖ • (1 : UnitalTensorN D) - (z : UnitalTensorN D)
          rw [sub_nonneg, ← Algebra.algebraMap_eq_smul_one]
          exact z.2.le_algebraMap_norm_self
        have hp2 : 0 ≤ (‖z‖ • (1 : selfAdjoint (UnitalTensorN D)) + z : UnitalTensorN D) := by
          change 0 ≤ ‖(z : UnitalTensorN D)‖ • (1 : UnitalTensorN D) + (z : UnitalTensorN D)
          rw [← Algebra.algebraMap_eq_smul_one]
          have hny := z.2.neg.le_algebraMap_norm_self
          rw [norm_neg, ← sub_nonneg, sub_neg_eq_add] at hny
          exact hny
        have h1 := hl_neg_p (‖z‖ • 1 - z) hp1
        have h2 := hl_neg_p (‖z‖ • 1 + z) hp2
        simp only [map_sub, map_add, map_smul, smul_eq_mul] at h1 h2
        change |c⁻¹ * l z| ≤ ‖z‖
        have habs : |l z| ≤ ‖z‖ * c := abs_le.mpr ⟨by linarith, by linarith⟩
        calc |c⁻¹ * l z| = c⁻¹ * |l z| := by
              rw [abs_mul, abs_of_pos (inv_pos.mpr hl_1_pos)]
          _ ≤ c⁻¹ * (‖z‖ * c) := mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hl_1_pos.le)
          _ = ‖z‖ := by
              dsimp [c] at hl_1_pos ⊢
              field_simp [hl_1_pos.ne']
    have hω'_ext : ω' ∈ extStateSet D φ := by
      refine ⟨hω'_state, fun a => ?_⟩
      let a' : selfAdjoint A := a - (φ a) • 1
      have ha'0 : φ a' ≤ 0 := by simp [a', map_sub, map_smul, hφ.1]
      have ha'0' : φ (-a') ≤ 0 := by simp [a', map_sub, map_smul, hφ.1]
      have hm1 : saMap (unitalInl D) a' ∈ K₀ := ⟨a', 0, ha'0, le_rfl, by simp⟩
      have hm2 : saMap (unitalInl D) (-a') ∈ K₀ := ⟨-a', 0, ha'0', le_rfl, by simp⟩
      have hle1 := hl_nonpos _ hm1
      have hle2 := hl_nonpos _ hm2
      rw [map_neg, map_neg] at hle2
      have hla' : l (saMap (unitalInl D) a') = 0 := le_antisymm hle1 (by linarith)
      simp only [a', map_sub, map_smul, saMap_one, smul_eq_mul] at hla'
      change c⁻¹ * l (saMap (unitalInl D) a) = φ a
      have heq : l (saMap (unitalInl D) a) = φ a * c := by linarith
      rw [heq]
      dsimp [c] at hl_1_pos ⊢
      field_simp [hl_1_pos.ne']
    have hnull := hb₀_null ω' hω'_ext
    have hz0_val : ω' z₀ = - (1 / 8 : ℝ) := by
      have hsub_ω : ω' z₀ = ω' (saMap (unitalInr D) b₀sa) - (1 / 8 : ℝ) * ω' 1 := by
        change ω' (saMap (unitalInr D) b₀sa - (1 / 8 : ℝ) • 1) = _
        rw [map_sub ω', map_smul ω', smul_eq_mul]
      rw [hsub_ω, hnull, hω'_state.1]
      ring
    have hz0_pos : 0 < ω' z₀ := by
      change 0 < c⁻¹ * l z₀
      exact mul_pos (inv_pos.mpr hl_1_pos) (lt_trans hu_pos hlz)
    linarith
  rw [Metric.mem_closure_iff] at hz₀_mem
  obtain ⟨m, hmK, hm_dist⟩ := hz₀_mem (1 / 8) (by norm_num)
  rcases hmK with ⟨a, p, haφ, hp0, rfl⟩
  have hnorm_lt : ‖(z₀ - (saMap (unitalInl D) a - p) : UnitalTensorN D)‖ < 1 / 8 := by
    rw [dist_eq_norm] at hm_dist
    exact hm_dist
  have hle_alg : ((z₀ - (saMap (unitalInl D) a - p) : selfAdjoint (UnitalTensorN D)) :
      UnitalTensorN D) ≤ algebraMap ℝ (UnitalTensorN D) (1 / 8) :=
    (z₀ - (saMap (unitalInl D) a - p)).2.le_algebraMap_norm_self.trans
      (by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact smul_le_smul_of_nonneg_right hnorm_lt.le zero_le_one)
  let h : selfAdjoint A := a + (1 / 4 : ℝ) • 1
  refine ⟨h, ?_, ?_⟩
  · have : φ h = φ a + 1 / 4 := by simp [h, map_add, map_smul, hφ.1]
    linarith
  · have hz_eq : ((z₀ - (saMap (unitalInl D) a - p) : selfAdjoint (UnitalTensorN D)) :
        UnitalTensorN D) =
        unitalInr D (b₀sa : B) - (1 / 8 : ℝ) • (1 : UnitalTensorN D) -
          (unitalInl D (a : A) - (p : UnitalTensorN D)) := rfl
    rw [hz_eq, Algebra.algebraMap_eq_smul_one] at hle_alg
    have heq : unitalInl D (h : A) =
        unitalInl D (a : A) + (1 / 4 : ℝ) • (1 : UnitalTensorN D) :=
      starAlgHom_map_add_real_smul_one (unitalInl D) (a : A) (1 / 4)
    rw [heq]
    exact unital_sub_le_add_quarter hp0 hle_alg

private lemma starAlgHom_map_real_smul {E F : Type*} [CStarAlgebra E] [CStarAlgebra F]
    (φ : E →⋆ₐ[ℂ] F) (r : ℝ) (x : E) :
    φ (r • x) = r • φ x := by
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

private lemma two_thirds_sub_one_third {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) :
    (2 / 3 : ℝ) • x - (1 / 3 : ℝ) • x = (1 / 3 : ℝ) • x := by
  rw [← sub_smul]
  norm_num

private lemma mul_real_smul_comm {E : Type*} [CStarAlgebra E] (r : ℝ) (x y : E) :
    x * (r • y) = r • (x * y) := by
  rw [← Complex.coe_smul, mul_smul_comm, Complex.coe_smul]

private lemma real_smul_mul_assoc {E : Type*} [CStarAlgebra E] (r : ℝ) (x y : E) :
    (r • x) * y = r • (x * y) := by
  rw [← Complex.coe_smul, smul_mul_assoc, Complex.coe_smul]

private lemma star_mul_self_eq_zero_of_one_third_smul_le_zero {E : Type*} [CStarAlgebra E]
    [PartialOrder E] [StarOrderedRing E] {w : E}
    (h : (1 / 3 : ℝ) • (star w * w) ≤ 0) : star w * w = 0 := by
  have hpos : 0 ≤ (1 / 3 : ℝ) • (star w * w) :=
    smul_nonneg (by norm_num) (star_mul_self_nonneg w)
  have h0 := le_antisymm h hpos
  simpa using congrArg (fun z : E => (3 : ℝ) • z) h0

private lemma unitalInl_nonneg_of_unitalInr_le (D : CStarSeminormData A B) [Nontrivial B]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    [PartialOrder (UnitalTensorN D)] [StarOrderedRing (UnitalTensorN D)]
    (hpos : ∀ a : A, ∀ b : B, a ≠ 0 → b ≠ 0 → 0 < D.N (a ⊗ₜ[ℂ] b))
    {b₀ : B} (hb₀_nonneg : 0 ≤ b₀) {h : selfAdjoint A}
    (h_le_C : unitalInr D b₀ ≤ unitalInl D (h : A)) :
    (0 : A) ≤ (h : A) := by
  have hinr_nn : (0 : UnitalTensorN D) ≤ unitalInr D b₀ := by
    let sb₀ : B := cfc Real.sqrt b₀
    have hsb₀_sa : IsSelfAdjoint sb₀ := IsSelfAdjoint.cfc
    have hsq : star (unitalInr D sb₀) * unitalInr D sb₀ = unitalInr D b₀ := by
      rw [← map_star, hsb₀_sa.star_eq, ← map_mul, cfc_sqrt_mul_sqrt hb₀_nonneg]
    rw [← hsq]
    exact star_mul_self_nonneg _
  have hc_nonneg : (0 : UnitalTensorN D) ≤ unitalInl D (h : A) := hinr_nn.trans h_le_C
  let negH : A := cfc (fun t : ℝ => max (-t) 0) (h : A)
  have hnegH_sa : IsSelfAdjoint negH := IsSelfAdjoint.cfc
  have hcont_neg : ContinuousOn (fun t : ℝ => max (-t) (0 : ℝ)) (spectrum ℝ (h : A)) := by
    fun_prop
  have hprod_nonpos : negH * (h : A) * negH = - (negH * negH * negH) := by
    have hmul1 : negH * (h : A) = cfc (fun t : ℝ => max (-t) 0 * t) (h : A) := by
      calc negH * (h : A)
          = cfc (fun t : ℝ => max (-t) 0) (h : A) * cfc (fun t : ℝ => t) (h : A) := by
            rw [cfc_id' ℝ (h : A)]
        _ = cfc (fun t : ℝ => max (-t) 0 * t) (h : A) :=
            (cfc_mul _ _ (h : A) hcont_neg continuousOn_id).symm
    have hmul2 : negH * (h : A) * negH =
        cfc (fun t : ℝ => (max (-t) 0 * t) * max (-t) 0) (h : A) := by
      rw [hmul1]
      have hcont_prod : ContinuousOn (fun t : ℝ => max (-t) (0 : ℝ) * t) (spectrum ℝ (h : A)) := by
        fun_prop
      exact (cfc_mul _ _ (h : A) hcont_prod hcont_neg).symm
    have hcube : negH * negH * negH =
        cfc (fun t : ℝ => (max (-t) 0 * max (-t) 0) * max (-t) 0) (h : A) := by
      have h12 : negH * negH = cfc (fun t : ℝ => max (-t) 0 * max (-t) 0) (h : A) :=
        (cfc_mul _ _ (h : A) hcont_neg hcont_neg).symm
      rw [h12]
      have hcont_sq : ContinuousOn (fun t : ℝ => max (-t) (0 : ℝ) * max (-t) 0)
          (spectrum ℝ (h : A)) := by fun_prop
      exact (cfc_mul _ _ (h : A) hcont_sq hcont_neg).symm
    rw [hmul2, hcube, ← cfc_neg _ (h : A)]
    refine cfc_congr fun t _ => ?_
    by_cases ht : t ≤ 0
    · have hm : max (-t) 0 = -t := max_eq_left (neg_nonneg.mpr ht)
      rw [hm]; ring
    · have hm : max (-t) 0 = 0 := max_eq_right (neg_nonpos.mpr (le_of_not_ge ht))
      rw [hm]; ring
  have hconj_nn : (0 : UnitalTensorN D) ≤ unitalInl D (negH * (h : A) * negH) := by
    have heq : unitalInl D (negH * (h : A) * negH) =
        star (unitalInl D negH) * unitalInl D (h : A) * unitalInl D negH := by
      rw [map_mul, map_mul, ← map_star, hnegH_sa.star_eq]
    rw [heq]
    exact star_left_conjugate_nonneg hc_nonneg (unitalInl D negH)
  have hconj_np : unitalInl D (negH * (h : A) * negH) ≤ (0 : UnitalTensorN D) := by
    rw [hprod_nonpos, map_neg, neg_nonpos]
    let r3 : A := cfc (fun t : ℝ => max (-t) 0 * Real.sqrt (max (-t) 0)) (h : A)
    have hr3_sa : IsSelfAdjoint r3 := IsSelfAdjoint.cfc
    have hr3_sq : r3 * r3 = negH * negH * negH := by
      have hcont_r3 : ContinuousOn (fun t : ℝ => max (-t) (0 : ℝ) * Real.sqrt (max (-t) 0))
          (spectrum ℝ (h : A)) := by fun_prop
      have hcont_sq : ContinuousOn (fun t : ℝ => max (-t) (0 : ℝ) * max (-t) 0)
          (spectrum ℝ (h : A)) := by fun_prop
      have h12 : negH * negH = cfc (fun t : ℝ => max (-t) 0 * max (-t) 0) (h : A) :=
        (cfc_mul _ _ (h : A) hcont_neg hcont_neg).symm
      have h123 : negH * negH * negH =
          cfc (fun t : ℝ => (max (-t) 0 * max (-t) 0) * max (-t) 0) (h : A) := by
        rw [h12]
        exact (cfc_mul _ _ (h : A) hcont_sq hcont_neg).symm
      rw [h123, ← cfc_mul _ _ (h : A) hcont_r3 hcont_r3]
      refine cfc_congr fun t _ => ?_
      calc (max (-t) 0 * Real.sqrt (max (-t) 0)) * (max (-t) 0 * Real.sqrt (max (-t) 0))
          = (max (-t) 0 * max (-t) 0) * (Real.sqrt (max (-t) 0) * Real.sqrt (max (-t) 0)) := by
            ring
        _ = (max (-t) 0 * max (-t) 0) * max (-t) 0 := by
            rw [Real.mul_self_sqrt (le_max_right _ _)]
    have hsq : star (unitalInl D r3) * unitalInl D r3 = unitalInl D (negH * negH * negH) := by
      rw [← map_star, hr3_sa.star_eq, ← map_mul, hr3_sq]
    rw [← hsq]
    exact star_mul_self_nonneg _
  have hcube0 : unitalInl D (negH * negH * negH) = 0 := by
    have h0 := le_antisymm hconj_np hconj_nn
    rw [hprod_nonpos, map_neg, neg_eq_zero] at h0
    exact h0
  have hcubeA : negH * negH * negH = 0 :=
    (unitalInl_isometry D hpos).injective (by simpa using hcube0)
  have hneg_zeroA : negH = 0 := by
    have h4 : star (negH * negH) * (negH * negH) = 0 := by
      have hsa2 : IsSelfAdjoint (negH * negH) := by
        change star (negH * negH) = negH * negH
        rw [star_mul, hnegH_sa.star_eq]
      rw [hsa2.star_eq]
      calc (negH * negH) * (negH * negH) = (negH * negH * negH) * negH := by noncomm_ring
        _ = 0 := by rw [hcubeA, zero_mul]
    have hn2 : ‖negH * negH‖ = 0 := by
      have := congrArg norm h4
      rw [CStarRing.norm_star_mul_self, norm_zero] at this
      rcases mul_eq_zero.mp this with h' | h' <;> exact h'
    have hn1 : ‖negH‖ = 0 := by
      have := CStarRing.norm_star_mul_self (x := negH)
      rw [hnegH_sa.star_eq, hn2] at this
      rcases mul_eq_zero.mp this.symm with h' | h' <;> exact h'
    exact norm_eq_zero.mp hn1
  have hge : (0 : A) ≤ (h : A) + negH := by
    have hsub : (h : A) + negH = cfc (fun t : ℝ => t + max (-t) 0) (h : A) := by
      have h1 : (h : A) = cfc id (h : A) := (cfc_id ℝ (h : A) h.2).symm
      nth_rw 1 [h1]
      exact (cfc_add (a := (h : A)) id (fun t : ℝ => max (-t) 0) continuousOn_id hcont_neg).symm
    rw [hsub]
    refine cfc_nonneg fun t _ => ?_
    linarith [le_max_left (-t) (0 : ℝ), le_max_right (-t) (0 : ℝ)]
  rw [hneg_zeroA, add_zero] at hge
  exact hge

lemma resRightSet_null_ideal_eq_bot (D : CStarSeminormData A B) [Nontrivial B]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    [PartialOrder (UnitalTensorN D)] [StarOrderedRing (UnitalTensorN D)]
    (hpos : ∀ a : A, ∀ b : B, a ≠ 0 → b ≠ 0 → 0 < D.N (a ⊗ₜ[ℂ] b))
    {φ : WeakDual ℝ (selfAdjoint A)} (hφ : φ ∈ Set.extremePoints ℝ (StateSet A))
    {b : B}
    (hb : ∀ ψ, ∀ hψ : ψ ∈ resRightSet D φ,
      stateToPos ⟨ψ, resRightSet_subset D φ hψ⟩ (star b * b) = 0) :
    b = 0 := by
  by_contra hbne
  have hsq_ne : star b * b ≠ 0 := by
    intro h0
    have hn : ‖b‖ * ‖b‖ = 0 := by rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
    rcases mul_eq_zero.mp hn with h | h <;> exact hbne (norm_eq_zero.mp h)
  have hsq_norm_pos : 0 < ‖star b * b‖ := norm_pos_iff.mpr hsq_ne
  let b₀ : B := ‖star b * b‖⁻¹ • (star b * b)
  have hb₀_nonneg : 0 ≤ b₀ := smul_nonneg (inv_nonneg.mpr hsq_norm_pos.le) (star_mul_self_nonneg b)
  have hb₀_sa : IsSelfAdjoint b₀ := hb₀_nonneg.isSelfAdjoint
  let b₀sa : selfAdjoint B := ⟨b₀, hb₀_sa⟩
  have hb₀_norm : ‖b₀‖ = 1 := by
    dsimp [b₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsq_norm_pos.le),
      inv_mul_cancel₀ hsq_norm_pos.ne']
  have hb₀_null : ∀ ω ∈ extStateSet D φ, ω (saMap (unitalInr D) b₀sa) = 0 := by
    intro ω hω
    have hψ := hb (precomposeWeakDual (unitalInr D) ω) ⟨ω, hω, rfl⟩
    have h1 := stateToPos_apply_sa ⟨ω, hω.1⟩ (saMap (unitalInr D)
      ⟨star b * b, (star_mul_self_nonneg b).isSelfAdjoint⟩)
    have h2 := stateToPos_apply_sa ⟨precomposeWeakDual (unitalInr D) ω,
      resRightSet_subset D φ ⟨ω, hω, rfl⟩⟩ ⟨star b * b, (star_mul_self_nonneg b).isSelfAdjoint⟩
    change stateToPos ⟨ω, hω.1⟩ (unitalInr D (star b * b)) = _ at h1
    change stateToPos ⟨precomposeWeakDual (unitalInr D) ω, _⟩ (star b * b) = _ at h2
    have hω_sq : ω (saMap (unitalInr D) ⟨star b * b, (star_mul_self_nonneg b).isSelfAdjoint⟩) = 0 := by
      have := h2.symm.trans hψ
      exact Complex.ofReal_eq_zero.mp this
    have hb₀_eq : b₀sa = ‖star b * b‖⁻¹ • ⟨star b * b, (star_mul_self_nonneg b).isSelfAdjoint⟩ := by
      ext; rfl
    rw [hb₀_eq, map_smul, map_smul, smul_eq_mul, hω_sq, mul_zero]
  obtain ⟨h, hhφ, h_le_C⟩ := resRightSet_null_majorant D hφ.1 b₀sa hb₀_null
  have hh0 : (0 : A) ≤ (h : A) :=
    unitalInl_nonneg_of_unitalInr_le D hpos hb₀_nonneg h_le_C
  let a₀ : A := cfc (fun t : ℝ => max (1 / 3 - t) 0) (h : A)
  let b₁ : B := cfc (fun t : ℝ => max (t - 2 / 3) 0) b₀
  have ha₀_sa : IsSelfAdjoint a₀ := IsSelfAdjoint.cfc
  have hb₁_sa : IsSelfAdjoint b₁ := IsSelfAdjoint.cfc
  have ha₀_ne : a₀ ≠ 0 := by
    intro hzero
    have hntA : Nontrivial A := ⟨⟨1, 0, fun h10 => by
      have h1 := hφ.1.1
      have h0 : φ 0 = 0 := map_zero φ
      have h10sa : (1 : selfAdjoint A) = 0 := Subtype.ext h10
      rw [h10sa, h0] at h1
      linarith⟩⟩
    have hspec : spectrum ℝ (h : A) ⊆ Set.Ici (1 / 3) := by
      intro t ht
      have hcont_cut : ContinuousOn (fun s : ℝ => max (1 / 3 - s) 0) (spectrum ℝ (h : A)) := by
        fun_prop
      have hmem : max (1 / 3 - t) 0 ∈ spectrum ℝ a₀ := by
        have hsp : spectrum ℝ a₀ = (fun s : ℝ => max (1 / 3 - s) 0) '' spectrum ℝ (h : A) :=
          cfc_map_spectrum (fun s : ℝ => max (1 / 3 - s) 0) (h : A) h.2 hcont_cut
        rw [hsp]
        exact Set.mem_image_of_mem _ ht
      rw [hzero, spectrum.zero_eq] at hmem
      have h0 : max (1 / 3 - t) 0 = 0 := by simpa using hmem
      exact Set.mem_Ici.mpr (by linarith [(max_eq_right_iff).mp h0])
    have hle_third : algebraMap ℝ A (1 / 3) ≤ (h : A) := by
      have hid : (h : A) = cfc id (h : A) := (cfc_id ℝ (h : A) h.2).symm
      rw [← cfc_const (1 / 3 : ℝ) (h : A) h.2]
      nth_rw 2 [hid]
      exact cfc_mono (fun t ht => hspec ht) continuousOn_const continuousOn_id
    have hφ_ge : 1 / 3 ≤ φ h := by
      let fA := stateToPos ⟨φ, hφ.1⟩
      have hle' : fA (algebraMap ℝ A (1 / 3)) ≤ fA (h : A) := fA.monotone hle_third
      have hval1 : fA (algebraMap ℝ A (1 / 3)) = ((1 / 3 : ℝ) : ℂ) := by
        rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul,
          show fA 1 = 1 from stateToPos_one ⟨φ, hφ.1⟩]
        simp
      have hval2 : fA (h : A) = (φ h : ℂ) := stateToPos_apply_sa ⟨φ, hφ.1⟩ h
      rw [hval1, hval2] at hle'
      exact (Complex.le_def.mp hle').1
    linarith
  have hb₁_ne : b₁ ≠ 0 := by
    intro hzero
    have hnorm_mem : 1 ∈ spectrum ℝ b₀ := by
      haveI : Nontrivial B := inferInstance
      have hne : (spectrum ℝ b₀).Nonempty :=
        ContinuousFunctionalCalculus.spectrum_nonempty b₀ hb₀_sa
      obtain ⟨r₀, hr₀, hmax⟩ := (spectrum.isCompact b₀).exists_isMaxOn hne continuous_abs.continuousOn
      have hrad : (spectralRadius ℝ b₀).toReal = ‖r₀‖ := by
        have hle : spectralRadius ℝ b₀ ≤ ‖r₀‖₊ := by
          refine iSup₂_le fun r hr => ?_
          rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
          exact hmax hr
        have hge : (‖r₀‖₊ : ENNReal) ≤ spectralRadius ℝ b₀ :=
          le_iSup₂ (f := fun r (_ : r ∈ spectrum ℝ b₀) => (‖r‖₊ : ℝ≥0∞)) r₀ hr₀
        rw [le_antisymm hle hge]
        rfl
      have habs : |r₀| = 1 := by
        rw [← Real.norm_eq_abs, ← hrad, hb₀_sa.toReal_spectralRadius_eq_norm, hb₀_norm]
      have hr0_nonneg : 0 ≤ r₀ := spectrum_nonneg_of_nonneg hb₀_nonneg hr₀
      have hr0_eq : r₀ = 1 := by rw [← abs_of_nonneg hr0_nonneg, habs]
      exact hr0_eq ▸ hr₀
    have hmem : max ((1 : ℝ) - 2 / 3) 0 ∈ spectrum ℝ b₁ := by
      have hcont_cutB : ContinuousOn (fun s : ℝ => max (s - 2 / 3) 0) (spectrum ℝ b₀) := by
        fun_prop
      have hsp : spectrum ℝ b₁ = (fun s : ℝ => max (s - 2 / 3) 0) '' spectrum ℝ b₀ :=
        cfc_map_spectrum (fun s : ℝ => max (s - 2 / 3) 0) b₀ hb₀_sa hcont_cutB
      rw [hsp]
      exact Set.mem_image_of_mem _ hnorm_mem
    rw [hzero, spectrum.zero_eq] at hmem
    have h0 : max ((1 : ℝ) - 2 / 3) 0 = 0 := by simpa using hmem
    linarith [le_max_left ((1 : ℝ) - 2 / 3) 0]
  have ha₀_ineq : a₀ * (h : A) * a₀ ≤ (1 / 3 : ℝ) • (a₀ * a₀) := by
    have hcont : ContinuousOn (fun t : ℝ => max (1 / 3 - t) 0) (spectrum ℝ (h : A)) := by fun_prop
    have h1 : a₀ * (h : A) * a₀ = cfc (fun t : ℝ => max (1 / 3 - t) 0 ^ 2 * t) (h : A) := by
      have hid : (h : A) = cfc id (h : A) := (cfc_id ℝ (h : A) h.2).symm
      nth_rw 1 [hid]
      have hm1 := cfc_mul (fun t : ℝ => max (1 / 3 - t) 0) id (h : A) hcont continuousOn_id
      have hm2 := cfc_mul (fun t : ℝ => max (1 / 3 - t) 0 * id t)
        (fun t : ℝ => max (1 / 3 - t) 0) (h : A) (hcont.mul continuousOn_id) hcont
      rw [← hm1, ← hm2]
      exact cfc_congr fun t _ => by simp [sq]; ring
    have h2 : (1 / 3 : ℝ) • (a₀ * a₀) = cfc (fun t : ℝ => (1 / 3) * max (1 / 3 - t) 0 ^ 2) (h : A) := by
      have hm1 := cfc_mul (fun t : ℝ => max (1 / 3 - t) 0)
        (fun t : ℝ => max (1 / 3 - t) 0) (h : A) hcont hcont
      have hm2 := cfc_const_mul (1 / 3 : ℝ) (fun t : ℝ => max (1 / 3 - t) 0 * max (1 / 3 - t) 0)
        (h : A) (hcont.mul hcont)
      rw [← hm1, ← hm2]
      exact cfc_congr fun t _ => by simp [sq]
    rw [h1, h2]
    refine cfc_mono (fun t ht => ?_)
      ((hcont.pow 2).mul continuousOn_id) (continuousOn_const.mul (hcont.pow 2))
    by_cases ht13 : t ≤ 1 / 3
    · rw [mul_comm (1 / 3 : ℝ)]
      exact mul_le_mul_of_nonneg_left ht13 (sq_nonneg _)
    · push Not at ht13
      have hm0 : max (1 / 3 - t) 0 = 0 := max_eq_right (by linarith)
      rw [hm0]
      simp
  have hb₁_ineq : (2 / 3 : ℝ) • (b₁ * b₁) ≤ b₁ * b₀ * b₁ := by
    have hcont : ContinuousOn (fun t : ℝ => max (t - 2 / 3) 0) (spectrum ℝ b₀) := by fun_prop
    have h1 : b₁ * b₀ * b₁ = cfc (fun t : ℝ => max (t - 2 / 3) 0 ^ 2 * t) b₀ := by
      have hid : b₀ = cfc id b₀ := (cfc_id ℝ b₀ hb₀_sa).symm
      nth_rw 1 [hid]
      have hm1 := cfc_mul (fun t : ℝ => max (t - 2 / 3) 0) id b₀ hcont continuousOn_id
      have hm2 := cfc_mul (fun t : ℝ => max (t - 2 / 3) 0 * id t)
        (fun t : ℝ => max (t - 2 / 3) 0) b₀ (hcont.mul continuousOn_id) hcont
      rw [← hm1, ← hm2]
      exact cfc_congr fun t _ => by simp [sq]; ring
    have h2 : (2 / 3 : ℝ) • (b₁ * b₁) = cfc (fun t : ℝ => (2 / 3) * max (t - 2 / 3) 0 ^ 2) b₀ := by
      have hm1 := cfc_mul (fun t : ℝ => max (t - 2 / 3) 0)
        (fun t : ℝ => max (t - 2 / 3) 0) b₀ hcont hcont
      have hm2 := cfc_const_mul (2 / 3 : ℝ) (fun t : ℝ => max (t - 2 / 3) 0 * max (t - 2 / 3) 0)
        b₀ (hcont.mul hcont)
      rw [← hm1, ← hm2]
      exact cfc_congr fun t _ => by simp [sq]
    rw [h1, h2]
    refine cfc_mono (fun t ht => ?_)
      (continuousOn_const.mul (hcont.pow 2)) ((hcont.pow 2).mul continuousOn_id)
    by_cases ht23 : 2 / 3 ≤ t
    · rw [mul_comm (2 / 3 : ℝ)]
      exact mul_le_mul_of_nonneg_left ht23 (sq_nonneg _)
    · push Not at ht23
      have hm0 : max (t - 2 / 3) 0 = 0 := max_eq_right (by linarith)
      rw [hm0]
      simp
  let w : UnitalTensorN D := toUnitalTensor D (a₀ ⊗ₜ[ℂ] b₁)
  have hw_sa : IsSelfAdjoint w := by
    change star (toUnitalTensor D (a₀ ⊗ₜ[ℂ] b₁)) = toUnitalTensor D (a₀ ⊗ₜ[ℂ] b₁)
    rw [← map_star]
    congr 1
    change star a₀ ⊗ₜ[ℂ] star b₁ = a₀ ⊗ₜ[ℂ] b₁
    rw [ha₀_sa.star_eq, hb₁_sa.star_eq]
  have hw_sq_le : (2 / 3 : ℝ) • (star w * w) ≤ (1 / 3 : ℝ) • (star w * w) := by
    have hcomm : unitalInr D b₁ * unitalInl D a₀ = w := unitalInr_mul_unitalInl D b₁ a₀
    have hcomm' : unitalInl D a₀ * unitalInr D b₁ = w := unitalInl_mul_unitalInr D a₀ b₁
    have hconj : w * unitalInr D b₀ * w ≤ w * unitalInl D (h : A) * w := by
      have h1 := star_left_conjugate_le_conjugate h_le_C w
      simpa [hw_sa.star_eq] using h1
    have hlhs : w * unitalInr D b₀ * w = unitalInl D (a₀ * a₀) * unitalInr D (b₁ * b₀ * b₁) := by
      calc w * unitalInr D b₀ * w
          = (unitalInl D a₀ * unitalInr D b₁) * unitalInr D b₀ * (unitalInr D b₁ * unitalInl D a₀) := by
            rw [hcomm', hcomm]
        _ = unitalInl D a₀ * (unitalInr D b₁ * unitalInr D b₀ * unitalInr D b₁) * unitalInl D a₀ := by
            noncomm_ring
        _ = unitalInl D a₀ * unitalInr D (b₁ * b₀ * b₁) * unitalInl D a₀ := by
            rw [← map_mul, ← map_mul]
        _ = (unitalInl D a₀ * unitalInl D a₀) * unitalInr D (b₁ * b₀ * b₁) := by
            rw [mul_assoc, unitalInr_mul_unitalInl, ← unitalInl_mul_unitalInr, ← mul_assoc]
        _ = unitalInl D (a₀ * a₀) * unitalInr D (b₁ * b₀ * b₁) := by rw [← map_mul]
    have hrhs : w * unitalInl D (h : A) * w = unitalInl D (a₀ * (h : A) * a₀) * unitalInr D (b₁ * b₁) := by
      calc w * unitalInl D (h : A) * w
          = (unitalInr D b₁ * unitalInl D a₀) * unitalInl D (h : A) * (unitalInl D a₀ * unitalInr D b₁) := by
            rw [hcomm, hcomm']
        _ = unitalInr D b₁ * (unitalInl D a₀ * unitalInl D (h : A) * unitalInl D a₀) * unitalInr D b₁ := by
            noncomm_ring
        _ = unitalInr D b₁ * unitalInl D (a₀ * (h : A) * a₀) * unitalInr D b₁ := by
            rw [← map_mul, ← map_mul]
        _ = unitalInl D (a₀ * (h : A) * a₀) * (unitalInr D b₁ * unitalInr D b₁) := by
            rw [unitalInr_mul_unitalInl, ← unitalInl_mul_unitalInr, mul_assoc]
        _ = unitalInl D (a₀ * (h : A) * a₀) * unitalInr D (b₁ * b₁) := by rw [← map_mul]
    have hw_sq_eq : star w * w = unitalInl D (a₀ * a₀) * unitalInr D (b₁ * b₁) := by
      calc star w * w = (unitalInl D a₀ * unitalInr D b₁) * (unitalInr D b₁ * unitalInl D a₀) := by
            rw [hw_sa.star_eq, hcomm', hcomm]
        _ = unitalInl D a₀ * (unitalInr D b₁ * unitalInr D b₁) * unitalInl D a₀ := by noncomm_ring
        _ = unitalInl D a₀ * unitalInr D (b₁ * b₁) * unitalInl D a₀ := by rw [← map_mul]
        _ = (unitalInl D a₀ * unitalInl D a₀) * unitalInr D (b₁ * b₁) := by
            rw [mul_assoc, unitalInr_mul_unitalInl, ← unitalInl_mul_unitalInr, ← mul_assoc]
        _ = unitalInl D (a₀ * a₀) * unitalInr D (b₁ * b₁) := by rw [← map_mul]
    have hlow : (2 / 3 : ℝ) • (star w * w) ≤ unitalInl D (a₀ * a₀) * unitalInr D (b₁ * b₀ * b₁) := by
      have haa0 : 0 ≤ a₀ * a₀ := by
        nth_rw 1 [← ha₀_sa.star_eq]
        exact star_mul_self_nonneg a₀
      have hdiff := mul_nonneg_comm (D := D) haa0 (sub_nonneg.mpr hb₁_ineq)
      have hsub_eq : unitalInl D (a₀ * a₀) * unitalInr D (b₁ * b₀ * b₁ - (2 / 3 : ℝ) • (b₁ * b₁)) =
          unitalInl D (a₀ * a₀) * unitalInr D (b₁ * b₀ * b₁) - (2 / 3 : ℝ) • (star w * w) := by
        have hm : unitalInl D (a₀ * a₀) * (2 / 3 : ℝ) • unitalInr D (b₁ * b₁) =
            (2 / 3 : ℝ) • (unitalInl D (a₀ * a₀) * unitalInr D (b₁ * b₁)) :=
          mul_real_smul_comm (E := UnitalTensorN D) (2 / 3 : ℝ) _ _
        rw [map_sub, starAlgHom_map_real_smul, mul_sub, hm, hw_sq_eq]
      rwa [hsub_eq, sub_nonneg] at hdiff
    have hhigh : unitalInl D (a₀ * (h : A) * a₀) * unitalInr D (b₁ * b₁) ≤
        (1 / 3 : ℝ) • (star w * w) := by
      have hbb0 : 0 ≤ b₁ * b₁ := by
        nth_rw 1 [← hb₁_sa.star_eq]
        exact star_mul_self_nonneg b₁
      have hdiff := mul_nonneg_comm (D := D) (sub_nonneg.mpr ha₀_ineq) hbb0
      have hsub_eq : unitalInl D ((1 / 3 : ℝ) • (a₀ * a₀) - a₀ * (h : A) * a₀) * unitalInr D (b₁ * b₁) =
          (1 / 3 : ℝ) • (star w * w) - unitalInl D (a₀ * (h : A) * a₀) * unitalInr D (b₁ * b₁) := by
        rw [map_sub, starAlgHom_map_real_smul, sub_mul]
        erw [real_smul_mul_assoc]
        rw [hw_sq_eq]
      rwa [hsub_eq, sub_nonneg] at hdiff
    exact hlow.trans ((hlhs ▸ hconj).trans (hrhs ▸ hhigh))
  have hw_sq_0 : star w * w = 0 := by
    have hneg : (1 / 3 : ℝ) • (star w * w) ≤ 0 := by
      have hsub : (2 / 3 : ℝ) • (star w * w) - (1 / 3 : ℝ) • (star w * w) =
          (1 / 3 : ℝ) • (star w * w) := two_thirds_sub_one_third _
      have h0 : (2 / 3 : ℝ) • (star w * w) - (1 / 3 : ℝ) • (star w * w) ≤ 0 :=
        sub_nonpos.mpr hw_sq_le
      rwa [hsub] at h0
    exact star_mul_self_eq_zero_of_one_third_smul_le_zero hneg
  have hw0 : w = 0 := by
    have hn : ‖w‖ * ‖w‖ = 0 := by rw [← CStarRing.norm_star_mul_self, hw_sq_0, norm_zero]
    rcases mul_eq_zero.mp hn with h | h <;> exact norm_eq_zero.mp h
  have hN0 : D.N (a₀ ⊗ₜ[ℂ] b₁) = 0 := by
    have h1 : ‖w‖ = 0 := by rw [hw0, norm_zero]
    change ‖toTensorN D (a₀ ⊗ₜ[ℂ] b₁)‖ = 0 at h1
    rwa [norm_toTensorN] at h1
  have hlt := hpos a₀ b₁ ha₀_ne hb₁_ne
  linarith

lemma resRightSet_eq_stateSet (D : CStarSeminormData A B) [Nontrivial B]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    [PartialOrder (UnitalTensorN D)] [StarOrderedRing (UnitalTensorN D)]
    (hpos : ∀ a : A, ∀ b : B, a ≠ 0 → b ≠ 0 → 0 < D.N (a ⊗ₜ[ℂ] b))
    {φ : WeakDual ℝ (selfAdjoint A)} (hφ : φ ∈ Set.extremePoints ℝ (StateSet A)) :
    resRightSet D φ = StateSet B := by
  refine Set.Subset.antisymm (resRightSet_subset D φ) fun ψ₀ hψ₀ => ?_
  by_contra hnotin
  haveI : LocallyConvexSpace ℝ (WeakDual ℝ (selfAdjoint B)) :=
    (WeakDual.withSeminorms ℝ (selfAdjoint B)).toLocallyConvexSpace
  obtain ⟨l, u, hlψ₀, hlF⟩ :=
    geometric_hahn_banach_point_closed (convex_resRightSet D φ)
      (isCompact_resRightSet D φ).isClosed hnotin
  obtain ⟨k, hk⟩ := weakDual_eval l
  let k' : selfAdjoint B := -k
  let u' : ℝ := -u
  have hF_lt : ∀ ψ ∈ resRightSet D φ, ψ k' < u' := fun ψ hψ => by
    have h := hlF ψ hψ
    rw [hk] at h
    have hk' : ψ k' = -(ψ k) := map_neg ψ k
    linarith
  have hψ₀_gt : u' < ψ₀ k' := by
    rw [hk] at hlψ₀
    have hk'0 : ψ₀ k' = -(ψ₀ k) := map_neg ψ₀ k
    linarith
  let c : ℝ := ‖k'‖
  let x : selfAdjoint B := k' + c • 1
  have hx0 : (0 : B) ≤ (x : B) := by
    change 0 ≤ (k' : B) + c • (1 : B)
    rw [← Algebra.algebraMap_eq_smul_one]
    have hny := k'.2.neg.le_algebraMap_norm_self
    rw [norm_neg, ← sub_nonneg, sub_neg_eq_add, add_comm] at hny
    exact hny
  have hψ_le_uc : ∀ ψ ∈ resRightSet D φ, ψ x ≤ u' + c := fun ψ hψ => by
    have hx_val : ψ x = ψ k' + c := by
      have hs := map_add ψ k' (c • 1)
      rw [map_smul, smul_eq_mul, (resRightSet_subset D φ hψ).1, mul_one] at hs
      exact hs
    linarith [hF_lt ψ hψ]
  let Fset := { ψ : WeakDual ℝ (selfAdjoint B) // ψ ∈ resRightSet D φ }
  let fFam : Fset → (B →ₚ[ℂ] ℂ) := fun ψ => stateToPos ⟨ψ.1, resRightSet_subset D φ ψ.2⟩
  let sx : B := cfc Real.sqrt (x : B)
  have hsx_sa : IsSelfAdjoint sx := IsSelfAdjoint.cfc
  have huc_nonneg : 0 ≤ u' + c := by
    obtain ⟨ψ₁, hψ₁⟩ := resRightSet_nonempty D hpos hφ.1
    have hle := hψ_le_uc ψ₁ hψ₁
    have hnn : 0 ≤ ψ₁ x := by
      have h1 := stateToPos_apply_sa ⟨ψ₁, resRightSet_subset D φ hψ₁⟩ x
      have h2 := Complex.nonneg_iff.mp ((stateToPos ⟨ψ₁, resRightSet_subset D φ hψ₁⟩).map_nonneg hx0)
      change (stateToPos ⟨ψ₁, _⟩ (x : B)) = (ψ₁ x : ℂ) at h1
      rw [h1, Complex.ofReal_re] at h2
      exact h2.1
    linarith
  have hπψ_sx : ∀ ψ : Fset, ‖(fFam ψ).gnsStarAlgHom sx‖ ^ 2 ≤ u' + c := fun ψ => by
    let fψ := fFam ψ
    have hpre : ∀ y : B, ‖fψ.gnsStarAlgHom sx (fψ.toPreGNS y : fψ.GNS)‖ ^ 2 ≤
        (u' + c) * ‖(fψ.toPreGNS y : fψ.GNS)‖ ^ 2 := fun y => by
      have h1 : fψ.gnsStarAlgHom sx (fψ.toPreGNS y : fψ.GNS) = (fψ.toPreGNS (sx * y) : fψ.GNS) := by
        change (fψ.gnsNonUnitalStarAlgHom sx) ((fψ.toPreGNS y : fψ.PreGNS) : fψ.GNS) = _
        simp [PositiveLinearMap.gnsNonUnitalStarAlgHom,
          ContinuousLinearMap.completion_apply_coe, PositiveLinearMap.leftMulMapPreGNS]
      rw [h1, Completion.norm_coe, Completion.norm_coe]
      have hsq1 : (‖fψ.toPreGNS (sx * y)‖ ^ 2 : ℂ) = fψ (star (sx * y) * (sx * y)) :=
        PositiveLinearMap.preGNS_norm_sq fψ _
      have hsq2 : (‖fψ.toPreGNS y‖ ^ 2 : ℂ) = fψ (star y * y) :=
        PositiveLinearMap.preGNS_norm_sq fψ _
      have hre1 : ‖fψ.toPreGNS (sx * y)‖ ^ 2 = (fψ (star y * (x : B) * y)).re := by
        have := congrArg Complex.re hsq1
        norm_cast at this
        rw [this]
        congr 2
        rw [star_mul, hsx_sa.star_eq]
        calc star y * sx * (sx * y) = star y * (sx * sx) * y := by noncomm_ring
          _ = star y * (x : B) * y := by rw [cfc_sqrt_mul_sqrt hx0]
      have hre2 : ‖fψ.toPreGNS y‖ ^ 2 = (fψ (star y * y)).re := by
        have := congrArg Complex.re hsq2
        norm_cast at this
      rw [hre1, hre2]
      have hden0 : 0 ≤ (fψ (star y * y)).re :=
        (Complex.nonneg_iff.mp (fψ.map_nonneg (star_mul_self_nonneg y))).1
      by_cases hy0 : (fψ (star y * y)).re = 0
      · rw [hy0, mul_zero]
        have hcs := positiveLinearMap_cs fψ y ((x : B) * y)
        have hmul_eq : star y * ((x : B) * y) = star y * (x : B) * y := by noncomm_ring
        rw [hmul_eq, hy0, zero_mul] at hcs
        have hzero : fψ (star y * (x : B) * y) = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
        rw [hzero, Complex.zero_re]
      · have hypos : 0 < (fψ (star y * y)).re := lt_of_le_of_ne hden0 (Ne.symm hy0)
        obtain ⟨ψ', hψ', hconj⟩ := resRightSet_conj D hφ ψ.2 hypos
        have hle := hψ_le_uc ψ' hψ'
        rw [hconj x] at hle
        exact (div_le_iff₀ hypos).mp hle
    have hGNS : ∀ v : fψ.GNS, ‖fψ.gnsStarAlgHom sx v‖ ^ 2 ≤ (u' + c) * ‖v‖ ^ 2 := fun v => by
      have hdense : DenseRange (fun y : B => (fψ.toPreGNS y : fψ.GNS)) :=
        (Completion.denseRange_coe (α := fψ.PreGNS)).comp
          fψ.toPreGNS.surjective.denseRange (Completion.continuous_coe _)
      refine hdense.induction_on v ?_ hpre
      exact isClosed_le ((continuous_norm.comp (fψ.gnsStarAlgHom sx).continuous).pow 2)
        (continuous_const.mul (continuous_norm.pow 2))
    have hop : ‖fψ.gnsStarAlgHom sx‖ ≤ Real.sqrt (u' + c) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
      have hsq : ‖fψ.gnsStarAlgHom sx v‖ ^ 2 ≤ (Real.sqrt (u' + c) * ‖v‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt huc_nonneg]
        exact hGNS v
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).2
    change ‖fψ.gnsStarAlgHom sx‖ ^ 2 ≤ u' + c
    calc ‖fψ.gnsStarAlgHom sx‖ ^ 2 ≤ Real.sqrt (u' + c) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
      _ = u' + c := Real.sq_sqrt huc_nonneg
  have hx_norm_le : ‖(x : B)‖ ≤ u' + c := by
    have hsx_sq : sx * sx = (x : B) := cfc_sqrt_mul_sqrt hx0
    refine norm_sq_le_of_starAlgHom_family (fun ψ : Fset => (fFam ψ).gnsStarAlgHom)
      (fun b hb => ?_) hsx_sa hsx_sq huc_nonneg hπψ_sx
    refine resRightSet_null_ideal_eq_bot D hpos hφ fun ψ hψ => ?_
    let fψ := stateToPos ⟨ψ, resRightSet_subset D φ hψ⟩
    have h1 : fψ.gnsStarAlgHom b (fψ.toPreGNS 1 : fψ.GNS) = 0 := by
      have := hb ⟨ψ, hψ⟩
      change fψ.gnsStarAlgHom b = 0 at this
      rw [this, ContinuousLinearMap.zero_apply]
    have h2 : fψ.gnsStarAlgHom b (fψ.toPreGNS 1 : fψ.GNS) = (fψ.toPreGNS (b * 1) : fψ.GNS) := by
      change (fψ.gnsNonUnitalStarAlgHom b) ((fψ.toPreGNS 1 : fψ.PreGNS) : fψ.GNS) = _
      simp [PositiveLinearMap.gnsNonUnitalStarAlgHom,
        ContinuousLinearMap.completion_apply_coe, PositiveLinearMap.leftMulMapPreGNS]
    rw [h2, mul_one] at h1
    have hnorm0 : ‖fψ.toPreGNS b‖ = 0 := by
      have := congrArg norm h1
      simpa [Completion.norm_coe] using this
    have hsq := PositiveLinearMap.preGNS_norm_sq fψ (fψ.toPreGNS b)
    change (‖fψ.toPreGNS b‖ ^ 2 : ℂ) = fψ (star b * b) at hsq
    simpa [hnorm0] using hsq.symm
  have hψ₀_le : ψ₀ x ≤ ‖(x : B)‖ := (le_abs_self _).trans (hψ₀.2 x)
  have hψ₀_x : ψ₀ x = ψ₀ k' + c := by
    have hs := map_add ψ₀ k' (c • 1)
    rw [map_smul, smul_eq_mul, hψ₀.1, mul_one] at hs
    exact hs
  linarith

end RightRestriction

section ProductStatesAndUnitalBound

private noncomputable def weakCVal {E : Type*} [CStarAlgebra E]
    (φ : WeakDual ℝ (selfAdjoint E)) : E →ₗ[ℂ] ℂ where
  toFun x := (φ (saRealPart x) : ℂ) + I * (φ (saImagPart x) : ℂ)
  map_add' x y := by
    simp only [saRealPart_add, saImagPart_add, map_add, Complex.ofReal_add]
    ring
  map_smul' c x := by
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * I := (Complex.re_add_im c).symm
    rw [hc]
    have h1 : (c.re : ℂ) • x = c.re • x := Complex.coe_smul c.re x
    have h2 : ((c.im : ℂ) * I) • x = c.im • (I • x) := by
      rw [mul_smul, Complex.coe_smul]
    rw [add_smul, h1, h2, saRealPart_add, saImagPart_add, saRealPart_smul_real,
      saImagPart_smul_real, saRealPart_smul_real, saImagPart_smul_real,
      saRealPart_I_smul, saImagPart_I_smul]
    simp only [map_add, map_smul, map_neg, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_neg, RingHom.id_apply]
    ring_nf
    rw [I_sq]
    ring

private lemma weakCVal_add_dual {E : Type*} [CStarAlgebra E]
    (φ₁ φ₂ : WeakDual ℝ (selfAdjoint E)) (x : E) :
    weakCVal (φ₁ + φ₂) x = weakCVal φ₁ x + weakCVal φ₂ x := by
  change ((φ₁ (saRealPart x) + φ₂ (saRealPart x) : ℝ) : ℂ) +
      I * ((φ₁ (saImagPart x) + φ₂ (saImagPart x) : ℝ) : ℂ) =
    ((φ₁ (saRealPart x) : ℂ) + I * (φ₁ (saImagPart x) : ℂ)) +
      ((φ₂ (saRealPart x) : ℂ) + I * (φ₂ (saImagPart x) : ℂ))
  push_cast
  ring

private lemma weakCVal_smul_dual {E : Type*} [CStarAlgebra E]
    (r : ℝ) (φ : WeakDual ℝ (selfAdjoint E)) (x : E) :
    weakCVal (r • φ) x = (r : ℂ) * weakCVal φ x := by
  change ((r * φ (saRealPart x) : ℝ) : ℂ) + I * ((r * φ (saImagPart x) : ℝ) : ℂ) =
    (r : ℂ) * ((φ (saRealPart x) : ℂ) + I * (φ (saImagPart x) : ℂ))
  push_cast
  ring

private lemma weakCVal_continuous {E : Type*} [CStarAlgebra E] (x : E) :
    Continuous (fun φ : WeakDual ℝ (selfAdjoint E) => weakCVal φ x) := by
  change Continuous (fun φ : WeakDual ℝ (selfAdjoint E) =>
    (φ (saRealPart x) : ℂ) + I * (φ (saImagPart x) : ℂ))
  exact (Complex.continuous_ofReal.comp (WeakBilin.eval_continuous _ (saRealPart x))).add
    (continuous_const.mul
      (Complex.continuous_ofReal.comp (WeakBilin.eval_continuous _ (saImagPart x))))

private noncomputable def prodEval {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : WeakDual ℝ (selfAdjoint A)) (ψ : WeakDual ℝ (selfAdjoint B)) :
    (A ⊗[ℂ] B) →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => weakCVal φ a * weakCVal ψ b
          map_add' := fun b₁ b₂ => by simp [map_add, mul_add]
          map_smul' := fun c b => by simp [map_smul]; ring }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => by simp [map_add, add_mul]
      map_smul' := fun c a => LinearMap.ext fun b => by simp [map_smul]; ring }

private lemma prodEval_tmul {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : WeakDual ℝ (selfAdjoint A)) (ψ : WeakDual ℝ (selfAdjoint B)) (a : A) (b : B) :
    prodEval φ ψ (a ⊗ₜ[ℂ] b) = weakCVal φ a * weakCVal ψ b :=
  TensorProduct.lift.tmul a b

private lemma prodEval_add_left {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ₁ φ₂ : WeakDual ℝ (selfAdjoint A)) (ψ : WeakDual ℝ (selfAdjoint B)) (w : A ⊗[ℂ] B) :
    prodEval (φ₁ + φ₂) ψ w = prodEval φ₁ ψ w + prodEval φ₂ ψ w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [prodEval_tmul, weakCVal_add_dual, add_mul]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    ring

private lemma prodEval_smul_left {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (r : ℝ) (φ : WeakDual ℝ (selfAdjoint A)) (ψ : WeakDual ℝ (selfAdjoint B)) (w : A ⊗[ℂ] B) :
    prodEval (r • φ) ψ w = (r : ℂ) * prodEval φ ψ w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [prodEval_tmul, weakCVal_smul_dual, mul_assoc]
  | add x y hx hy =>
    simp only [map_add, hx, hy, mul_add]

private lemma prodEval_continuous_left {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ψ : WeakDual ℝ (selfAdjoint B)) (w : A ⊗[ℂ] B) :
    Continuous (fun φ : WeakDual ℝ (selfAdjoint A) => (prodEval φ ψ w).re) := by
  refine Complex.continuous_re.comp ?_
  induction w using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact continuous_const
  | tmul a b =>
    simp only [prodEval_tmul]
    exact (weakCVal_continuous a).mul continuous_const
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy

private lemma prodState_ineq_extreme {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    (D : CStarSeminormData A B) [PartialOrder (UnitalTensorN D)] [StarOrderedRing (UnitalTensorN D)]
    (hpos : ∀ a : A, ∀ b : B, a ≠ 0 → b ≠ 0 → 0 < D.N (a ⊗ₜ[ℂ] b))
    {φ : WeakDual ℝ (selfAdjoint A)} (hφ : φ ∈ Set.extremePoints ℝ (StateSet A))
    {ψ : WeakDual ℝ (selfAdjoint B)} (hψ : ψ ∈ StateSet B)
    (u z : A ⊗[ℂ] B) :
    0 ≤ (prodEval φ ψ (star z * z)).re ∧
      (prodEval φ ψ (star z * (star u * u) * z)).re ≤ D.N u ^ 2 * (prodEval φ ψ (star z * z)).re := by
  haveI : Nontrivial B := ⟨⟨1, 0, fun h10 => by
    have h1 := hψ.1
    have h0 : ψ 0 = 0 := map_zero ψ
    have h10sa : (1 : selfAdjoint B) = 0 := Subtype.ext h10
    rw [h10sa, h0] at h1
    linarith⟩⟩
  have hψ_res : ψ ∈ resRightSet D φ := by
    rw [resRightSet_eq_stateSet D hpos hφ]
    exact hψ
  obtain ⟨ω, hω, hω_eq⟩ := hψ_res
  let f : UnitalTensorN D →ₚ[ℂ] ℂ := stateToPos ⟨ω, hω.1⟩
  have hprod_eq : ∀ w : A ⊗[ℂ] B, prodEval φ ψ w = f (toUnitalTensor D w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp [map_zero]
    | tmul a b =>
      rw [prodEval_tmul, pure_state_factorization D hφ hω a b]
      congr 1
      have hrb : weakCVal ψ b = f (unitalInr D b) := by
        have h1 : ∀ y : selfAdjoint B, ψ y = ω (saMap (unitalInr D) y) := fun y => by
          rw [← hω_eq]; rfl
        have hre : stateToStrong ⟨ω, hω.1⟩ (saRealPart (unitalInr D b)) = ψ (saRealPart b) := by
          have hs : saRealPart (unitalInr D b) = saMap (unitalInr D) (saRealPart b) := by
            ext
            change (2⁻¹ : ℝ) • (unitalInr D b + star (unitalInr D b)) =
              unitalInr D ((2⁻¹ : ℝ) • (b + star b))
            rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_add, map_star]
          change ω (saRealPart (unitalInr D b)) = ψ (saRealPart b)
          rw [hs, h1]
        have him : stateToStrong ⟨ω, hω.1⟩ (saImagPart (unitalInr D b)) = ψ (saImagPart b) := by
          have hs : saImagPart (unitalInr D b) = saMap (unitalInr D) (saImagPart b) := by
            ext
            change (2⁻¹ : ℝ) • (-(I • (unitalInr D b - star (unitalInr D b)))) =
              unitalInr D ((2⁻¹ : ℝ) • (-(I • (b - star b))))
            rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_neg, map_smul, map_sub,
              map_star]
          change ω (saImagPart (unitalInr D b)) = ψ (saImagPart b)
          rw [hs, h1]
        change (ψ (saRealPart b) : ℂ) + I * (ψ (saImagPart b) : ℂ) =
          (stateToStrong ⟨ω, hω.1⟩ (saRealPart (unitalInr D b)) : ℂ) +
            I * (stateToStrong ⟨ω, hω.1⟩ (saImagPart (unitalInr D b)) : ℂ)
        rw [hre, him]
      rw [hrb]
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy]
  rw [hprod_eq (star z * z), hprod_eq (star z * (star u * u) * z)]
  let tx : UnitalTensorN D := toUnitalTensor D u
  let tz : UnitalTensorN D := toUnitalTensor D z
  have hz_eq : toUnitalTensor D (star z * z) = star tz * tz := by
    rw [map_mul, map_star]
  have huzu_eq : toUnitalTensor D (star z * (star u * u) * z) = star tz * (star tx * tx) * tz := by
    rw [map_mul, map_mul, map_mul, map_star, map_star]
  rw [hz_eq, huzu_eq]
  have hnonneg_z : 0 ≤ (f (star tz * tz)).re :=
    (Complex.nonneg_iff.mp (f.map_nonneg (star_mul_self_nonneg tz))).1
  refine ⟨hnonneg_z, ?_⟩
  have htx_norm : ‖tx‖ = D.N u := norm_toTensorN D u
  have hsq_le : star tx * tx ≤ algebraMap ℝ (UnitalTensorN D) (D.N u ^ 2) := by
    have hsa : IsSelfAdjoint (star tx * tx) := (star_mul_self_nonneg tx).isSelfAdjoint
    have hnorm_sq : ‖star tx * tx‖ = D.N u ^ 2 := by
      rw [CStarRing.norm_star_mul_self, htx_norm, sq]
    simpa [hnorm_sq] using hsa.le_algebraMap_norm_self
  have hconj : star tz * (star tx * tx) * tz ≤
      star tz * algebraMap ℝ (UnitalTensorN D) (D.N u ^ 2) * tz :=
    star_left_conjugate_le_conjugate hsq_le tz
  have hconj' : star tz * (star tx * tx) * tz ≤ (D.N u ^ 2 : ℝ) • (star tz * tz) := by
    have hrhs : star tz * algebraMap ℝ (UnitalTensorN D) (D.N u ^ 2) * tz =
        (D.N u ^ 2 : ℝ) • (star tz * tz) := by
      rw [Algebra.algebraMap_eq_smul_one]
      have h1 : star tz * ((D.N u ^ 2 : ℝ) • (1 : UnitalTensorN D)) =
          (D.N u ^ 2 : ℝ) • star tz := by
        rw [mul_real_smul_comm, mul_one]
      rw [h1, real_smul_mul_assoc]
    exact hconj.trans_eq hrhs
  have hf_le := f.monotone hconj'
  have hsmul : f ((D.N u ^ 2 : ℝ) • (star tz * tz)) = ((D.N u ^ 2 : ℝ) : ℂ) * f (star tz * tz) := by
    rw [← Complex.coe_smul, map_smul, smul_eq_mul]
  change f (star tz * (star tx * tx) * tz) ≤ f ((D.N u ^ 2 : ℝ) • (star tz * tz)) at hf_le
  rw [hsmul] at hf_le
  have hle_re := (Complex.le_def.mp hf_le).1
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hle_re
  exact hle_re

private lemma prodState_ineq {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (D : CStarSeminormData A B)
    (hpos : ∀ a : A, ∀ b : B, a ≠ 0 → b ≠ 0 → 0 < D.N (a ⊗ₜ[ℂ] b))
    {φ : WeakDual ℝ (selfAdjoint A)} (hφ : φ ∈ StateSet A)
    {ψ : WeakDual ℝ (selfAdjoint B)} (hψ : ψ ∈ StateSet B)
    (u z : A ⊗[ℂ] B) :
    0 ≤ (prodEval φ ψ (star z * z)).re ∧
      (prodEval φ ψ (star z * (star u * u) * z)).re ≤ D.N u ^ 2 * (prodEval φ ψ (star z * z)).re := by
  letI := CStarAlgebra.spectralOrder A
  haveI := CStarAlgebra.spectralOrderedRing A
  letI := CStarAlgebra.spectralOrder B
  haveI := CStarAlgebra.spectralOrderedRing B
  letI := CStarAlgebra.spectralOrder (UnitalTensorN D)
  haveI := CStarAlgebra.spectralOrderedRing (UnitalTensorN D)
  let good : Set (WeakDual ℝ (selfAdjoint A)) :=
    { φ' | 0 ≤ (prodEval φ' ψ (star z * z)).re ∧
      (prodEval φ' ψ (star z * (star u * u) * z)).re ≤
        D.N u ^ 2 * (prodEval φ' ψ (star z * z)).re }
  have hconv : Convex ℝ good := by
    intro φ₁ h₁ φ₂ h₂ a b ha hb hab
    have hl1 := prodEval_add_left (a • φ₁) (b • φ₂) ψ (star z * z)
    have hl2 := prodEval_add_left (a • φ₁) (b • φ₂) ψ (star z * (star u * u) * z)
    have hs1a := prodEval_smul_left a φ₁ ψ (star z * z)
    have hs1b := prodEval_smul_left b φ₂ ψ (star z * z)
    have hs2a := prodEval_smul_left a φ₁ ψ (star z * (star u * u) * z)
    have hs2b := prodEval_smul_left b φ₂ ψ (star z * (star u * u) * z)
    have hr1 : (prodEval (a • φ₁ + b • φ₂) ψ (star z * z)).re =
        a * (prodEval φ₁ ψ (star z * z)).re + b * (prodEval φ₂ ψ (star z * z)).re := by
      rw [hl1, Complex.add_re, hs1a, hs1b]
      simp [Complex.mul_re]
    have hr2 : (prodEval (a • φ₁ + b • φ₂) ψ (star z * (star u * u) * z)).re =
        a * (prodEval φ₁ ψ (star z * (star u * u) * z)).re +
          b * (prodEval φ₂ ψ (star z * (star u * u) * z)).re := by
      rw [hl2, Complex.add_re, hs2a, hs2b]
      simp [Complex.mul_re]
    refine ⟨?_, ?_⟩
    · rw [hr1]
      exact add_nonneg (mul_nonneg ha h₁.1) (mul_nonneg hb h₂.1)
    · rw [hr1, hr2]
      nlinarith [h₁.2, h₂.2]
  have hclosed : IsClosed good := by
    have hc1 : IsClosed { φ' : WeakDual ℝ (selfAdjoint A) |
        0 ≤ (prodEval φ' ψ (star z * z)).re } :=
      isClosed_le continuous_const (prodEval_continuous_left ψ (star z * z))
    have hc2 : IsClosed { φ' : WeakDual ℝ (selfAdjoint A) |
        (prodEval φ' ψ (star z * (star u * u) * z)).re ≤
          D.N u ^ 2 * (prodEval φ' ψ (star z * z)).re } :=
      isClosed_le (prodEval_continuous_left ψ (star z * (star u * u) * z))
        (continuous_const.mul (prodEval_continuous_left ψ (star z * z)))
    exact hc1.inter hc2
  have hext : Set.extremePoints ℝ (StateSet A) ⊆ good := fun φ' hφ' =>
    prodState_ineq_extreme D hpos hφ' hψ u z
  have hsub : StateSet A ⊆ good := by
    haveI : LocallyConvexSpace ℝ (WeakDual ℝ (selfAdjoint A)) := WeakBilin.locallyConvexSpace
    rw [← closure_convexHull_extremePoints (isCompact_stateSet A) (convex_stateSet A)]
    exact hclosed.closure_subset_iff.mpr (convexHull_min hext hconv)
  exact hsub hφ

private lemma vectorState_mem {E : Type*} [CStarAlgebra E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : E →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {ξ : H} (h1 : π 1 ξ = ξ) (hnorm : ‖ξ‖ = 1) :
    ∃ φ : WeakDual ℝ (selfAdjoint E), φ ∈ StateSet E ∧
      ∀ x : E, weakCVal φ x = ⟪ξ, π x ξ⟫_ℂ := by
  let Lfun : selfAdjoint E → ℝ := fun x => (⟪ξ, π (x : E) ξ⟫_ℂ).re
  have hlin : ∀ x y : selfAdjoint E, Lfun (x + y) = Lfun x + Lfun y := fun x y => by
    dsimp [Lfun]
    simp [map_add, inner_add_right, Complex.add_re]
  have hsmul : ∀ (c : ℝ) (x : selfAdjoint E), Lfun (c • x) = c * Lfun x := fun c x => by
    dsimp [Lfun]
    have hcs : c • (x : E) = (c : ℂ) • (x : E) := (Complex.coe_smul c (x : E)).symm
    change (⟪ξ, π (c • (x : E)) ξ⟫_ℂ).re = c * (⟪ξ, π (x : E) ξ⟫_ℂ).re
    rw [hcs, map_smul, ContinuousLinearMap.smul_apply, inner_smul_right, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hbound : ∀ x : selfAdjoint E, |Lfun x| ≤ 1 * ‖x‖ := fun x => by
    rw [one_mul]
    calc |(⟪ξ, π (x : E) ξ⟫_ℂ).re|
        ≤ ‖⟪ξ, π (x : E) ξ⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖ξ‖ * ‖π (x : E) ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖π (x : E)‖ * ‖ξ‖) := by
          gcongr
          exact (π (x : E)).le_opNorm ξ
      _ ≤ 1 * (‖(x : E)‖ * 1) := by
          gcongr
          · exact hnorm.le
          · exact NonUnitalStarAlgHom.norm_apply_le π (x : E)
          · exact hnorm.le
      _ = ‖x‖ := by
          rw [one_mul, mul_one]
          rfl
  let Lstrong : StrongDual ℝ (selfAdjoint E) :=
    ({ toFun := Lfun
       map_add' := hlin
       map_smul' := hsmul } : selfAdjoint E →ₗ[ℝ] ℝ).mkContinuous 1 hbound
  let φ : WeakDual ℝ (selfAdjoint E) := StrongDual.toWeakDual Lstrong
  have hφ1 : φ 1 = 1 := by
    change (⟪ξ, π 1 ξ⟫_ℂ).re = 1
    rw [h1, inner_self_eq_norm_sq_to_K, hnorm]
    norm_num
  have hφ2 : ∀ x : selfAdjoint E, |φ x| ≤ ‖x‖ := fun x => by
    change |Lfun x| ≤ ‖x‖
    exact (hbound x).trans_eq (one_mul _)
  refine ⟨φ, ⟨hφ1, hφ2⟩, fun x => ?_⟩
  have hsa_inner : ∀ y : selfAdjoint E, ⟪ξ, π (y : E) ξ⟫_ℂ = ((⟪ξ, π (y : E) ξ⟫_ℂ).re : ℂ) :=
    fun y => by
      have hsa : star (π (y : E)) = π (y : E) := by
        rw [← map_star, y.2.star_eq]
      have hconj : (starRingEnd ℂ) ⟪ξ, π (y : E) ξ⟫_ℂ = ⟪ξ, π (y : E) ξ⟫_ℂ := by
        rw [inner_conj_symm]
        have hadj : ⟪π (y : E) ξ, ξ⟫_ℂ = ⟪ξ, star (π (y : E)) ξ⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        rw [hadj, hsa]
      exact (Complex.conj_eq_iff_re.mp hconj).symm
  have hx := coe_saRealPart_add_I_smul_saImagPart x
  calc weakCVal φ x
      = ((⟪ξ, π (saRealPart x : E) ξ⟫_ℂ).re : ℂ) +
          I * ((⟪ξ, π (saImagPart x : E) ξ⟫_ℂ).re : ℂ) := rfl
    _ = ⟪ξ, π (saRealPart x : E) ξ⟫_ℂ + I * ⟪ξ, π (saImagPart x : E) ξ⟫_ℂ := by
        rw [← hsa_inner (saRealPart x), ← hsa_inner (saImagPart x)]
    _ = ⟪ξ, π x ξ⟫_ℂ := by
        conv_rhs => rw [← hx]
        rw [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          inner_add_right, inner_smul_right]

private def IsCyclicOrtho {E : Type*} [CStarAlgebra E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : E →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (S : Set H) : Prop :=
  (∀ ξ ∈ S, π 1 ξ = ξ ∧ ‖ξ‖ = 1) ∧
    (∀ ξ₁ ∈ S, ∀ ξ₂ ∈ S, ξ₁ ≠ ξ₂ → ∀ a₁ a₂ : E, ⟪π a₁ ξ₁, π a₂ ξ₂⟫_ℂ = 0)

private lemma exists_maximal_cyclicOrtho {E : Type*} [CStarAlgebra E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : E →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    ∃ S₀ : Set H, IsCyclicOrtho π S₀ ∧
      ∀ x : H, π 1 x ∈ (Submodule.span ℂ { v : H | ∃ a : E, ∃ ξ ∈ S₀, v = π a ξ }).topologicalClosure := by
  obtain ⟨S₀, hS₀_max⟩ := zorn_subset { S : Set H | IsCyclicOrtho π S } fun c hc hchain => by
    refine ⟨⋃₀ c, ⟨fun ξ ⟨S, hSc, hξS⟩ => (hc hSc).1 ξ hξS,
        fun ξ₁ ⟨S₁, hS₁, hξ₁⟩ ξ₂ ⟨S₂, hS₂, hξ₂⟩ hne a₁ a₂ => ?_⟩,
      fun S hSc => Set.subset_sUnion_of_mem hSc⟩
    rcases hchain.total hS₁ hS₂ with h12 | h21
    · exact (hc hS₂).2 ξ₁ (h12 hξ₁) ξ₂ hξ₂ hne a₁ a₂
    · exact (hc hS₁).2 ξ₁ hξ₁ ξ₂ (h21 hξ₂) hne a₁ a₂
  have hS₀ : IsCyclicOrtho π S₀ := hS₀_max.prop
  have hmax : ∀ S, IsCyclicOrtho π S → S₀ ⊆ S → S ⊆ S₀ :=
    fun S hS hsub => hS₀_max.le_of_ge hS hsub
  refine ⟨S₀, hS₀, fun x => ?_⟩
  let M : Submodule ℂ H := Submodule.span ℂ { v : H | ∃ a : E, ∃ ξ ∈ S₀, v = π a ξ }
  let K : Submodule ℂ H := M.topologicalClosure
  haveI : CompleteSpace K := M.isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨y, hyK, z, hzK, hyz⟩ := K.exists_add_mem_mem_orthogonal (π 1 x)
  have hfix : ∀ v ∈ K, π 1 v = v := fun v hv => by
    have hfixM : ∀ w ∈ M, π 1 w = w := fun w hw => by
      refine Submodule.span_induction (fun u hu => ?_) ?_ (fun u₁ u₂ _ _ h₁ h₂ => ?_)
        (fun c u _ hu => ?_) hw
      · obtain ⟨a, ξ, _, rfl⟩ := hu
        rw [← ContinuousLinearMap.mul_apply, ← map_mul, one_mul]
      · simp
      · simp [map_add, h₁, h₂]
      · simp [map_smul, hu]
    have hcl : IsClosed { w : H | π 1 w = w } := isClosed_eq (π 1).continuous continuous_id
    exact (hcl.closure_subset_iff.mpr fun w hw => hfixM w hw) hv
  have hz_fix : π 1 z = z := by
    have hz_eq : z = π 1 x - y := eq_sub_of_add_eq' hyz.symm
    rw [hz_eq, map_sub, ← ContinuousLinearMap.mul_apply, ← map_mul, one_mul, hfix y hyK]
  have hz0 : z = 0 := by
    by_contra hzne
    let w₀ : H := ‖z‖⁻¹ • z
    have hw₀_norm : ‖w₀‖ = 1 := by
      simp [w₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzne)]
    have hw₀_fix : π 1 w₀ = w₀ := by
      simp [w₀, hz_fix]
    have hw₀_orth : ∀ a : E, ∀ ξ ∈ S₀, ⟪π a ξ, w₀⟫_ℂ = 0 := fun a ξ hξ => by
      have hmem : π a ξ ∈ K := Submodule.le_topologicalClosure M
        (Submodule.subset_span ⟨a, ξ, hξ, rfl⟩)
      have h0 := (Submodule.mem_orthogonal' K z).1 hzK (π a ξ) hmem
      rw [inner_eq_zero_symm] at h0
      simp [w₀, inner_smul_right, h0]
    have hw₀_notin : w₀ ∉ S₀ := fun hw₀S => by
      have h0 := hw₀_orth 1 w₀ hw₀S
      rw [hw₀_fix, inner_self_eq_norm_sq_to_K, hw₀_norm] at h0
      norm_num at h0
    have hS' : IsCyclicOrtho π (insert w₀ S₀) := by
      refine ⟨fun ξ hξ => ?_, fun ξ₁ h₁ ξ₂ h₂ hne a₁ a₂ => ?_⟩
      · rcases hξ with rfl | hξ
        · exact ⟨hw₀_fix, hw₀_norm⟩
        · exact hS₀.1 ξ hξ
      · rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
        · exact absurd rfl hne
        · have hadj : ⟪π a₁ w₀, π a₂ ξ₂⟫_ℂ =
              (starRingEnd ℂ) ⟪π (star a₁ * a₂) ξ₂, w₀⟫_ℂ := by
            rw [inner_conj_symm, map_mul, map_star, ContinuousLinearMap.mul_apply,
              ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
          rw [hadj, hw₀_orth (star a₁ * a₂) ξ₂ h₂, map_zero]
        · have hadj : ⟪π a₁ ξ₁, π a₂ w₀⟫_ℂ = ⟪π (star a₂ * a₁) ξ₁, w₀⟫_ℂ := by
            rw [map_mul, map_star, ContinuousLinearMap.mul_apply,
              ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
          rw [hadj, hw₀_orth (star a₂ * a₁) ξ₁ h₁]
        · exact hS₀.2 ξ₁ h₁ ξ₂ h₂ hne a₁ a₂
    have hsub := hmax (insert w₀ S₀) hS' (Set.subset_insert w₀ S₀)
    exact hw₀_notin (hsub (Set.mem_insert w₀ S₀))
  rw [hyz, hz0, add_zero]
  exact hyK

private lemma norm_sum_sq_of_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have hc : (‖∑ i ∈ s, f i‖ ^ 2 : ℂ) = ((∑ i ∈ s, ‖f i‖ ^ 2 : ℝ) : ℂ) := by
    have h_in : ∀ x : H, (‖x‖ ^ 2 : ℂ) = ⟪x, x⟫_ℂ := fun x => by
      simpa using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm
    rw [h_in, sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · exact (h_in (f i)).symm
    · intro j hj hji
      exact horth i hi j hj hji.symm
    · intro hi'
      exact absurd hi hi'
  exact_mod_cast hc

lemma unital_takesaki_min_le {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (D : CStarSeminormData A B)
    (hpos : ∀ a : A, ∀ b : B, a ≠ 0 → b ≠ 0 → 0 < D.N (a ⊗ₜ[ℂ] b))
    (u : A ⊗[ℂ] B) :
    minSeminorm u ≤ D.N u := by
  by_cases hsub : Subsingleton A ∨ Subsingleton B
  · have hu0 : u = 0 := by
      rcases hsub with hA | hB
      · induction u using TensorProduct.induction_on with
        | zero => rfl
        | tmul a b => simp [Subsingleton.elim a 0]
        | add x y hx hy => simp [hx, hy]
      · induction u using TensorProduct.induction_on with
        | zero => rfl
        | tmul a b => simp [Subsingleton.elim b 0]
        | add x y hx hy => simp [hx, hy]
    rw [hu0, map_zero]
    exact MinSeminormed.minSeminorm_le_of_all fun _ _ _ _ _ _ _ _ _ _ => by
      rw [map_zero, ContinuousLinearMap.opNorm_zero]
  haveI : Nontrivial A := not_subsingleton_iff_nontrivial.mp (fun h => hsub (Or.inl h))
  haveI : Nontrivial B := not_subsingleton_iff_nontrivial.mp (fun h => hsub (Or.inr h))
  refine MinSeminormed.minSeminorm_le_of_all fun H K _ _ _ _ _ _ πA πB => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (apply_nonneg D.N u) fun v => ?_
  obtain ⟨S₀, hS₀, hS₀_dense⟩ := exists_maximal_cyclicOrtho πA
  obtain ⟨T₀, hT₀, hT₀_dense⟩ := exists_maximal_cyclicOrtho πB
  let ι : H → K → HilbertTensor H K := fun x y => ((x ⊗ₜ[ℂ] y : H ⊗[ℂ] K) : HilbertTensor H K)
  have hsingle : ∀ (ξ : H) (_ : ξ ∈ S₀) (η : K) (_ : η ∈ T₀) (z : A ⊗[ℂ] B),
      ‖tensorRep πA πB u (tensorRep πA πB z (ι ξ η))‖ ^ 2 ≤
        D.N u ^ 2 * ‖tensorRep πA πB z (ι ξ η)‖ ^ 2 := fun ξ hξ η hη z => by
    obtain ⟨φ, hφ, hφ_eq⟩ := vectorState_mem πA (hS₀.1 ξ hξ).1 (hS₀.1 ξ hξ).2
    obtain ⟨ψ, hψ, hψ_eq⟩ := vectorState_mem πB (hT₀.1 η hη).1 (hT₀.1 η hη).2
    have hprod_inner : ∀ w : A ⊗[ℂ] B,
        prodEval φ ψ w = ⟪ι ξ η, tensorRep πA πB w (ι ξ η)⟫_ℂ := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => simp [map_zero]
      | tmul a b =>
        rw [prodEval_tmul, hφ_eq a, hψ_eq b]
        change _ = ⟪ι ξ η, tensorOp (πA a) (πB b) (ι ξ η)⟫_ℂ
        have hcoe : tensorOp (πA a) (πB b) (ι ξ η) = ι (πA a ξ) (πB b η) := by
          dsimp [tensorOp, ι]
          rw [ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul]
        rw [hcoe]
        dsimp [ι]
        rw [Completion.inner_coe, TensorProduct.inner_tmul]
      | add x y hx hy =>
        rw [map_add, map_add, ContinuousLinearMap.add_apply, inner_add_right, hx, hy]
    have hnorm_lhs : (‖tensorRep πA πB u (tensorRep πA πB z (ι ξ η))‖ ^ 2 : ℝ) =
        (prodEval φ ψ (star z * (star u * u) * z)).re := by
      have h1 : tensorRep πA πB u (tensorRep πA πB z (ι ξ η)) =
          tensorRep πA πB (u * z) (ι ξ η) := by
        rw [map_mul, ContinuousLinearMap.mul_apply]
      have h2 : ⟪tensorRep πA πB (u * z) (ι ξ η), tensorRep πA πB (u * z) (ι ξ η)⟫_ℂ =
          ⟪ι ξ η, tensorRep πA πB (star z * (star u * u) * z) (ι ξ η)⟫_ℂ := by
        have hstar : star (u * z) * (u * z) = star z * (star u * u) * z := by
          rw [star_mul]
          noncomm_ring
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← ContinuousLinearMap.mul_apply, ← map_star, ← map_mul, hstar]
      have hnsq : ∀ x : HilbertTensor H K, ‖x‖ ^ 2 = (⟪x, x⟫_ℂ).re := fun x => by
        have h1 : (‖x‖ ^ 2 : ℂ) = ⟪x, x⟫_ℂ := by
          simpa using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm
        rw [← Complex.ofReal_re (‖x‖ ^ 2), Complex.ofReal_pow]
        exact congrArg Complex.re h1
      rw [h1, hnsq, h2, ← hprod_inner]
    have hnorm_rhs : (‖tensorRep πA πB z (ι ξ η)‖ ^ 2 : ℝ) =
        (prodEval φ ψ (star z * z)).re := by
      have h2 : ⟪tensorRep πA πB z (ι ξ η), tensorRep πA πB z (ι ξ η)⟫_ℂ =
          ⟪ι ξ η, tensorRep πA πB (star z * z) (ι ξ η)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← ContinuousLinearMap.mul_apply, ← map_star, ← map_mul]
      have hnsq : ∀ x : HilbertTensor H K, ‖x‖ ^ 2 = (⟪x, x⟫_ℂ).re := fun x => by
        have h1 : (‖x‖ ^ 2 : ℂ) = ⟪x, x⟫_ℂ := by
          simpa using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm
        rw [← Complex.ofReal_re (‖x‖ ^ 2), Complex.ofReal_pow]
        exact congrArg Complex.re h1
      rw [hnsq, h2, ← hprod_inner]
    rw [hnorm_lhs, hnorm_rhs]
    exact (prodState_ineq D hpos hφ hψ u z).2
  have horth : ∀ (w₁ w₂ : A ⊗[ℂ] B) (ξ₁ : H) (_ : ξ₁ ∈ S₀) (η₁ : K) (_ : η₁ ∈ T₀)
      (ξ₂ : H) (_ : ξ₂ ∈ S₀) (η₂ : K) (_ : η₂ ∈ T₀),
      (ξ₁, η₁) ≠ (ξ₂, η₂) →
      ⟪tensorRep πA πB w₁ (ι ξ₁ η₁), tensorRep πA πB w₂ (ι ξ₂ η₂)⟫_ℂ = 0 := by
    intro w₁ w₂ ξ₁ hξ₁ η₁ hη₁ ξ₂ hξ₂ η₂ hη₂ hne
    induction w₁ using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, inner_add_left, hx, hy]
    | tmul a₁ b₁ =>
      induction w₂ using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [map_add, inner_add_right, hx, hy]
      | tmul a₂ b₂ =>
        have hcoe1 : tensorRep πA πB (a₁ ⊗ₜ[ℂ] b₁) (ι ξ₁ η₁) = ι (πA a₁ ξ₁) (πB b₁ η₁) := by
          change tensorOp (πA a₁) (πB b₁) (ι ξ₁ η₁) = _
          dsimp [tensorOp, ι]
          rw [ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul]
        have hcoe2 : tensorRep πA πB (a₂ ⊗ₜ[ℂ] b₂) (ι ξ₂ η₂) = ι (πA a₂ ξ₂) (πB b₂ η₂) := by
          change tensorOp (πA a₂) (πB b₂) (ι ξ₂ η₂) = _
          dsimp [tensorOp, ι]
          rw [ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul]
        rw [hcoe1, hcoe2]
        dsimp [ι]
        rw [Completion.inner_coe, TensorProduct.inner_tmul]
        by_cases hξ : ξ₁ = ξ₂
        · have hη : η₁ ≠ η₂ := fun h => hne (Prod.ext hξ h)
          rw [hT₀.2 η₁ hη₁ η₂ hη₂ hη b₁ b₂, mul_zero]
        · rw [hS₀.2 ξ₁ hξ₁ ξ₂ hξ₂ hξ a₁ a₂, zero_mul]
  let V : Submodule ℂ (HilbertTensor H K) :=
    Submodule.span ℂ { w : HilbertTensor H K |
      ∃ (ξ : H) (_ : ξ ∈ S₀) (η : K) (_ : η ∈ T₀) (z : A ⊗[ℂ] B),
        w = tensorRep πA πB z (ι ξ η) }
  have hV_bound : ∀ w ∈ V, ‖tensorRep πA πB u w‖ ≤ D.N u * ‖w‖ := fun w hw => by
    have hrep : ∃ (F : Finset { p : H × K // p.1 ∈ S₀ ∧ p.2 ∈ T₀ })
        (z : { p : H × K // p.1 ∈ S₀ ∧ p.2 ∈ T₀ } → A ⊗[ℂ] B),
        w = ∑ p ∈ F, tensorRep πA πB (z p) (ι p.1.1 p.1.2) := by
      refine Submodule.span_induction (fun y hy => ?_) ?_ (fun x y _ _ hx hy => ?_)
        (fun c x _ hx => ?_) hw
      · obtain ⟨ξ, hξ, η, hη, z₀, rfl⟩ := hy
        let p : { p : H × K // p.1 ∈ S₀ ∧ p.2 ∈ T₀ } := ⟨(ξ, η), hξ, hη⟩
        refine ⟨{p}, fun _ => z₀, ?_⟩
        simp [p]
      · exact ⟨∅, fun _ => 0, by simp⟩
      · obtain ⟨F₁, z₁, hx⟩ := hx
        obtain ⟨F₂, z₂, hy⟩ := hy
        classical
        refine ⟨F₁ ∪ F₂, fun p => (if p ∈ F₁ then z₁ p else 0) + (if p ∈ F₂ then z₂ p else 0), ?_⟩
        rw [hx, hy]
        simp_rw [map_add, ContinuousLinearMap.add_apply, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_subset Finset.subset_union_left]
          · refine Finset.sum_congr rfl fun p hp => by simp [hp]
          · intro p _ hp
            simp [hp]
        · rw [← Finset.sum_subset Finset.subset_union_right]
          · refine Finset.sum_congr rfl fun p hp => by simp [hp]
          · intro p _ hp
            simp [hp]
      · obtain ⟨F, z, rfl⟩ := hx
        refine ⟨F, fun p => c • z p, ?_⟩
        simp_rw [map_smul, ContinuousLinearMap.smul_apply, Finset.smul_sum]
    obtain ⟨F, z, rfl⟩ := hrep
    classical
    have hT_eq : tensorRep πA πB u (∑ p ∈ F, tensorRep πA πB (z p) (ι p.1.1 p.1.2)) =
        ∑ p ∈ F, tensorRep πA πB (u * z p) (ι p.1.1 p.1.2) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul, ContinuousLinearMap.mul_apply]
    have hnorm_lhs : ‖tensorRep πA πB u (∑ p ∈ F, tensorRep πA πB (z p) (ι p.1.1 p.1.2))‖ ^ 2 =
        ∑ p ∈ F, ‖tensorRep πA πB u (tensorRep πA πB (z p) (ι p.1.1 p.1.2))‖ ^ 2 := by
      rw [hT_eq]
      have hl := norm_sum_sq_of_orthogonal F (fun p => tensorRep πA πB (u * z p) (ι p.1.1 p.1.2))
        fun p hp q hq hpq => by
          have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
          exact horth (u * z p) (u * z q) p.1.1 p.2.1 p.1.2 p.2.2
            q.1.1 q.2.1 q.1.2 q.2.2 hpq'
      rw [hl]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul, ContinuousLinearMap.mul_apply]
    have hnorm_rhs : ‖∑ p ∈ F, tensorRep πA πB (z p) (ι p.1.1 p.1.2)‖ ^ 2 =
        ∑ p ∈ F, ‖tensorRep πA πB (z p) (ι p.1.1 p.1.2)‖ ^ 2 :=
      norm_sum_sq_of_orthogonal F (fun p => tensorRep πA πB (z p) (ι p.1.1 p.1.2))
        fun p hp q hq hpq => by
          have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
          exact horth (z p) (z q) p.1.1 p.2.1 p.1.2 p.2.2
            q.1.1 q.2.1 q.1.2 q.2.2 hpq'
    have hsq_le : ‖tensorRep πA πB u (∑ p ∈ F, tensorRep πA πB (z p) (ι p.1.1 p.1.2))‖ ^ 2 ≤
        (D.N u * ‖∑ p ∈ F, tensorRep πA πB (z p) (ι p.1.1 p.1.2)‖) ^ 2 := by
      rw [hnorm_lhs, mul_pow, hnorm_rhs, Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => hsingle p.1.1 p.2.1 p.1.2 p.2.2 (z p)
    exact (abs_le_of_sq_le_sq' hsq_le (mul_nonneg (apply_nonneg D.N u) (norm_nonneg _))).2
  have hVcl_bound : ∀ w ∈ V.topologicalClosure, ‖tensorRep πA πB u w‖ ≤ D.N u * ‖w‖ := fun w hw => by
    have hcl : IsClosed { x : HilbertTensor H K | ‖tensorRep πA πB u x‖ ≤ D.N u * ‖x‖ } :=
      isClosed_le (continuous_norm.comp (tensorRep πA πB u).continuous)
        (continuous_const.mul continuous_norm)
    exact (hcl.closure_subset_iff.mpr fun x hx => hV_bound x hx) hw
  have hmem_V : ∀ x : H, ∀ y : K, tensorOp (πA 1) (πB 1) (ι x y) ∈ V.topologicalClosure := by
    intro x y
    have hcoe_xy : tensorOp (πA 1) (πB 1) (ι x y) = ι (πA 1 x) (πB 1 y) := by
      dsimp [tensorOp, ι]
      rw [ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul]
    rw [hcoe_xy]
    let MA : Submodule ℂ H := Submodule.span ℂ { v : H | ∃ a : A, ∃ ξ ∈ S₀, v = πA a ξ }
    let MB : Submodule ℂ K := Submodule.span ℂ { v : K | ∃ b : B, ∃ η ∈ T₀, v = πB b η }
    have hstep1 : ∀ a₀ ∈ MA, ∀ b₀ ∈ MB, ι a₀ b₀ ∈ V := fun a₀ ha₀ b₀ hb₀ => by
      refine Submodule.span_induction (fun u₁ hu₁ => ?_) (by simp [ι, Completion.coe_zero])
        (fun u₁ u₂ _ _ h₁ h₂ => by
          have : ι (u₁ + u₂) b₀ = ι u₁ b₀ + ι u₂ b₀ := by
            simp [ι, TensorProduct.add_tmul, Completion.coe_add]
          rw [this]; exact V.add_mem h₁ h₂)
        (fun c u₁ _ hu₁ => by
          have : ι (c • u₁) b₀ = c • ι u₁ b₀ := by
            dsimp [ι]
            have hsm : ((c • u₁) ⊗ₜ[ℂ] b₀ : H ⊗[ℂ] K) = c • (u₁ ⊗ₜ[ℂ] b₀) :=
              TensorProduct.smul_tmul' c u₁ b₀
            rw [hsm, Completion.coe_smul]
          rw [this]; exact V.smul_mem c hu₁) ha₀
      obtain ⟨a, ξ, hξ, rfl⟩ := hu₁
      refine Submodule.span_induction (fun v₁ hv₁ => ?_) (by simp [ι, Completion.coe_zero])
        (fun v₁ v₂ _ _ h₁ h₂ => by
          have : ι (πA a ξ) (v₁ + v₂) = ι (πA a ξ) v₁ + ι (πA a ξ) v₂ := by
            simp [ι, TensorProduct.tmul_add, Completion.coe_add]
          rw [this]; exact V.add_mem h₁ h₂)
        (fun c v₁ _ hv₁ => by
          have : ι (πA a ξ) (c • v₁) = c • ι (πA a ξ) v₁ := by
            dsimp [ι]; rw [TensorProduct.tmul_smul, Completion.coe_smul]
          rw [this]; exact V.smul_mem c hv₁) hb₀
      obtain ⟨b, η, hη, rfl⟩ := hv₁
      have htmul : ι (πA a ξ) (πB b η) = tensorRep πA πB (a ⊗ₜ[ℂ] b) (ι ξ η) := by
        change _ = tensorOp (πA a) (πB b) (ι ξ η)
        dsimp [tensorOp, ι]
        rw [ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul]
      rw [htmul]
      exact Submodule.subset_span ⟨ξ, hξ, η, hη, a ⊗ₜ[ℂ] b, rfl⟩
    have htmul_cont_left : ∀ b₀ : K, Continuous (fun a₀ : H => ι a₀ b₀) := fun b₀ => by
      let L : H →ₗ[ℂ] HilbertTensor H K :=
        { toFun := fun a₀ => ι a₀ b₀
          map_add' := fun a₁ a₂ => by simp [ι, TensorProduct.add_tmul, Completion.coe_add]
          map_smul' := fun c a₀ => by
            dsimp [ι]
            have hsm : ((c • a₀) ⊗ₜ[ℂ] b₀ : H ⊗[ℂ] K) = c • (a₀ ⊗ₜ[ℂ] b₀) :=
              TensorProduct.smul_tmul' c a₀ b₀
            rw [hsm, Completion.coe_smul] }
      exact (L.mkContinuous ‖b₀‖ fun a₀ => by
        dsimp [L, ι]
        rw [Completion.norm_coe, TensorProduct.norm_tmul, mul_comm]).continuous
    have htmul_cont_right : ∀ a₀ : H, Continuous (fun b₀ : K => ι a₀ b₀) := fun a₀ => by
      let L : K →ₗ[ℂ] HilbertTensor H K :=
        { toFun := fun b₀ => ι a₀ b₀
          map_add' := fun b₁ b₂ => by simp [ι, TensorProduct.tmul_add, Completion.coe_add]
          map_smul' := fun c b₀ => by
            dsimp [ι]; rw [TensorProduct.tmul_smul, Completion.coe_smul] }
      exact (L.mkContinuous ‖a₀‖ fun b₀ => by
        dsimp [L, ι]
        rw [Completion.norm_coe, TensorProduct.norm_tmul]).continuous
    have hstep2 : ∀ a₀ ∈ MA, ι a₀ (πB 1 y) ∈ V.topologicalClosure := fun a₀ ha₀ => by
      have hcl : IsClosed { b₀ : K | ι a₀ b₀ ∈ V.topologicalClosure } :=
        V.isClosed_topologicalClosure.preimage (htmul_cont_right a₀)
      have hsub : (MB : Set K) ⊆ { b₀ : K | ι a₀ b₀ ∈ V.topologicalClosure } := fun b₀ hb₀ =>
        Submodule.le_topologicalClosure V (hstep1 a₀ ha₀ b₀ hb₀)
      exact (hcl.closure_subset_iff.mpr hsub) (hT₀_dense y)
    have hcl : IsClosed { a₀ : H | ι a₀ (πB 1 y) ∈ V.topologicalClosure } :=
      V.isClosed_topologicalClosure.preimage (htmul_cont_left (πB 1 y))
    have hsub : (MA : Set H) ⊆ { a₀ : H | ι a₀ (πB 1 y) ∈ V.topologicalClosure } :=
      fun a₀ ha₀ => hstep2 a₀ ha₀
    exact (hcl.closure_subset_iff.mpr hsub) (hS₀_dense x)
  have hP_mem : tensorOp (πA 1) (πB 1) v ∈ V.topologicalClosure := by
    have hcl : IsClosed { w : HilbertTensor H K | tensorOp (πA 1) (πB 1) w ∈ V.topologicalClosure } :=
      V.isClosed_topologicalClosure.preimage (tensorOp (πA 1) (πB 1)).continuous
    induction v using UniformSpace.Completion.induction_on with
    | hp => exact hcl
    | ih w =>
      induction w using TensorProduct.induction_on with
      | zero => simp [Completion.coe_zero, map_zero, Submodule.zero_mem]
      | add p q hp hq =>
        simp only [Completion.coe_add, map_add]
        exact V.topologicalClosure.add_mem hp hq
      | tmul x y => exact hmem_V x y
  have hPQ_eq : tensorOp (πA 1) (πB 1) = tensorRep πA πB ((1 : A) ⊗ₜ[ℂ] (1 : B)) := by
    simp [tensorRep, tensorRepLM]
  have hu_one : tensorRep πA πB u (tensorOp (πA 1) (πB 1) v) = tensorRep πA πB u v := by
    rw [hPQ_eq, ← ContinuousLinearMap.mul_apply, ← map_mul]
    congr 2
    rw [← Algebra.TensorProduct.one_def, mul_one]
  have hPQ_norm : ‖tensorOp (πA 1) (πB 1) v‖ ≤ ‖v‖ := by
    let P := tensorRep πA πB ((1 : A) ⊗ₜ[ℂ] (1 : B))
    have hP_proj : star P * P = P := by
      rw [← map_star, ← map_mul]
      congr 1
      change star ((1 : A) ⊗ₜ[ℂ] (1 : B)) * ((1 : A) ⊗ₜ[ℂ] (1 : B)) = (1 : A) ⊗ₜ[ℂ] (1 : B)
      rw [← Algebra.TensorProduct.one_def, star_one, mul_one]
    have hP_norm : ‖P‖ ≤ 1 := by
      have hsq : ‖P‖ ^ 2 = ‖P‖ := by
        rw [sq, ← CStarRing.norm_star_mul_self (x := P), hP_proj]
      nlinarith [norm_nonneg P]
    calc ‖tensorOp (πA 1) (πB 1) v‖ = ‖P v‖ := by rw [hPQ_eq]
      _ ≤ ‖P‖ * ‖v‖ := P.le_opNorm v
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hP_norm (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  calc ‖tensorRep πA πB u v‖
      = ‖tensorRep πA πB u (tensorOp (πA 1) (πB 1) v)‖ := by rw [hu_one]
    _ ≤ D.N u * ‖tensorOp (πA 1) (πB 1) v‖ := hVcl_bound _ hP_mem
    _ ≤ D.N u * ‖v‖ := mul_le_mul_of_nonneg_left hPQ_norm (apply_nonneg D.N u)

end ProductStatesAndUnitalBound

end UnitalTakesaki

section NonUnitalReduction

open Filter Topology

private noncomputable def directSumNonUnitalOp {E : Type*} [NonUnitalCStarAlgebra E]
    {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    [∀ i, CompleteSpace (G i)]
    (π : ∀ i, E →⋆ₙₐ[ℂ] (G i →L[ℂ] G i)) (e : E) :
    lp G 2 →L[ℂ] lp G 2 :=
  let hle_op : ∀ i, ‖π i e‖ ≤ ‖e‖ := fun i => NonUnitalStarAlgHom.norm_apply_le (π i) e
  let lm : lp G 2 →ₗ[ℂ] lp G 2 :=
    { toFun := fun v => ⟨fun i => π i e (v i), by
        have hv : Memℓp (fun i => ‖e‖ * ‖v i‖) 2 := (lp.memℓp v).norm.const_mul ‖e‖
        refine hv.mono fun i => ?_
        have h1 : ‖π i e (v i)‖ ≤ ‖e‖ * ‖v i‖ :=
          ((π i e).le_opNorm (v i)).trans
            (mul_le_mul_of_nonneg_right (hle_op i) (norm_nonneg _))
        simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg e) (norm_nonneg (v i)))]
          using h1⟩
      map_add' := fun v w => by ext i; simp [map_add]; rfl
      map_smul' := fun r v => by ext i; simp [map_smul] }
  lm.mkContinuous ‖e‖ fun v => by
    have h2r : (2 : ENNReal).toReal = 2 := rfl
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (norm_nonneg e) (norm_nonneg v))]
    refine Real.sqrt_le_sqrt ?_
    have hv_tsum : ‖v‖ ^ 2 = ∑' i : ι, ‖v i‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
      simpa [h2r] using h
    have hlv_tsum : ‖lm v‖ ^ 2 = ∑' i : ι, ‖π i e (v i)‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (lm v)
      simpa [h2r, lm] using h
    have hsumm_v : Summable (fun i : ι => ‖v i‖ ^ 2) := by
      have h := (lp.memℓp v).summable (by norm_num)
      simpa [h2r] using h
    have hsumm_rhs : Summable (fun i : ι => ‖e‖ ^ 2 * ‖v i‖ ^ 2) := hsumm_v.mul_left _
    have hle_pt : ∀ i : ι, ‖π i e (v i)‖ ^ 2 ≤ ‖e‖ ^ 2 * ‖v i‖ ^ 2 := fun i => by
      have h1 : ‖π i e (v i)‖ ≤ ‖e‖ * ‖v i‖ :=
        ((π i e).le_opNorm (v i)).trans
          (mul_le_mul_of_nonneg_right (hle_op i) (norm_nonneg _))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      simpa [mul_pow] using h2
    have hsumm_lhs : Summable (fun i : ι => ‖π i e (v i)‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle_pt hsumm_rhs
    have htsum := hsumm_lhs.tsum_le_tsum hle_pt hsumm_rhs
    rw [hlv_tsum]
    calc ∑' i : ι, ‖π i e (v i)‖ ^ 2 ≤ ∑' i : ι, ‖e‖ ^ 2 * ‖v i‖ ^ 2 := htsum
      _ = ‖e‖ ^ 2 * ∑' i : ι, ‖v i‖ ^ 2 := tsum_mul_left
      _ = (‖e‖ * ‖v‖) ^ 2 := by rw [← hv_tsum, mul_pow]

private noncomputable def directSumNonUnitalHom {E : Type*} [NonUnitalCStarAlgebra E]
    {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
    [∀ i, CompleteSpace (G i)]
    (π : ∀ i, E →⋆ₙₐ[ℂ] (G i →L[ℂ] G i)) :
    E →⋆ₙₐ[ℂ] (lp G 2 →L[ℂ] lp G 2) where
  toFun := directSumNonUnitalOp π
  map_mul' e₁ e₂ := by ext v i; simp [directSumNonUnitalOp, map_mul]
  map_zero' := by ext v i; simp [directSumNonUnitalOp, map_zero]
  map_add' e₁ e₂ := by ext v i; simp [directSumNonUnitalOp, map_add]; rfl
  map_smul' c e := by ext v i; simp [directSumNonUnitalOp, map_smul]
  map_star' e := by
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    simp only [lp.inner_eq_tsum]
    refine tsum_congr fun i' => ?_
    have hs : π i' (star e) = star (π i' e) := map_star (π i') e
    change ⟪w i', (π i' (star e)) (v i')⟫_ℂ = ⟪(π i' e) (w i'), v i'⟫_ℂ
    rw [hs, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma exists_faithful_rep {E : Type u} [NonUnitalCStarAlgebra E] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : E →⋆ₙₐ[ℂ] (H →L[ℂ] H)), ∀ e : E, ‖π e‖ = ‖e‖ := by
  let ι := { e : E // e ≠ 0 }
  have hrep : ∀ i : ι, ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (π : E →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H), π i.1 ξ ≠ 0 :=
    fun i => exists_gns_vector_ne_zero i.2
  let G : ι → Type u := fun i => (hrep i).choose
  letI : ∀ i, NormedAddCommGroup (G i) := fun i => (hrep i).choose_spec.choose
  letI : ∀ i, InnerProductSpace ℂ (G i) := fun i => (hrep i).choose_spec.choose_spec.choose
  letI : ∀ i, CompleteSpace (G i) := fun i => (hrep i).choose_spec.choose_spec.choose_spec.choose
  let πfam : ∀ i, E →⋆ₙₐ[ℂ] (G i →L[ℂ] G i) :=
    fun i => (hrep i).choose_spec.choose_spec.choose_spec.choose_spec.choose
  let ξfam : ∀ i, G i :=
    fun i => (hrep i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hξfam : ∀ i, πfam i i.1 (ξfam i) ≠ 0 :=
    fun i => (hrep i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let π₀ := directSumNonUnitalHom πfam
  have hinj : Function.Injective π₀ := by
    classical
    intro e₁ e₂ h
    by_contra hne
    have hsub : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr hne
    let i : ι := ⟨e₁ - e₂, hsub⟩
    have h0 : π₀ (e₁ - e₂) = 0 := by rw [map_sub, h, sub_self]
    have hu1 : (π₀ (e₁ - e₂) (lp.single 2 i (ξfam i))) i = 0 := by
      rw [h0]
      simp
    have hzero : πfam i i.1 (ξfam i) = 0 := by
      change πfam i (e₁ - e₂) (lp.single 2 i (ξfam i) i) = 0 at hu1
      simpa only [lp.single_apply, Pi.single_eq_same] using hu1
    exact hξfam i hzero
  refine ⟨lp G 2, inferInstance, inferInstance, inferInstance, π₀,
    fun e => NonUnitalStarAlgHom.norm_map π₀ hinj e⟩

private lemma exists_limit_op_of_dense {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} (F : Filter ι) [F.NeBot]
    (T : ι → H →L[ℂ] H) (V : Submodule ℂ H) (hV : Dense (V : Set H))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ᶠ i in F, ‖T i‖ ≤ M)
    (hconv : ∀ v ∈ V, ∃ y : H, Tendsto (fun i => T i v) F (𝓝 y)) :
    ∃ L : H →L[ℂ] H, ‖L‖ ≤ M ∧ ∀ w : H, Tendsto (fun i => T i w) F (𝓝 (L w)) := by
  have hall : ∀ w : H, ∃ y : H, Tendsto (fun i => T i w) F (𝓝 y) := fun w => by
    refine CompleteSpace.complete ?_
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    have hδ : 0 < ε / (5 * (M + 1)) := div_pos hε (by positivity)
    obtain ⟨v, hvw, hvV⟩ := Metric.dense_iff.mp hV w (ε / (5 * (M + 1))) hδ
    obtain ⟨y, hy⟩ := hconv v hvV
    have hS1 : ∀ᶠ i in F, dist (T i v) y < ε / 5 := hy (Metric.ball_mem_nhds y (by positivity))
    refine ⟨(fun i => T i w) '' { i | dist (T i v) y < ε / 5 ∧ ‖T i‖ ≤ M }, ?_, ?_⟩
    · exact Filter.image_mem_map (hS1.and hbound)
    · rintro z₁ ⟨i, ⟨hi1, hi2⟩, rfl⟩ z₂ ⟨j, ⟨hj1, hj2⟩, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm] at hvw
      rw [dist_eq_norm] at hi1 hj1 ⊢
      have hvw' : ‖w - v‖ < ε / (5 * (M + 1)) := by simpa [norm_sub_rev] using hvw
      have hMi : M * ‖w - v‖ < ε / 5 := by
        have h1 : M * ‖w - v‖ ≤ M * (ε / (5 * (M + 1))) :=
          mul_le_mul_of_nonneg_left hvw'.le hM
        have h2 : M * (ε / (5 * (M + 1))) < ε / 5 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact h1.trans_lt h2
      have h_split : T i w - T j w =
          (T i (w - v) + (T i v - y)) + ((y - T j v) + T j (v - w)) := by
        simp only [map_sub]
        abel
      calc ‖T i w - T j w‖
          = ‖(T i (w - v) + (T i v - y)) + ((y - T j v) + T j (v - w))‖ := by rw [h_split]
        _ ≤ ‖T i (w - v) + (T i v - y)‖ + ‖(y - T j v) + T j (v - w)‖ := norm_add_le _ _
        _ ≤ (‖T i (w - v)‖ + ‖T i v - y‖) + (‖y - T j v‖ + ‖T j (v - w)‖) :=
            add_le_add (norm_add_le _ _) (norm_add_le _ _)
        _ ≤ (M * ‖w - v‖ + ε / 5) + (ε / 5 + M * ‖w - v‖) := by
            have ha1 : ‖T i (w - v)‖ ≤ M * ‖w - v‖ :=
              ((T i).le_opNorm _).trans (mul_le_mul_of_nonneg_right hi2 (norm_nonneg _))
            have ha2 : ‖T i v - y‖ ≤ ε / 5 := hi1.le
            have ha3 : ‖y - T j v‖ ≤ ε / 5 := by rw [norm_sub_rev]; exact hj1.le
            have ha4 : ‖T j (v - w)‖ ≤ M * ‖w - v‖ := by
              rw [norm_sub_rev]
              exact ((T j).le_opNorm _).trans (mul_le_mul_of_nonneg_right hj2 (norm_nonneg _))
            exact add_le_add (add_le_add ha1 ha2) (add_le_add ha3 ha4)
        _ < (ε / 5 + ε / 5) + (ε / 5 + ε / 5) := by linarith
        _ < ε := by linarith
  let Lfun : H → H := fun w => (hall w).choose
  have hL_tend : ∀ w : H, Tendsto (fun i => T i w) F (𝓝 (Lfun w)) := fun w =>
    (hall w).choose_spec
  let Llin : H →ₗ[ℂ] H :=
    { toFun := Lfun
      map_add' := fun x y => by
        refine tendsto_nhds_unique (hL_tend (x + y)) ?_
        simpa [map_add] using (hL_tend x).add (hL_tend y)
      map_smul' := fun c x => by
        refine tendsto_nhds_unique (hL_tend (c • x)) ?_
        simpa [map_smul] using (hL_tend x).const_smul c }
  have hL_bound : ∀ w : H, ‖Llin w‖ ≤ M * ‖w‖ := fun w => by
    have ht : Tendsto (fun i => ‖T i w‖) F (𝓝 ‖Lfun w‖) := (hL_tend w).norm
    have hev : ∀ᶠ i in F, ‖T i w‖ ≤ M * ‖w‖ := by
      filter_upwards [hbound] with i hi
      exact ((T i).le_opNorm w).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg w))
    exact le_of_tendsto ht hev
  exact ⟨Llin.mkContinuous M hL_bound, Llin.mkContinuous_norm_le hM hL_bound, hL_tend⟩

private lemma max_sq_eq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    max (a ^ 2) (max (b ^ 2) (c ^ 2)) = (max a (max b c)) ^ 2 := by
  have h2 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → max (x ^ 2) (y ^ 2) = (max x y) ^ 2 := fun x y hx hy => by
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ hx h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hy h 2)]
  rw [h2 b c hb hc, h2 a (max b c) ha (le_max_of_le_left hb)]

private noncomputable def unitizationFstStarHom (E : Type*) [NonUnitalCStarAlgebra E] :
    Unitization ℂ E →⋆ₐ[ℂ] ℂ where
  toAlgHom := Unitization.fstHom ℂ E
  map_star' x := Unitization.fst_star x

private noncomputable def nonunitalV0 {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) : Submodule ℂ H₀ :=
  Submodule.span ℂ { w : H₀ | ∃ (x : A) (y : B) (v : H₀), w = π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v }

private noncomputable def nonunitalH1 {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) : Submodule ℂ H₀ :=
  (nonunitalV0 D π₀).topologicalClosure

private instance nonunitalH1_complete {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) :
    CompleteSpace ↥(nonunitalH1 D π₀) :=
  (nonunitalV0 D π₀).isClosed_topologicalClosure.completeSpace_coe

private lemma nonunitalH1_inv {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    (hπ₀_norm : ∀ e : TensorN D, ‖π₀ e‖ = ‖e‖) :
    ∀ e : TensorN D, ∀ w ∈ nonunitalH1 D π₀, π₀ e w ∈ nonunitalH1 D π₀ := by
  intro e w hw
  let V₀ := nonunitalV0 D π₀
  let H₁ := nonunitalH1 D π₀
  have htmul : ∀ a : A, ∀ b : B, ∀ w' ∈ H₁, π₀ (toTensorN D (a ⊗ₜ[ℂ] b)) w' ∈ H₁ :=
    fun a b w' hw' => by
      have hV : ∀ z ∈ V₀, π₀ (toTensorN D (a ⊗ₜ[ℂ] b)) z ∈ H₁ := fun z hz => by
        refine Submodule.span_induction (fun y hy => ?_) (by simp [H₁.zero_mem])
          (fun y₁ y₂ _ _ h₁ h₂ => by
            rw [map_add]; exact H₁.add_mem h₁ h₂)
          (fun c y _ hy => by
            rw [map_smul]; exact H₁.smul_mem c hy) hz
        obtain ⟨x, y₀, v, rfl⟩ := hy
        rw [← ContinuousLinearMap.mul_apply, ← map_mul, ← map_mul,
          Algebra.TensorProduct.tmul_mul_tmul]
        exact Submodule.le_topologicalClosure V₀
          (Submodule.subset_span ⟨a * x, b * y₀, v, rfl⟩)
      have hcl : IsClosed { z : H₀ | π₀ (toTensorN D (a ⊗ₜ[ℂ] b)) z ∈ H₁ } :=
        V₀.isClosed_topologicalClosure.preimage
          (π₀ (toTensorN D (a ⊗ₜ[ℂ] b))).continuous
      exact (hcl.closure_subset_iff.mpr hV) hw'
  have hu_inv : ∀ w' ∈ H₁, ∀ z : A ⊗[ℂ] B, π₀ (toTensorN D z) w' ∈ H₁ := fun w' hw' z => by
    induction z using TensorProduct.induction_on with
    | zero => simp [H₁.zero_mem]
    | tmul a b => exact htmul a b w' hw'
    | add z₁ z₂ h₁ h₂ => simp [map_add, H₁.add_mem h₁ h₂]
  have hcont_e : Continuous (fun e' : TensorN D => π₀ e' w) :=
    (ContinuousLinearMap.apply ℂ H₀ w).continuous.comp
      ((AddMonoidHomClass.continuous_of_bound π₀ 1 fun e' => by
        rw [one_mul]; exact (hπ₀_norm e').le))
  have hcl_e : IsClosed { e' : TensorN D | π₀ e' w ∈ H₁ } :=
    V₀.isClosed_topologicalClosure.preimage hcont_e
  have hdense_e : DenseRange (toTensorN D) := by
    have hpre : DenseRange (fun z : SeminormTensor D =>
        (SeparationQuotient.mk z : PreTensorN D)) :=
      SeparationQuotient.surjective_mk.denseRange
    exact (Completion.denseRange_coe (α := PreTensorN D)).comp hpre
      (Completion.continuous_coe _)
  exact hdense_e.induction_on e (p := fun e' => π₀ e' w ∈ H₁) hcl_e (hu_inv w hw)

private lemma nonunitalH1_orth {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    (hπ₀_norm : ∀ e : TensorN D, ‖π₀ e‖ = ‖e‖) :
    ∀ e : TensorN D, ∀ z ∈ (nonunitalH1 D π₀)ᗮ, π₀ e z = 0 := by
  intro e z hz
  let V₀ := nonunitalV0 D π₀
  let H₁ := nonunitalH1 D π₀
  have hu0 : ∀ u₀ : A ⊗[ℂ] B, π₀ (toTensorN D u₀) z = 0 := fun u₀ => by
    have hmem : π₀ (toTensorN D (star u₀ * u₀)) z ∈ H₁ := by
      have hsum : ∀ w₀ : A ⊗[ℂ] B, π₀ (toTensorN D w₀) z ∈ H₁ := fun w₀ => by
        induction w₀ using TensorProduct.induction_on with
        | zero => simp [H₁.zero_mem]
        | tmul x y =>
          exact Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x, y, z, rfl⟩)
        | add a b ha hb => simp [map_add, H₁.add_mem ha hb]
      exact hsum (star u₀ * u₀)
    have h0 : ⟪z, π₀ (toTensorN D (star u₀ * u₀)) z⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' H₁ z).1 hz _ hmem
    have hsq : (‖π₀ (toTensorN D u₀) z‖ ^ 2 : ℂ) = 0 := by
      have h1 : (‖π₀ (toTensorN D u₀) z‖ ^ 2 : ℂ) =
          ⟪π₀ (toTensorN D u₀) z, π₀ (toTensorN D u₀) z⟫_ℂ := by
        simpa using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (π₀ (toTensorN D u₀) z)).symm
      rw [h1, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← ContinuousLinearMap.mul_apply, ← map_star, ← map_mul, ← map_star, ← map_mul]
      exact h0
    have hsqR : ‖π₀ (toTensorN D u₀) z‖ ^ 2 = 0 := by exact_mod_cast hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsqR)
  have hcont_e : Continuous (fun e' : TensorN D => π₀ e' z) :=
    (ContinuousLinearMap.apply ℂ H₀ z).continuous.comp
      ((AddMonoidHomClass.continuous_of_bound π₀ 1 fun e' => by
        rw [one_mul]; exact (hπ₀_norm e').le))
  have hcl : IsClosed { e' : TensorN D | π₀ e' z = 0 } := isClosed_eq hcont_e continuous_const
  have hdense_e : DenseRange (toTensorN D) := by
    have hpre : DenseRange (fun z : SeminormTensor D =>
        (SeparationQuotient.mk z : PreTensorN D)) :=
      SeparationQuotient.surjective_mk.denseRange
    exact (Completion.denseRange_coe (α := PreTensorN D)).comp hpre
      (Completion.continuous_coe _)
  exact hdense_e.induction_on e (p := fun e' => π₀ e' z = 0) hcl hu0

private noncomputable def nonunitalPiH1 {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    (hπ₀_norm : ∀ e : TensorN D, ‖π₀ e‖ = ‖e‖) :
    TensorN D →⋆ₙₐ[ℂ] (↥(nonunitalH1 D π₀) →L[ℂ] ↥(nonunitalH1 D π₀)) where
  toFun e := ((π₀ e).comp (nonunitalH1 D π₀).subtypeL).codRestrict (nonunitalH1 D π₀)
    fun v => nonunitalH1_inv D π₀ hπ₀_norm e v.1 v.2
  map_zero' := by ext v; simp [map_zero]
  map_add' e₁ e₂ := by ext v; simp [map_add]; rfl
  map_smul' c e := by ext v; simp [map_smul]; rfl
  map_mul' e₁ e₂ := by ext v; simp [map_mul]; rfl
  map_star' e := by
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    change ⟪(w : H₀), π₀ (star e) (v : H₀)⟫_ℂ = ⟪π₀ e (w : H₀), (v : H₀)⟫_ℂ
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma nonunitalPiH1_norm {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    (hπ₀_norm : ∀ e : TensorN D, ‖π₀ e‖ = ‖e‖) (e : TensorN D) :
    ‖nonunitalPiH1 D π₀ hπ₀_norm e‖ = ‖e‖ := by
  let H₁ := nonunitalH1 D π₀
  letI := nonunitalH1_complete D π₀
  refine le_antisymm (NonUnitalStarAlgHom.norm_apply_le (nonunitalPiH1 D π₀ hπ₀_norm) e) ?_
  rw [← hπ₀_norm e]
  refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun w => ?_
  obtain ⟨y, hy, z, hz, hyz⟩ := H₁.exists_add_mem_mem_orthogonal w
  have hpow : π₀ e w = (nonunitalPiH1 D π₀ hπ₀_norm e ⟨y, hy⟩ : H₀) := by
    rw [hyz, map_add, nonunitalH1_orth D π₀ hπ₀_norm e z hz, add_zero]
    rfl
  have hy_le : ‖y‖ ≤ ‖w‖ := by
    have hsq : ‖w‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
      have h0 : ⟪y, z⟫_ℂ = 0 := by
        rw [inner_eq_zero_symm]
        exact (Submodule.mem_orthogonal' H₁ z).1 hz y hy
      have hc : (‖w‖ ^ 2 : ℂ) = ((‖y‖ ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : ∀ x : H₀, (‖x‖ ^ 2 : ℂ) = ⟪x, x⟫_ℂ := fun x => by
          simpa using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm
        rw [h1 w, hyz, inner_add_left, inner_add_right, inner_add_right, h0,
          inner_eq_zero_symm.mp h0]
        push_cast
        rw [h1 y, h1 z]
        ring
      exact_mod_cast hc
    have hysq : ‖y‖ ^ 2 ≤ ‖w‖ ^ 2 := by linarith [sq_nonneg ‖z‖]
    exact (abs_le_of_sq_le_sq' hysq (norm_nonneg w)).2
  calc ‖π₀ e w‖ = ‖nonunitalPiH1 D π₀ hπ₀_norm e ⟨y, hy⟩‖ := by rw [hpow]; rfl
    _ ≤ ‖nonunitalPiH1 D π₀ hπ₀_norm e‖ * ‖y‖ :=
        (nonunitalPiH1 D π₀ hπ₀_norm e).le_opNorm ⟨y, hy⟩
    _ ≤ ‖nonunitalPiH1 D π₀ hπ₀_norm e‖ * ‖w‖ :=
        mul_le_mul_of_nonneg_left hy_le (ContinuousLinearMap.opNorm_nonneg _)

private noncomputable def nonunitalV1 {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) :
    Submodule ℂ ↥(nonunitalH1 D π₀) :=
  (nonunitalV0 D π₀).comap (nonunitalH1 D π₀).subtype

private lemma nonunitalV1_dense {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) :
    Dense (nonunitalV1 D π₀ : Set ↥(nonunitalH1 D π₀)) := by
  rw [Metric.dense_iff]
  intro ⟨w, hw⟩ ε hε
  have hw_cl : w ∈ ((nonunitalV0 D π₀).topologicalClosure : Set H₀) := hw
  rw [Submodule.topologicalClosure_coe] at hw_cl
  obtain ⟨v, hvV₀, hvw⟩ := Metric.mem_closure_iff.mp hw_cl ε hε
  have hvH₁ : v ∈ nonunitalH1 D π₀ := Submodule.le_topologicalClosure (nonunitalV0 D π₀) hvV₀
  refine ⟨⟨v, hvH₁⟩, Metric.mem_ball.mpr ?_, hvV₀⟩
  change dist v w < ε
  simpa [dist_comm] using hvw

private lemma nonunital_hcl_eq {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    {L₁ L₂ : ↥(nonunitalH1 D π₀) →L[ℂ] ↥(nonunitalH1 D π₀)}
    (h : ∀ x y v, (L₁ ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v,
      Submodule.le_topologicalClosure (nonunitalV0 D π₀) (Submodule.subset_span ⟨x, y, v, rfl⟩)⟩ : H₀) =
      L₂ ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v,
        Submodule.le_topologicalClosure (nonunitalV0 D π₀) (Submodule.subset_span ⟨x, y, v, rfl⟩)⟩) :
    L₁ = L₂ := by
  let V₀ := nonunitalV0 D π₀
  let H₁ := nonunitalH1 D π₀
  let V₁ := nonunitalV1 D π₀
  refine ContinuousLinearMap.ext fun w => ?_
  have hV : ∀ z ∈ V₁, L₁ z = L₂ z := fun z hz => by
    change z.1 ∈ V₀ at hz
    have hz_eq : ∀ u₀ ∈ V₀, ∀ hu₀ : u₀ ∈ H₁, L₁ ⟨u₀, hu₀⟩ = L₂ ⟨u₀, hu₀⟩ := fun u₀ hu₀ => by
      refine Submodule.span_induction (fun y hy hu => ?_) (fun hu => ?_)
        (fun y₁ y₂ hy₁ hy₂ ih₁ ih₂ hu => ?_) (fun c y hy ih hu => ?_) hu₀
      · obtain ⟨x, y₀, v, rfl⟩ := hy
        exact Subtype.ext (h x y₀ v)
      · have h0 : (⟨0, hu⟩ : ↥H₁) = 0 := rfl
        rw [h0, map_zero, map_zero]
      · have h₁ := Submodule.le_topologicalClosure V₀ hy₁
        have h₂ := Submodule.le_topologicalClosure V₀ hy₂
        have ha : (⟨y₁ + y₂, hu⟩ : ↥H₁) = ⟨y₁, h₁⟩ + ⟨y₂, h₂⟩ := rfl
        rw [ha, map_add, map_add, ih₁ h₁, ih₂ h₂]
      · have h₁ := Submodule.le_topologicalClosure V₀ hy
        have hs : (⟨c • y, hu⟩ : ↥H₁) = c • ⟨y, h₁⟩ := rfl
        rw [hs, map_smul, map_smul, ih h₁]
    exact hz_eq z.1 hz z.2
  have hcl : IsClosed { z : ↥H₁ | L₁ z = L₂ z } := isClosed_eq L₁.continuous L₂.continuous
  exact (hcl.closure_subset_iff.mpr hV) (nonunitalV1_dense D π₀ w)
private lemma nonunital_left_op {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    (hπ₀_norm : ∀ e : TensorN D, ‖π₀ e‖ = ‖e‖) (a : A) :
    letI := CStarAlgebra.spectralOrder A
    letI := CStarAlgebra.spectralOrderedRing A
    letI := CStarAlgebra.spectralOrder B
    letI := CStarAlgebra.spectralOrderedRing B
    ∃ L : ↥(nonunitalH1 D π₀) →L[ℂ] ↥(nonunitalH1 D π₀), ‖L‖ ≤ ‖a‖ ∧
      ∀ w : ↥(nonunitalH1 D π₀),
        Tendsto (fun p : A × B =>
          nonunitalPiH1 D π₀ hπ₀_norm (toTensorN D ((a * p.1) ⊗ₜ[ℂ] p.2)) w)
          (CStarAlgebra.approximateUnit A ×ˢ CStarAlgebra.approximateUnit B) (𝓝 (L w)) := by
  let V₀ := nonunitalV0 D π₀
  let H₁ := nonunitalH1 D π₀
  let πH₁ := nonunitalPiH1 D π₀ hπ₀_norm
  have hπH₁_norm := nonunitalPiH1_norm D π₀ hπ₀_norm
  let V₁ := nonunitalV1 D π₀
  have hV₁_dense := nonunitalV1_dense D π₀
  letI := nonunitalH1_complete D π₀
  letI := CStarAlgebra.spectralOrder A
  haveI := CStarAlgebra.spectralOrderedRing A
  letI := CStarAlgebra.spectralOrder B
  haveI := CStarAlgebra.spectralOrderedRing B
  let F : Filter (A × B) := CStarAlgebra.approximateUnit A ×ˢ CStarAlgebra.approximateUnit B
  haveI : F.NeBot := Filter.prod_neBot.mpr ⟨inferInstance, inferInstance⟩
  have h_approxA := CStarAlgebra.increasingApproximateUnit (A := A)
  have h_approxB := CStarAlgebra.increasingApproximateUnit (A := B)
  refine exists_limit_op_of_dense F (fun p => πH₁ (toTensorN D ((a * p.1) ⊗ₜ[ℂ] p.2)))
    V₁ hV₁_dense ‖a‖ (norm_nonneg a) ?_ ?_
  · filter_upwards [tendsto_fst.eventually h_approxA.eventually_norm,
        tendsto_snd.eventually h_approxB.eventually_norm] with p hpA hpB
    rw [hπH₁_norm, norm_toTensorN]
    have h1 : ‖a * p.1‖ ≤ ‖a‖ :=
      (norm_mul_le a p.1).trans ((mul_le_mul_of_nonneg_left hpA (norm_nonneg a)).trans_eq (mul_one _))
    calc D.N ((a * p.1) ⊗ₜ[ℂ] p.2)
        ≤ ‖a * p.1‖ * ‖p.2‖ := cstarSeminorm_tmul_le D (a * p.1) p.2
      _ ≤ ‖a‖ * 1 := mul_le_mul h1 hpB (norm_nonneg _) (norm_nonneg _)
      _ = ‖a‖ := mul_one _
  · intro ⟨w, hwH₁⟩ hwV₁
    change w ∈ V₀ at hwV₁
    have hspan : ∀ w₀ ∈ V₀, ∀ hw₁ : w₀ ∈ H₁, ∃ y : ↥H₁,
        Tendsto (fun p : A × B => πH₁ (toTensorN D ((a * p.1) ⊗ₜ[ℂ] p.2)) ⟨w₀, hw₁⟩) F (𝓝 y) := by
      intro w₀ hw₀
      refine Submodule.span_induction
        (fun y hy hw₁ => ?_) (fun hw₁ => ?_)
        (fun y₁ y₂ hy₁ hy₂ ih₁ ih₂ hw₁ => ?_) (fun c y hy ih hw₁ => ?_) hw₀
      · obtain ⟨x, y₀, v, rfl⟩ := hy
        have hmem : π₀ (toTensorN D ((a * x) ⊗ₜ[ℂ] y₀)) v ∈ H₁ :=
          Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨a * x, y₀, v, rfl⟩)
        refine ⟨⟨π₀ (toTensorN D ((a * x) ⊗ₜ[ℂ] y₀)) v, hmem⟩, ?_⟩
        have htA : Tendsto (fun p : A × B => p.1 * x) F (𝓝 x) :=
          (h_approxA.tendsto_mul_right x).comp tendsto_fst
        have htB : Tendsto (fun p : A × B => p.2 * y₀) F (𝓝 y₀) :=
          (h_approxB.tendsto_mul_right y₀).comp tendsto_snd
        have hlim : Tendsto (fun p : A × B =>
            π₀ (toTensorN D ((a * (p.1 * x)) ⊗ₜ[ℂ] (p.2 * y₀))) v) F
            (𝓝 (π₀ (toTensorN D ((a * x) ⊗ₜ[ℂ] y₀)) v)) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          have hboundB : ∀ᶠ p : A × B in F, ‖p.2 * y₀‖ ≤ ‖y₀‖ := by
            filter_upwards [tendsto_snd.eventually h_approxB.eventually_norm] with p hpB
            calc ‖p.2 * y₀‖ ≤ ‖p.2‖ * ‖y₀‖ := norm_mul_le _ _
              _ ≤ 1 * ‖y₀‖ := mul_le_mul_of_nonneg_right hpB (norm_nonneg _)
              _ = ‖y₀‖ := one_mul _
          have htA' : ∀ᶠ p : A × B in F,
              ‖a‖ * ‖p.1 * x - x‖ * ‖y₀‖ * ‖v‖ < ε / 2 := by
            have hC : Tendsto (fun p : A × B => ‖a‖ * ‖p.1 * x - x‖ * ‖y₀‖ * ‖v‖) F (𝓝 0) := by
              have h0 : Tendsto (fun p : A × B => ‖p.1 * x - x‖) F (𝓝 0) :=
                tendsto_iff_norm_sub_tendsto_zero.mp htA
              simpa using ((tendsto_const_nhds.mul h0).mul tendsto_const_nhds).mul
                tendsto_const_nhds
            exact hC (Iio_mem_nhds (by positivity))
          have htB' : ∀ᶠ p : A × B in F,
              ‖a * x‖ * ‖p.2 * y₀ - y₀‖ * ‖v‖ < ε / 2 := by
            have hC : Tendsto (fun p : A × B => ‖a * x‖ * ‖p.2 * y₀ - y₀‖ * ‖v‖) F (𝓝 0) := by
              have h0 : Tendsto (fun p : A × B => ‖p.2 * y₀ - y₀‖) F (𝓝 0) :=
                tendsto_iff_norm_sub_tendsto_zero.mp htB
              simpa using (tendsto_const_nhds.mul h0).mul tendsto_const_nhds
            exact hC (Iio_mem_nhds (by positivity))
          filter_upwards [hboundB, htA', htB'] with p hpB h1 h2
          rw [dist_eq_norm]
          have hdiff : toTensorN D ((a * (p.1 * x)) ⊗ₜ[ℂ] (p.2 * y₀)) -
              toTensorN D ((a * x) ⊗ₜ[ℂ] y₀) =
              toTensorN D ((a * (p.1 * x - x)) ⊗ₜ[ℂ] (p.2 * y₀)) +
                toTensorN D ((a * x) ⊗ₜ[ℂ] (p.2 * y₀ - y₀)) := by
            rw [← map_sub, ← map_add]
            congr 1
            simp only [mul_sub, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
            abel
          calc ‖π₀ (toTensorN D ((a * (p.1 * x)) ⊗ₜ[ℂ] (p.2 * y₀))) v -
                  π₀ (toTensorN D ((a * x) ⊗ₜ[ℂ] y₀)) v‖
              = ‖(π₀ (toTensorN D ((a * (p.1 * x - x)) ⊗ₜ[ℂ] (p.2 * y₀))) +
                    π₀ (toTensorN D ((a * x) ⊗ₜ[ℂ] (p.2 * y₀ - y₀)))) v‖ := by
                  rw [← ContinuousLinearMap.sub_apply, ← map_sub, hdiff, map_add]
            _ ≤ ‖π₀ (toTensorN D ((a * (p.1 * x - x)) ⊗ₜ[ℂ] (p.2 * y₀))) v‖ +
                  ‖π₀ (toTensorN D ((a * x) ⊗ₜ[ℂ] (p.2 * y₀ - y₀))) v‖ :=
                norm_add_le _ _
            _ ≤ ‖a‖ * ‖p.1 * x - x‖ * ‖y₀‖ * ‖v‖ + ‖a * x‖ * ‖p.2 * y₀ - y₀‖ * ‖v‖ := by
                refine add_le_add ?_ ?_
                · have hn := (π₀ (toTensorN D ((a * (p.1 * x - x)) ⊗ₜ[ℂ] (p.2 * y₀)))).le_opNorm v
                  rw [hπ₀_norm, norm_toTensorN] at hn
                  have hc := cstarSeminorm_tmul_le D (a * (p.1 * x - x)) (p.2 * y₀)
                  calc _ ≤ D.N ((a * (p.1 * x - x)) ⊗ₜ[ℂ] (p.2 * y₀)) * ‖v‖ := hn
                    _ ≤ (‖a * (p.1 * x - x)‖ * ‖p.2 * y₀‖) * ‖v‖ :=
                        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
                    _ ≤ ((‖a‖ * ‖p.1 * x - x‖) * ‖y₀‖) * ‖v‖ := by
                        gcongr
                        exact norm_mul_le _ _
                    _ = _ := by ring
                · have hn := (π₀ (toTensorN D ((a * x) ⊗ₜ[ℂ] (p.2 * y₀ - y₀)))).le_opNorm v
                  rw [hπ₀_norm, norm_toTensorN] at hn
                  have hc := cstarSeminorm_tmul_le D (a * x) (p.2 * y₀ - y₀)
                  calc _ ≤ D.N ((a * x) ⊗ₜ[ℂ] (p.2 * y₀ - y₀)) * ‖v‖ := hn
                    _ ≤ (‖a * x‖ * ‖p.2 * y₀ - y₀‖) * ‖v‖ :=
                        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
            _ < ε / 2 + ε / 2 := add_lt_add h1 h2
            _ = ε := add_halves ε
        have hsub_tend : Tendsto (fun p : A × B =>
            πH₁ (toTensorN D ((a * p.1) ⊗ₜ[ℂ] p.2))
              ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y₀)) v, Submodule.le_topologicalClosure V₀
                (Submodule.subset_span ⟨x, y₀, v, rfl⟩)⟩) F
            (𝓝 ⟨π₀ (toTensorN D ((a * x) ⊗ₜ[ℂ] y₀)) v, hmem⟩) := by
          rw [tendsto_subtype_rng]
          refine hlim.congr fun p => ?_
          change π₀ (toTensorN D ((a * (p.1 * x)) ⊗ₜ[ℂ] (p.2 * y₀))) v =
            π₀ (toTensorN D ((a * p.1) ⊗ₜ[ℂ] p.2)) (π₀ (toTensorN D (x ⊗ₜ[ℂ] y₀)) v)
          rw [← ContinuousLinearMap.mul_apply, ← map_mul, ← map_mul,
            Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
        exact hsub_tend
      · refine ⟨0, ?_⟩
        have h0 : (⟨0, hw₁⟩ : ↥H₁) = 0 := rfl
        rw [h0]
        simpa [map_zero] using tendsto_const_nhds
      · obtain ⟨z₁, hz₁⟩ := ih₁ (Submodule.le_topologicalClosure V₀ hy₁)
        obtain ⟨z₂, hz₂⟩ := ih₂ (Submodule.le_topologicalClosure V₀ hy₂)
        refine ⟨z₁ + z₂, ?_⟩
        have hadd : (⟨y₁ + y₂, hw₁⟩ : ↥H₁) =
            ⟨y₁, Submodule.le_topologicalClosure V₀ hy₁⟩ +
              ⟨y₂, Submodule.le_topologicalClosure V₀ hy₂⟩ := rfl
        simpa only [hadd, map_add] using hz₁.add hz₂
      · obtain ⟨z, hz⟩ := ih (Submodule.le_topologicalClosure V₀ hy)
        refine ⟨c • z, ?_⟩
        have hsm : (⟨c • y, hw₁⟩ : ↥H₁) =
            c • ⟨y, Submodule.le_topologicalClosure V₀ hy⟩ := rfl
        simpa only [hsm, map_smul] using hz.const_smul c
    exact hspan w hwV₁ hwH₁
private lemma nonunital_right_op {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    (hπ₀_norm : ∀ e : TensorN D, ‖π₀ e‖ = ‖e‖) (b : B) :
    letI := CStarAlgebra.spectralOrder A
    letI := CStarAlgebra.spectralOrderedRing A
    letI := CStarAlgebra.spectralOrder B
    letI := CStarAlgebra.spectralOrderedRing B
    ∃ L : ↥(nonunitalH1 D π₀) →L[ℂ] ↥(nonunitalH1 D π₀), ‖L‖ ≤ ‖b‖ ∧
      ∀ w : ↥(nonunitalH1 D π₀),
        Tendsto (fun p : A × B =>
          nonunitalPiH1 D π₀ hπ₀_norm (toTensorN D (p.1 ⊗ₜ[ℂ] (b * p.2))) w)
          (CStarAlgebra.approximateUnit A ×ˢ CStarAlgebra.approximateUnit B) (𝓝 (L w)) := by
  let V₀ := nonunitalV0 D π₀
  let H₁ := nonunitalH1 D π₀
  let πH₁ := nonunitalPiH1 D π₀ hπ₀_norm
  have hπH₁_norm := nonunitalPiH1_norm D π₀ hπ₀_norm
  let V₁ := nonunitalV1 D π₀
  have hV₁_dense := nonunitalV1_dense D π₀
  letI := nonunitalH1_complete D π₀
  letI := CStarAlgebra.spectralOrder A
  haveI := CStarAlgebra.spectralOrderedRing A
  letI := CStarAlgebra.spectralOrder B
  haveI := CStarAlgebra.spectralOrderedRing B
  let F : Filter (A × B) := CStarAlgebra.approximateUnit A ×ˢ CStarAlgebra.approximateUnit B
  haveI : F.NeBot := Filter.prod_neBot.mpr ⟨inferInstance, inferInstance⟩
  have h_approxA := CStarAlgebra.increasingApproximateUnit (A := A)
  have h_approxB := CStarAlgebra.increasingApproximateUnit (A := B)
  refine exists_limit_op_of_dense F (fun p => πH₁ (toTensorN D (p.1 ⊗ₜ[ℂ] (b * p.2))))
    V₁ hV₁_dense ‖b‖ (norm_nonneg b) ?_ ?_
  · filter_upwards [tendsto_fst.eventually h_approxA.eventually_norm,
        tendsto_snd.eventually h_approxB.eventually_norm] with p hpA hpB
    rw [hπH₁_norm, norm_toTensorN]
    have h1 : ‖b * p.2‖ ≤ ‖b‖ :=
      (norm_mul_le b p.2).trans ((mul_le_mul_of_nonneg_left hpB (norm_nonneg b)).trans_eq (mul_one _))
    calc D.N (p.1 ⊗ₜ[ℂ] (b * p.2))
        ≤ ‖p.1‖ * ‖b * p.2‖ := cstarSeminorm_tmul_le D p.1 (b * p.2)
      _ ≤ 1 * ‖b‖ := mul_le_mul hpA h1 (norm_nonneg _) zero_le_one
      _ = ‖b‖ := one_mul _
  · intro ⟨w, hwH₁⟩ hwV₁
    change w ∈ V₀ at hwV₁
    have hspan : ∀ w₀ ∈ V₀, ∀ hw₁ : w₀ ∈ H₁, ∃ y : ↥H₁,
        Tendsto (fun p : A × B => πH₁ (toTensorN D (p.1 ⊗ₜ[ℂ] (b * p.2))) ⟨w₀, hw₁⟩) F (𝓝 y) := by
      intro w₀ hw₀
      refine Submodule.span_induction
        (fun y hy hw₁ => ?_) (fun hw₁ => ?_)
        (fun y₁ y₂ hy₁ hy₂ ih₁ ih₂ hw₁ => ?_) (fun c y hy ih hw₁ => ?_) hw₀
      · obtain ⟨x, y₀, v, rfl⟩ := hy
        have hmem : π₀ (toTensorN D (x ⊗ₜ[ℂ] (b * y₀))) v ∈ H₁ :=
          Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x, b * y₀, v, rfl⟩)
        refine ⟨⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] (b * y₀))) v, hmem⟩, ?_⟩
        have htA : Tendsto (fun p : A × B => p.1 * x) F (𝓝 x) :=
          (h_approxA.tendsto_mul_right x).comp tendsto_fst
        have htB : Tendsto (fun p : A × B => p.2 * y₀) F (𝓝 y₀) :=
          (h_approxB.tendsto_mul_right y₀).comp tendsto_snd
        have hlim : Tendsto (fun p : A × B =>
            π₀ (toTensorN D ((p.1 * x) ⊗ₜ[ℂ] (b * (p.2 * y₀)))) v) F
            (𝓝 (π₀ (toTensorN D (x ⊗ₜ[ℂ] (b * y₀))) v)) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          have hboundA : ∀ᶠ p : A × B in F, ‖p.1 * x‖ ≤ ‖x‖ := by
            filter_upwards [tendsto_fst.eventually h_approxA.eventually_norm] with p hpA
            calc ‖p.1 * x‖ ≤ ‖p.1‖ * ‖x‖ := norm_mul_le _ _
              _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hpA (norm_nonneg _)
              _ = ‖x‖ := one_mul _
          have htA' : ∀ᶠ p : A × B in F,
              ‖p.1 * x - x‖ * ‖b * y₀‖ * ‖v‖ < ε / 2 := by
            have hC : Tendsto (fun p : A × B => ‖p.1 * x - x‖ * ‖b * y₀‖ * ‖v‖) F (𝓝 0) := by
              have h0 : Tendsto (fun p : A × B => ‖p.1 * x - x‖) F (𝓝 0) :=
                tendsto_iff_norm_sub_tendsto_zero.mp htA
              simpa using (h0.mul tendsto_const_nhds).mul tendsto_const_nhds
            exact hC (Iio_mem_nhds (by positivity))
          have htB' : ∀ᶠ p : A × B in F,
              ‖x‖ * ‖b‖ * ‖p.2 * y₀ - y₀‖ * ‖v‖ < ε / 2 := by
            have hC : Tendsto (fun p : A × B => ‖x‖ * ‖b‖ * ‖p.2 * y₀ - y₀‖ * ‖v‖) F (𝓝 0) := by
              have h0 : Tendsto (fun p : A × B => ‖p.2 * y₀ - y₀‖) F (𝓝 0) :=
                tendsto_iff_norm_sub_tendsto_zero.mp htB
              simpa using (tendsto_const_nhds.mul h0).mul tendsto_const_nhds
            exact hC (Iio_mem_nhds (by positivity))
          filter_upwards [hboundA, htA', htB'] with p hpA h1 h2
          rw [dist_eq_norm]
          have hdiff : toTensorN D ((p.1 * x) ⊗ₜ[ℂ] (b * (p.2 * y₀))) -
              toTensorN D (x ⊗ₜ[ℂ] (b * y₀)) =
              toTensorN D ((p.1 * x - x) ⊗ₜ[ℂ] (b * y₀)) +
                toTensorN D ((p.1 * x) ⊗ₜ[ℂ] (b * (p.2 * y₀ - y₀))) := by
            rw [← map_sub, ← map_add]
            congr 1
            simp only [mul_sub, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
            abel
          calc ‖π₀ (toTensorN D ((p.1 * x) ⊗ₜ[ℂ] (b * (p.2 * y₀)))) v -
                  π₀ (toTensorN D (x ⊗ₜ[ℂ] (b * y₀))) v‖
              = ‖(π₀ (toTensorN D ((p.1 * x - x) ⊗ₜ[ℂ] (b * y₀))) +
                    π₀ (toTensorN D ((p.1 * x) ⊗ₜ[ℂ] (b * (p.2 * y₀ - y₀))))) v‖ := by
                  rw [← ContinuousLinearMap.sub_apply, ← map_sub, hdiff, map_add]
            _ ≤ ‖π₀ (toTensorN D ((p.1 * x - x) ⊗ₜ[ℂ] (b * y₀))) v‖ +
                  ‖π₀ (toTensorN D ((p.1 * x) ⊗ₜ[ℂ] (b * (p.2 * y₀ - y₀)))) v‖ :=
                norm_add_le _ _
            _ ≤ ‖p.1 * x - x‖ * ‖b * y₀‖ * ‖v‖ + ‖x‖ * ‖b‖ * ‖p.2 * y₀ - y₀‖ * ‖v‖ := by
                refine add_le_add ?_ ?_
                · have hn := (π₀ (toTensorN D ((p.1 * x - x) ⊗ₜ[ℂ] (b * y₀)))).le_opNorm v
                  rw [hπ₀_norm, norm_toTensorN] at hn
                  have hc := cstarSeminorm_tmul_le D (p.1 * x - x) (b * y₀)
                  calc _ ≤ D.N ((p.1 * x - x) ⊗ₜ[ℂ] (b * y₀)) * ‖v‖ := hn
                    _ ≤ (‖p.1 * x - x‖ * ‖b * y₀‖) * ‖v‖ :=
                        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
                · have hn := (π₀ (toTensorN D ((p.1 * x) ⊗ₜ[ℂ] (b * (p.2 * y₀ - y₀))))).le_opNorm v
                  rw [hπ₀_norm, norm_toTensorN] at hn
                  have hc := cstarSeminorm_tmul_le D (p.1 * x) (b * (p.2 * y₀ - y₀))
                  calc _ ≤ D.N ((p.1 * x) ⊗ₜ[ℂ] (b * (p.2 * y₀ - y₀))) * ‖v‖ := hn
                    _ ≤ (‖p.1 * x‖ * ‖b * (p.2 * y₀ - y₀)‖) * ‖v‖ :=
                        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
                    _ ≤ (‖x‖ * (‖b‖ * ‖p.2 * y₀ - y₀‖)) * ‖v‖ := by
                        gcongr
                        exact norm_mul_le _ _
                    _ = _ := by ring
            _ < ε / 2 + ε / 2 := add_lt_add h1 h2
            _ = ε := add_halves ε
        have hsub_tend : Tendsto (fun p : A × B =>
            πH₁ (toTensorN D (p.1 ⊗ₜ[ℂ] (b * p.2)))
              ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y₀)) v, Submodule.le_topologicalClosure V₀
                (Submodule.subset_span ⟨x, y₀, v, rfl⟩)⟩) F
            (𝓝 ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] (b * y₀))) v, hmem⟩) := by
          rw [tendsto_subtype_rng]
          refine hlim.congr fun p => ?_
          change π₀ (toTensorN D ((p.1 * x) ⊗ₜ[ℂ] (b * (p.2 * y₀)))) v =
            π₀ (toTensorN D (p.1 ⊗ₜ[ℂ] (b * p.2))) (π₀ (toTensorN D (x ⊗ₜ[ℂ] y₀)) v)
          rw [← ContinuousLinearMap.mul_apply, ← map_mul, ← map_mul,
            Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
        exact hsub_tend
      · refine ⟨0, ?_⟩
        have h0 : (⟨0, hw₁⟩ : ↥H₁) = 0 := rfl
        rw [h0]
        simpa [map_zero] using tendsto_const_nhds
      · obtain ⟨z₁, hz₁⟩ := ih₁ (Submodule.le_topologicalClosure V₀ hy₁)
        obtain ⟨z₂, hz₂⟩ := ih₂ (Submodule.le_topologicalClosure V₀ hy₂)
        refine ⟨z₁ + z₂, ?_⟩
        have hadd : (⟨y₁ + y₂, hw₁⟩ : ↥H₁) =
            ⟨y₁, Submodule.le_topologicalClosure V₀ hy₁⟩ +
              ⟨y₂, Submodule.le_topologicalClosure V₀ hy₂⟩ := rfl
        simpa only [hadd, map_add] using hz₁.add hz₂
      · obtain ⟨z, hz⟩ := ih (Submodule.le_topologicalClosure V₀ hy)
        refine ⟨c • z, ?_⟩
        have hsm : (⟨c • y, hw₁⟩ : ↥H₁) =
            c • ⟨y, Submodule.le_topologicalClosure V₀ hy⟩ := rfl
        simpa only [hsm, map_smul] using hz.const_smul c
    exact hspan w hwV₁ hwH₁
private noncomputable def nonunitalLeftFun {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    (hπ₀_norm : ∀ e : TensorN D, ‖π₀ e‖ = ‖e‖) (a : A) :
    ↥(nonunitalH1 D π₀) →L[ℂ] ↥(nonunitalH1 D π₀) :=
  (nonunital_left_op D π₀ hπ₀_norm a).choose

private lemma nonunitalLeft_tend {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    (hπ₀_norm : ∀ e : TensorN D, ‖π₀ e‖ = ‖e‖) (a : A) (w : ↥(nonunitalH1 D π₀)) :
    letI := CStarAlgebra.spectralOrder A
    letI := CStarAlgebra.spectralOrderedRing A
    letI := CStarAlgebra.spectralOrder B
    letI := CStarAlgebra.spectralOrderedRing B
    Tendsto (fun p : A × B =>
      nonunitalPiH1 D π₀ hπ₀_norm (toTensorN D ((a * p.1) ⊗ₜ[ℂ] p.2)) w)
      (CStarAlgebra.approximateUnit A ×ˢ CStarAlgebra.approximateUnit B)
      (𝓝 (nonunitalLeftFun D π₀ hπ₀_norm a w)) :=
  (nonunital_left_op D π₀ hπ₀_norm a).choose_spec.2 w

private lemma nonunitalLeft_gen {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    (hπ₀_norm : ∀ e : TensorN D, ‖π₀ e‖ = ‖e‖) (a x : A) (y : B) (v : H₀) :
    (nonunitalLeftFun D π₀ hπ₀_norm a ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v,
      Submodule.le_topologicalClosure (nonunitalV0 D π₀)
        (Submodule.subset_span ⟨x, y, v, rfl⟩)⟩ : H₀) =
      π₀ (toTensorN D ((a * x) ⊗ₜ[ℂ] y)) v := by
  let V₀ := nonunitalV0 D π₀
  let H₁ := nonunitalH1 D π₀
  let πH₁ := nonunitalPiH1 D π₀ hπ₀_norm
  letI := nonunitalH1_complete D π₀
  letI := CStarAlgebra.spectralOrder A
  haveI := CStarAlgebra.spectralOrderedRing A
  letI := CStarAlgebra.spectralOrder B
  haveI := CStarAlgebra.spectralOrderedRing B
  let F : Filter (A × B) := CStarAlgebra.approximateUnit A ×ˢ CStarAlgebra.approximateUnit B
  haveI : F.NeBot := Filter.prod_neBot.mpr ⟨inferInstance, inferInstance⟩
  have h_approxA := CStarAlgebra.increasingApproximateUnit (A := A)
  have h_approxB := CStarAlgebra.increasingApproximateUnit (A := B)
  have hmem : π₀ (toTensorN D ((a * x) ⊗ₜ[ℂ] y)) v ∈ H₁ :=
    Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨a * x, y, v, rfl⟩)
  have ht1 : Tendsto (fun p : A × B => πH₁ (toTensorN D ((a * p.1) ⊗ₜ[ℂ] p.2))
      ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v,
        Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x, y, v, rfl⟩)⟩) F
      (𝓝 (nonunitalLeftFun D π₀ hπ₀_norm a ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v,
        Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x, y, v, rfl⟩)⟩)) :=
    nonunitalLeft_tend D π₀ hπ₀_norm a _
  have ht2 : Tendsto (fun p : A × B => πH₁ (toTensorN D ((a * p.1) ⊗ₜ[ℂ] p.2))
      ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v,
        Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x, y, v, rfl⟩)⟩) F
      (𝓝 ⟨π₀ (toTensorN D ((a * x) ⊗ₜ[ℂ] y)) v, hmem⟩) := by
    rw [tendsto_subtype_rng]
    have htA : Tendsto (fun p : A × B => p.1 * x) F (𝓝 x) :=
      (h_approxA.tendsto_mul_right x).comp tendsto_fst
    have htB : Tendsto (fun p : A × B => p.2 * y) F (𝓝 y) :=
      (h_approxB.tendsto_mul_right y).comp tendsto_snd
    have hboundB : ∀ᶠ p : A × B in F, ‖p.2 * y‖ ≤ ‖y‖ := by
      filter_upwards [tendsto_snd.eventually h_approxB.eventually_norm] with p hpB
      calc ‖p.2 * y‖ ≤ ‖p.2‖ * ‖y‖ := norm_mul_le _ _
        _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hpB (norm_nonneg _)
        _ = ‖y‖ := one_mul _
    rw [Metric.tendsto_nhds]
    intro ε hε
    have htA' : ∀ᶠ p : A × B in F, ‖a‖ * ‖p.1 * x - x‖ * ‖y‖ * ‖v‖ < ε / 2 := by
      have hC : Tendsto (fun p : A × B => ‖a‖ * ‖p.1 * x - x‖ * ‖y‖ * ‖v‖) F (𝓝 0) := by
        have h0 : Tendsto (fun p : A × B => ‖p.1 * x - x‖) F (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp htA
        simpa using ((tendsto_const_nhds.mul h0).mul tendsto_const_nhds).mul tendsto_const_nhds
      exact hC (Iio_mem_nhds (by positivity))
    have htB' : ∀ᶠ p : A × B in F, ‖a * x‖ * ‖p.2 * y - y‖ * ‖v‖ < ε / 2 := by
      have hC : Tendsto (fun p : A × B => ‖a * x‖ * ‖p.2 * y - y‖ * ‖v‖) F (𝓝 0) := by
        have h0 : Tendsto (fun p : A × B => ‖p.2 * y - y‖) F (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp htB
        simpa using (tendsto_const_nhds.mul h0).mul tendsto_const_nhds
      exact hC (Iio_mem_nhds (by positivity))
    filter_upwards [hboundB, htA', htB'] with p hpB h1 h2
    rw [dist_eq_norm]
    have heq : (πH₁ (toTensorN D ((a * p.1) ⊗ₜ[ℂ] p.2))
        ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v,
          Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x, y, v, rfl⟩)⟩ : H₀) =
        π₀ (toTensorN D ((a * (p.1 * x)) ⊗ₜ[ℂ] (p.2 * y))) v := by
      change π₀ (toTensorN D ((a * p.1) ⊗ₜ[ℂ] p.2)) (π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v) = _
      rw [← ContinuousLinearMap.mul_apply, ← map_mul, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
    rw [heq]
    have hdiff : toTensorN D ((a * (p.1 * x)) ⊗ₜ[ℂ] (p.2 * y)) -
        toTensorN D ((a * x) ⊗ₜ[ℂ] y) =
        toTensorN D ((a * (p.1 * x - x)) ⊗ₜ[ℂ] (p.2 * y)) +
          toTensorN D ((a * x) ⊗ₜ[ℂ] (p.2 * y - y)) := by
      rw [← map_sub, ← map_add]
      congr 1
      simp only [mul_sub, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    calc ‖π₀ (toTensorN D ((a * (p.1 * x)) ⊗ₜ[ℂ] (p.2 * y))) v -
            π₀ (toTensorN D ((a * x) ⊗ₜ[ℂ] y)) v‖
        = ‖(π₀ (toTensorN D ((a * (p.1 * x - x)) ⊗ₜ[ℂ] (p.2 * y))) +
              π₀ (toTensorN D ((a * x) ⊗ₜ[ℂ] (p.2 * y - y)))) v‖ := by
            rw [← ContinuousLinearMap.sub_apply, ← map_sub, hdiff, map_add]
      _ ≤ ‖π₀ (toTensorN D ((a * (p.1 * x - x)) ⊗ₜ[ℂ] (p.2 * y))) v‖ +
            ‖π₀ (toTensorN D ((a * x) ⊗ₜ[ℂ] (p.2 * y - y))) v‖ := norm_add_le _ _
      _ ≤ ‖a‖ * ‖p.1 * x - x‖ * ‖y‖ * ‖v‖ + ‖a * x‖ * ‖p.2 * y - y‖ * ‖v‖ := by
          refine add_le_add ?_ ?_
          · have hn := (π₀ (toTensorN D ((a * (p.1 * x - x)) ⊗ₜ[ℂ] (p.2 * y)))).le_opNorm v
            rw [hπ₀_norm, norm_toTensorN] at hn
            have hc := cstarSeminorm_tmul_le D (a * (p.1 * x - x)) (p.2 * y)
            calc _ ≤ D.N ((a * (p.1 * x - x)) ⊗ₜ[ℂ] (p.2 * y)) * ‖v‖ := hn
              _ ≤ (‖a * (p.1 * x - x)‖ * ‖p.2 * y‖) * ‖v‖ :=
                  mul_le_mul_of_nonneg_right hc (norm_nonneg _)
              _ ≤ ((‖a‖ * ‖p.1 * x - x‖) * ‖y‖) * ‖v‖ := by gcongr; exact norm_mul_le _ _
              _ = _ := by ring
          · have hn := (π₀ (toTensorN D ((a * x) ⊗ₜ[ℂ] (p.2 * y - y)))).le_opNorm v
            rw [hπ₀_norm, norm_toTensorN] at hn
            have hc := cstarSeminorm_tmul_le D (a * x) (p.2 * y - y)
            calc _ ≤ D.N ((a * x) ⊗ₜ[ℂ] (p.2 * y - y)) * ‖v‖ := hn
              _ ≤ (‖a * x‖ * ‖p.2 * y - y‖) * ‖v‖ :=
                  mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  exact congrArg Subtype.val (tendsto_nhds_unique ht1 ht2)

private noncomputable def nonunitalRightFun {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    (hπ₀_norm : ∀ e : TensorN D, ‖π₀ e‖ = ‖e‖) (b : B) :
    ↥(nonunitalH1 D π₀) →L[ℂ] ↥(nonunitalH1 D π₀) :=
  (nonunital_right_op D π₀ hπ₀_norm b).choose

private lemma nonunitalRight_tend {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    (hπ₀_norm : ∀ e : TensorN D, ‖π₀ e‖ = ‖e‖) (b : B) (w : ↥(nonunitalH1 D π₀)) :
    letI := CStarAlgebra.spectralOrder A
    letI := CStarAlgebra.spectralOrderedRing A
    letI := CStarAlgebra.spectralOrder B
    letI := CStarAlgebra.spectralOrderedRing B
    Tendsto (fun p : A × B =>
      nonunitalPiH1 D π₀ hπ₀_norm (toTensorN D (p.1 ⊗ₜ[ℂ] (b * p.2))) w)
      (CStarAlgebra.approximateUnit A ×ˢ CStarAlgebra.approximateUnit B)
      (𝓝 (nonunitalRightFun D π₀ hπ₀_norm b w)) :=
  (nonunital_right_op D π₀ hπ₀_norm b).choose_spec.2 w

private lemma nonunitalRight_gen {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    (hπ₀_norm : ∀ e : TensorN D, ‖π₀ e‖ = ‖e‖) (b : B) (x : A) (y : B) (v : H₀) :
    (nonunitalRightFun D π₀ hπ₀_norm b ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v,
      Submodule.le_topologicalClosure (nonunitalV0 D π₀)
        (Submodule.subset_span ⟨x, y, v, rfl⟩)⟩ : H₀) =
      π₀ (toTensorN D (x ⊗ₜ[ℂ] (b * y))) v := by
  let V₀ := nonunitalV0 D π₀
  let H₁ := nonunitalH1 D π₀
  let πH₁ := nonunitalPiH1 D π₀ hπ₀_norm
  letI := nonunitalH1_complete D π₀
  letI := CStarAlgebra.spectralOrder A
  haveI := CStarAlgebra.spectralOrderedRing A
  letI := CStarAlgebra.spectralOrder B
  haveI := CStarAlgebra.spectralOrderedRing B
  let F : Filter (A × B) := CStarAlgebra.approximateUnit A ×ˢ CStarAlgebra.approximateUnit B
  haveI : F.NeBot := Filter.prod_neBot.mpr ⟨inferInstance, inferInstance⟩
  have h_approxA := CStarAlgebra.increasingApproximateUnit (A := A)
  have h_approxB := CStarAlgebra.increasingApproximateUnit (A := B)
  have hmem : π₀ (toTensorN D (x ⊗ₜ[ℂ] (b * y))) v ∈ H₁ :=
    Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x, b * y, v, rfl⟩)
  have ht1 : Tendsto (fun p : A × B => πH₁ (toTensorN D (p.1 ⊗ₜ[ℂ] (b * p.2)))
      ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v,
        Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x, y, v, rfl⟩)⟩) F
      (𝓝 (nonunitalRightFun D π₀ hπ₀_norm b ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v,
        Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x, y, v, rfl⟩)⟩)) :=
    nonunitalRight_tend D π₀ hπ₀_norm b _
  have ht2 : Tendsto (fun p : A × B => πH₁ (toTensorN D (p.1 ⊗ₜ[ℂ] (b * p.2)))
      ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v,
        Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x, y, v, rfl⟩)⟩) F
      (𝓝 ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] (b * y))) v, hmem⟩) := by
    rw [tendsto_subtype_rng]
    have htA : Tendsto (fun p : A × B => p.1 * x) F (𝓝 x) :=
      (h_approxA.tendsto_mul_right x).comp tendsto_fst
    have htB : Tendsto (fun p : A × B => p.2 * y) F (𝓝 y) :=
      (h_approxB.tendsto_mul_right y).comp tendsto_snd
    have hboundA : ∀ᶠ p : A × B in F, ‖p.1 * x‖ ≤ ‖x‖ := by
      filter_upwards [tendsto_fst.eventually h_approxA.eventually_norm] with p hpA
      calc ‖p.1 * x‖ ≤ ‖p.1‖ * ‖x‖ := norm_mul_le _ _
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hpA (norm_nonneg _)
        _ = ‖x‖ := one_mul _
    rw [Metric.tendsto_nhds]
    intro ε hε
    have htA' : ∀ᶠ p : A × B in F, ‖p.1 * x - x‖ * ‖b * y‖ * ‖v‖ < ε / 2 := by
      have hC : Tendsto (fun p : A × B => ‖p.1 * x - x‖ * ‖b * y‖ * ‖v‖) F (𝓝 0) := by
        have h0 : Tendsto (fun p : A × B => ‖p.1 * x - x‖) F (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp htA
        simpa using (h0.mul tendsto_const_nhds).mul tendsto_const_nhds
      exact hC (Iio_mem_nhds (by positivity))
    have htB' : ∀ᶠ p : A × B in F, ‖x‖ * ‖b‖ * ‖p.2 * y - y‖ * ‖v‖ < ε / 2 := by
      have hC : Tendsto (fun p : A × B => ‖x‖ * ‖b‖ * ‖p.2 * y - y‖ * ‖v‖) F (𝓝 0) := by
        have h0 : Tendsto (fun p : A × B => ‖p.2 * y - y‖) F (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp htB
        simpa using (tendsto_const_nhds.mul h0).mul tendsto_const_nhds
      exact hC (Iio_mem_nhds (by positivity))
    filter_upwards [hboundA, htA', htB'] with p hpA h1 h2
    rw [dist_eq_norm]
    have heq : (πH₁ (toTensorN D (p.1 ⊗ₜ[ℂ] (b * p.2)))
        ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v,
          Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x, y, v, rfl⟩)⟩ : H₀) =
        π₀ (toTensorN D ((p.1 * x) ⊗ₜ[ℂ] (b * (p.2 * y)))) v := by
      change π₀ (toTensorN D (p.1 ⊗ₜ[ℂ] (b * p.2))) (π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v) = _
      rw [← ContinuousLinearMap.mul_apply, ← map_mul, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
    rw [heq]
    have hdiff : toTensorN D ((p.1 * x) ⊗ₜ[ℂ] (b * (p.2 * y))) -
        toTensorN D (x ⊗ₜ[ℂ] (b * y)) =
        toTensorN D ((p.1 * x - x) ⊗ₜ[ℂ] (b * y)) +
          toTensorN D ((p.1 * x) ⊗ₜ[ℂ] (b * (p.2 * y - y))) := by
      rw [← map_sub, ← map_add]
      congr 1
      simp only [mul_sub, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    calc ‖π₀ (toTensorN D ((p.1 * x) ⊗ₜ[ℂ] (b * (p.2 * y)))) v -
            π₀ (toTensorN D (x ⊗ₜ[ℂ] (b * y))) v‖
        = ‖(π₀ (toTensorN D ((p.1 * x - x) ⊗ₜ[ℂ] (b * y))) +
              π₀ (toTensorN D ((p.1 * x) ⊗ₜ[ℂ] (b * (p.2 * y - y))))) v‖ := by
            rw [← ContinuousLinearMap.sub_apply, ← map_sub, hdiff, map_add]
      _ ≤ ‖π₀ (toTensorN D ((p.1 * x - x) ⊗ₜ[ℂ] (b * y))) v‖ +
            ‖π₀ (toTensorN D ((p.1 * x) ⊗ₜ[ℂ] (b * (p.2 * y - y)))) v‖ := norm_add_le _ _
      _ ≤ ‖p.1 * x - x‖ * ‖b * y‖ * ‖v‖ + ‖x‖ * ‖b‖ * ‖p.2 * y - y‖ * ‖v‖ := by
          refine add_le_add ?_ ?_
          · have hn := (π₀ (toTensorN D ((p.1 * x - x) ⊗ₜ[ℂ] (b * y)))).le_opNorm v
            rw [hπ₀_norm, norm_toTensorN] at hn
            have hc := cstarSeminorm_tmul_le D (p.1 * x - x) (b * y)
            calc _ ≤ D.N ((p.1 * x - x) ⊗ₜ[ℂ] (b * y)) * ‖v‖ := hn
              _ ≤ (‖p.1 * x - x‖ * ‖b * y‖) * ‖v‖ :=
                  mul_le_mul_of_nonneg_right hc (norm_nonneg _)
          · have hn := (π₀ (toTensorN D ((p.1 * x) ⊗ₜ[ℂ] (b * (p.2 * y - y))))).le_opNorm v
            rw [hπ₀_norm, norm_toTensorN] at hn
            have hc := cstarSeminorm_tmul_le D (p.1 * x) (b * (p.2 * y - y))
            calc _ ≤ D.N ((p.1 * x) ⊗ₜ[ℂ] (b * (p.2 * y - y))) * ‖v‖ := hn
              _ ≤ (‖p.1 * x‖ * ‖b * (p.2 * y - y)‖) * ‖v‖ :=
                  mul_le_mul_of_nonneg_right hc (norm_nonneg _)
              _ ≤ (‖x‖ * (‖b‖ * ‖p.2 * y - y‖)) * ‖v‖ := by gcongr; exact norm_mul_le _ _
              _ = _ := by ring
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  exact congrArg Subtype.val (tendsto_nhds_unique ht1 ht2)
private noncomputable def nonunitalLeftRep {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    (hπ₀_norm : ∀ e : TensorN D, ‖π₀ e‖ = ‖e‖) :
    A →⋆ₙₐ[ℂ] (↥(nonunitalH1 D π₀) →L[ℂ] ↥(nonunitalH1 D π₀)) where
  toFun := nonunitalLeftFun D π₀ hπ₀_norm
  map_zero' := nonunital_hcl_eq D π₀ fun x y v => by simp [nonunitalLeft_gen]
  map_add' a₁ a₂ := nonunital_hcl_eq D π₀ fun x y v => by
    simp [nonunitalLeft_gen, add_mul, TensorProduct.add_tmul, map_add]
  map_smul' c a := nonunital_hcl_eq D π₀ fun x y v => by
    change (nonunitalLeftFun D π₀ hπ₀_norm (c • a)
      ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v, _⟩ : H₀) =
      (c • nonunitalLeftFun D π₀ hπ₀_norm a
        ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v, _⟩ : H₀)
    rw [nonunitalLeft_gen, nonunitalLeft_gen, smul_mul_assoc, ← TensorProduct.smul_tmul',
      map_smul, map_smul, ContinuousLinearMap.smul_apply]
  map_mul' a₁ a₂ := nonunital_hcl_eq D π₀ fun x y v => by
    have hm₁ := Submodule.le_topologicalClosure (nonunitalV0 D π₀)
      (Submodule.subset_span ⟨a₂ * x, y, v, rfl⟩)
    have hstep : nonunitalLeftFun D π₀ hπ₀_norm a₂ ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v,
        Submodule.le_topologicalClosure (nonunitalV0 D π₀)
          (Submodule.subset_span ⟨x, y, v, rfl⟩)⟩ =
        ⟨π₀ (toTensorN D ((a₂ * x) ⊗ₜ[ℂ] y)) v, hm₁⟩ :=
      Subtype.ext (nonunitalLeft_gen D π₀ hπ₀_norm a₂ x y v)
    change (nonunitalLeftFun D π₀ hπ₀_norm (a₁ * a₂) _ : H₀) =
      (nonunitalLeftFun D π₀ hπ₀_norm a₁ (nonunitalLeftFun D π₀ hπ₀_norm a₂ _) : H₀)
    rw [hstep, nonunitalLeft_gen, nonunitalLeft_gen, mul_assoc]
  map_star' a := by
    let V₀ := nonunitalV0 D π₀
    let H₁ := nonunitalH1 D π₀
    let V₁ := nonunitalV1 D π₀
    letI := nonunitalH1_complete D π₀
    let πA₀_fun := nonunitalLeftFun D π₀ hπ₀_norm
    refine ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun z => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hin : ∀ z₀ ∈ V₁, ∀ w₀ ∈ V₁,
        ⟪z₀, πA₀_fun (star a) w₀⟫_ℂ = ⟪πA₀_fun a z₀, w₀⟫_ℂ := fun z₀ hz₀ w₀ hw₀ => by
      have hgen : ∀ x₁ y₁ v₁ x₂ y₂ v₂,
          ⟪(⟨π₀ (toTensorN D (x₁ ⊗ₜ[ℂ] y₁)) v₁,
              Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x₁, y₁, v₁, rfl⟩)⟩ : ↥H₁),
            πA₀_fun (star a) ⟨π₀ (toTensorN D (x₂ ⊗ₜ[ℂ] y₂)) v₂,
              Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x₂, y₂, v₂, rfl⟩)⟩⟫_ℂ =
          ⟪πA₀_fun a ⟨π₀ (toTensorN D (x₁ ⊗ₜ[ℂ] y₁)) v₁,
              Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x₁, y₁, v₁, rfl⟩)⟩,
            ⟨π₀ (toTensorN D (x₂ ⊗ₜ[ℂ] y₂)) v₂,
              Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x₂, y₂, v₂, rfl⟩)⟩⟫_ℂ := by
        intro x₁ y₁ v₁ x₂ y₂ v₂
        change ⟪π₀ (toTensorN D (x₁ ⊗ₜ[ℂ] y₁)) v₁,
            (πA₀_fun (star a) ⟨π₀ (toTensorN D (x₂ ⊗ₜ[ℂ] y₂)) v₂, _⟩ : H₀)⟫_ℂ =
          ⟪(πA₀_fun a ⟨π₀ (toTensorN D (x₁ ⊗ₜ[ℂ] y₁)) v₁, _⟩ : H₀),
            π₀ (toTensorN D (x₂ ⊗ₜ[ℂ] y₂)) v₂⟫_ℂ
        rw [nonunitalLeft_gen, nonunitalLeft_gen]
        have lhs_eq : ⟪π₀ (toTensorN D (x₁ ⊗ₜ[ℂ] y₁)) v₁,
            π₀ (toTensorN D ((star a * x₂) ⊗ₜ[ℂ] y₂)) v₂⟫_ℂ =
            ⟪v₁, π₀ (toTensorN D (star (x₁ ⊗ₜ[ℂ] y₁) * ((star a * x₂) ⊗ₜ[ℂ] y₂))) v₂⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            ← ContinuousLinearMap.mul_apply, ← map_star, ← map_mul, ← map_star, ← map_mul]
        have rhs_eq : ⟪π₀ (toTensorN D ((a * x₁) ⊗ₜ[ℂ] y₁)) v₁,
            π₀ (toTensorN D (x₂ ⊗ₜ[ℂ] y₂)) v₂⟫_ℂ =
            ⟪v₁, π₀ (toTensorN D (star ((a * x₁) ⊗ₜ[ℂ] y₁) * (x₂ ⊗ₜ[ℂ] y₂))) v₂⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            ← ContinuousLinearMap.mul_apply, ← map_star, ← map_mul, ← map_star, ← map_mul]
        rw [lhs_eq, rhs_eq]
        refine congrArg (fun t : A ⊗[ℂ] B => ⟪v₁, π₀ (toTensorN D t) v₂⟫_ℂ) ?_
        have hs1 : star (x₁ ⊗ₜ[ℂ] y₁) = star x₁ ⊗ₜ[ℂ] star y₁ := rfl
        have hs2 : star ((a * x₁) ⊗ₜ[ℂ] y₁) = star (a * x₁) ⊗ₜ[ℂ] star y₁ := rfl
        rw [hs1, hs2, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          star_mul, mul_assoc]
      have hstep1 : ∀ x₁ y₁ v₁, ∀ u₀ ∈ V₀, ∀ hu₀ : u₀ ∈ H₁,
          ⟪(⟨π₀ (toTensorN D (x₁ ⊗ₜ[ℂ] y₁)) v₁,
              Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x₁, y₁, v₁, rfl⟩)⟩ : ↥H₁),
            πA₀_fun (star a) ⟨u₀, hu₀⟩⟫_ℂ =
          ⟪πA₀_fun a ⟨π₀ (toTensorN D (x₁ ⊗ₜ[ℂ] y₁)) v₁,
              Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x₁, y₁, v₁, rfl⟩)⟩,
            ⟨u₀, hu₀⟩⟫_ℂ := fun x₁ y₁ v₁ u₀ hu₀ => by
        refine Submodule.span_induction (fun y hy hu => ?_) (fun hu => ?_)
          (fun u₁ u₂ h₁ h₂ ih₁ ih₂ hu => ?_) (fun c u₁ h₁ ih hu => ?_) hu₀
        · obtain ⟨x₂, y₂, v₂, rfl⟩ := hy
          exact hgen x₁ y₁ v₁ x₂ y₂ v₂
        · have h0 : (⟨0, hu⟩ : ↥H₁) = 0 := rfl
          rw [h0, map_zero, inner_zero_right, inner_zero_right]
        · have hm1 := Submodule.le_topologicalClosure V₀ h₁
          have hm2 := Submodule.le_topologicalClosure V₀ h₂
          have ha : (⟨u₁ + u₂, hu⟩ : ↥H₁) = ⟨u₁, hm1⟩ + ⟨u₂, hm2⟩ := rfl
          rw [ha, map_add, inner_add_right, inner_add_right, ih₁ hm1, ih₂ hm2]
        · have hm1 := Submodule.le_topologicalClosure V₀ h₁
          have hs : (⟨c • u₁, hu⟩ : ↥H₁) = c • ⟨u₁, hm1⟩ := rfl
          rw [hs, map_smul, inner_smul_right, inner_smul_right, ih hm1]
      have hstep2 : ∀ u₁ ∈ V₀, ∀ hu₁ : u₁ ∈ H₁,
          ⟪(⟨u₁, hu₁⟩ : ↥H₁), πA₀_fun (star a) w₀⟫_ℂ =
          ⟪πA₀_fun a ⟨u₁, hu₁⟩, w₀⟫_ℂ := fun u₁ hu₁ => by
        refine Submodule.span_induction (fun y hy hu => ?_) (fun hu => ?_)
          (fun s₁ s₂ h₁ h₂ ih₁ ih₂ hu => ?_) (fun c s₁ h₁ ih hu => ?_) hu₁
        · obtain ⟨x₁, y₁, v₁, rfl⟩ := hy
          exact hstep1 x₁ y₁ v₁ w₀.1 hw₀ w₀.2
        · have h0 : (⟨0, hu⟩ : ↥H₁) = 0 := rfl
          rw [h0, map_zero, inner_zero_left, inner_zero_left]
        · have hm1 := Submodule.le_topologicalClosure V₀ h₁
          have hm2 := Submodule.le_topologicalClosure V₀ h₂
          have ha : (⟨s₁ + s₂, hu⟩ : ↥H₁) = ⟨s₁, hm1⟩ + ⟨s₂, hm2⟩ := rfl
          rw [ha, map_add, inner_add_left, inner_add_left, ih₁ hm1, ih₂ hm2]
        · have hm1 := Submodule.le_topologicalClosure V₀ h₁
          have hs : (⟨c • s₁, hu⟩ : ↥H₁) = c • ⟨s₁, hm1⟩ := rfl
          rw [hs, map_smul, inner_smul_left, inner_smul_left, ih hm1]
      exact hstep2 z₀.1 hz₀ z₀.2
    have hcl_w : ∀ z₀ ∈ V₁, ∀ w₀ : ↥H₁,
        ⟪z₀, πA₀_fun (star a) w₀⟫_ℂ = ⟪πA₀_fun a z₀, w₀⟫_ℂ := fun z₀ hz₀ w₀ => by
      have hcl : IsClosed { w' : ↥H₁ |
          ⟪z₀, πA₀_fun (star a) w'⟫_ℂ = ⟪πA₀_fun a z₀, w'⟫_ℂ } :=
        isClosed_eq (continuous_const.inner (πA₀_fun (star a)).continuous)
          (continuous_const.inner continuous_id)
      exact (hcl.closure_subset_iff.mpr fun w' hw' => hin z₀ hz₀ w' hw') (nonunitalV1_dense D π₀ w₀)
    have hcl_z : IsClosed { z' : ↥H₁ |
        ⟪z', πA₀_fun (star a) w⟫_ℂ = ⟪πA₀_fun a z', w⟫_ℂ } :=
      isClosed_eq (continuous_id.inner continuous_const)
        ((πA₀_fun a).continuous.inner continuous_const)
    exact (hcl_z.closure_subset_iff.mpr fun z' hz' => hcl_w z' hz' w) (nonunitalV1_dense D π₀ z)

private noncomputable def nonunitalRightRep {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    (hπ₀_norm : ∀ e : TensorN D, ‖π₀ e‖ = ‖e‖) :
    B →⋆ₙₐ[ℂ] (↥(nonunitalH1 D π₀) →L[ℂ] ↥(nonunitalH1 D π₀)) where
  toFun := nonunitalRightFun D π₀ hπ₀_norm
  map_zero' := nonunital_hcl_eq D π₀ fun x y v => by simp [nonunitalRight_gen]
  map_add' b₁ b₂ := nonunital_hcl_eq D π₀ fun x y v => by
    simp [nonunitalRight_gen, add_mul, TensorProduct.tmul_add, map_add]
  map_smul' c b := nonunital_hcl_eq D π₀ fun x y v => by
    change (nonunitalRightFun D π₀ hπ₀_norm (c • b)
      ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v, _⟩ : H₀) =
      (c • nonunitalRightFun D π₀ hπ₀_norm b
        ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v, _⟩ : H₀)
    rw [nonunitalRight_gen, nonunitalRight_gen, smul_mul_assoc, TensorProduct.tmul_smul,
      map_smul, map_smul, ContinuousLinearMap.smul_apply]
  map_mul' b₁ b₂ := nonunital_hcl_eq D π₀ fun x y v => by
    have hm₁ := Submodule.le_topologicalClosure (nonunitalV0 D π₀)
      (Submodule.subset_span ⟨x, b₂ * y, v, rfl⟩)
    have hstep : nonunitalRightFun D π₀ hπ₀_norm b₂ ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v,
        Submodule.le_topologicalClosure (nonunitalV0 D π₀)
          (Submodule.subset_span ⟨x, y, v, rfl⟩)⟩ =
        ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] (b₂ * y))) v, hm₁⟩ :=
      Subtype.ext (nonunitalRight_gen D π₀ hπ₀_norm b₂ x y v)
    change (nonunitalRightFun D π₀ hπ₀_norm (b₁ * b₂) _ : H₀) =
      (nonunitalRightFun D π₀ hπ₀_norm b₁ (nonunitalRightFun D π₀ hπ₀_norm b₂ _) : H₀)
    rw [hstep, nonunitalRight_gen, nonunitalRight_gen, mul_assoc]
  map_star' b := by
    let V₀ := nonunitalV0 D π₀
    let H₁ := nonunitalH1 D π₀
    let V₁ := nonunitalV1 D π₀
    letI := nonunitalH1_complete D π₀
    let πB₀_fun := nonunitalRightFun D π₀ hπ₀_norm
    refine ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun z => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hin : ∀ z₀ ∈ V₁, ∀ w₀ ∈ V₁,
        ⟪z₀, πB₀_fun (star b) w₀⟫_ℂ = ⟪πB₀_fun b z₀, w₀⟫_ℂ := fun z₀ hz₀ w₀ hw₀ => by
      have hgen : ∀ x₁ y₁ v₁ x₂ y₂ v₂,
          ⟪(⟨π₀ (toTensorN D (x₁ ⊗ₜ[ℂ] y₁)) v₁,
              Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x₁, y₁, v₁, rfl⟩)⟩ : ↥H₁),
            πB₀_fun (star b) ⟨π₀ (toTensorN D (x₂ ⊗ₜ[ℂ] y₂)) v₂,
              Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x₂, y₂, v₂, rfl⟩)⟩⟫_ℂ =
          ⟪πB₀_fun b ⟨π₀ (toTensorN D (x₁ ⊗ₜ[ℂ] y₁)) v₁,
              Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x₁, y₁, v₁, rfl⟩)⟩,
            ⟨π₀ (toTensorN D (x₂ ⊗ₜ[ℂ] y₂)) v₂,
              Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x₂, y₂, v₂, rfl⟩)⟩⟫_ℂ := by
        intro x₁ y₁ v₁ x₂ y₂ v₂
        change ⟪π₀ (toTensorN D (x₁ ⊗ₜ[ℂ] y₁)) v₁,
            (πB₀_fun (star b) ⟨π₀ (toTensorN D (x₂ ⊗ₜ[ℂ] y₂)) v₂, _⟩ : H₀)⟫_ℂ =
          ⟪(πB₀_fun b ⟨π₀ (toTensorN D (x₁ ⊗ₜ[ℂ] y₁)) v₁, _⟩ : H₀),
            π₀ (toTensorN D (x₂ ⊗ₜ[ℂ] y₂)) v₂⟫_ℂ
        rw [nonunitalRight_gen, nonunitalRight_gen]
        have lhs_eq : ⟪π₀ (toTensorN D (x₁ ⊗ₜ[ℂ] y₁)) v₁,
            π₀ (toTensorN D (x₂ ⊗ₜ[ℂ] (star b * y₂))) v₂⟫_ℂ =
            ⟪v₁, π₀ (toTensorN D (star (x₁ ⊗ₜ[ℂ] y₁) * (x₂ ⊗ₜ[ℂ] (star b * y₂)))) v₂⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            ← ContinuousLinearMap.mul_apply, ← map_star, ← map_mul, ← map_star, ← map_mul]
        have rhs_eq : ⟪π₀ (toTensorN D (x₁ ⊗ₜ[ℂ] (b * y₁))) v₁,
            π₀ (toTensorN D (x₂ ⊗ₜ[ℂ] y₂)) v₂⟫_ℂ =
            ⟪v₁, π₀ (toTensorN D (star (x₁ ⊗ₜ[ℂ] (b * y₁)) * (x₂ ⊗ₜ[ℂ] y₂))) v₂⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            ← ContinuousLinearMap.mul_apply, ← map_star, ← map_mul, ← map_star, ← map_mul]
        rw [lhs_eq, rhs_eq]
        refine congrArg (fun t : A ⊗[ℂ] B => ⟪v₁, π₀ (toTensorN D t) v₂⟫_ℂ) ?_
        have hs1 : star (x₁ ⊗ₜ[ℂ] y₁) = star x₁ ⊗ₜ[ℂ] star y₁ := rfl
        have hs2 : star (x₁ ⊗ₜ[ℂ] (b * y₁)) = star x₁ ⊗ₜ[ℂ] star (b * y₁) := rfl
        rw [hs1, hs2, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          star_mul, mul_assoc]
      have hstep1 : ∀ x₁ y₁ v₁, ∀ u₀ ∈ V₀, ∀ hu₀ : u₀ ∈ H₁,
          ⟪(⟨π₀ (toTensorN D (x₁ ⊗ₜ[ℂ] y₁)) v₁,
              Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x₁, y₁, v₁, rfl⟩)⟩ : ↥H₁),
            πB₀_fun (star b) ⟨u₀, hu₀⟩⟫_ℂ =
          ⟪πB₀_fun b ⟨π₀ (toTensorN D (x₁ ⊗ₜ[ℂ] y₁)) v₁,
              Submodule.le_topologicalClosure V₀ (Submodule.subset_span ⟨x₁, y₁, v₁, rfl⟩)⟩,
            ⟨u₀, hu₀⟩⟫_ℂ := fun x₁ y₁ v₁ u₀ hu₀ => by
        refine Submodule.span_induction (fun y hy hu => ?_) (fun hu => ?_)
          (fun u₁ u₂ h₁ h₂ ih₁ ih₂ hu => ?_) (fun c u₁ h₁ ih hu => ?_) hu₀
        · obtain ⟨x₂, y₂, v₂, rfl⟩ := hy
          exact hgen x₁ y₁ v₁ x₂ y₂ v₂
        · have h0 : (⟨0, hu⟩ : ↥H₁) = 0 := rfl
          rw [h0, map_zero, inner_zero_right, inner_zero_right]
        · have hm1 := Submodule.le_topologicalClosure V₀ h₁
          have hm2 := Submodule.le_topologicalClosure V₀ h₂
          have ha : (⟨u₁ + u₂, hu⟩ : ↥H₁) = ⟨u₁, hm1⟩ + ⟨u₂, hm2⟩ := rfl
          rw [ha, map_add, inner_add_right, inner_add_right, ih₁ hm1, ih₂ hm2]
        · have hm1 := Submodule.le_topologicalClosure V₀ h₁
          have hs : (⟨c • u₁, hu⟩ : ↥H₁) = c • ⟨u₁, hm1⟩ := rfl
          rw [hs, map_smul, inner_smul_right, inner_smul_right, ih hm1]
      have hstep2 : ∀ u₁ ∈ V₀, ∀ hu₁ : u₁ ∈ H₁,
          ⟪(⟨u₁, hu₁⟩ : ↥H₁), πB₀_fun (star b) w₀⟫_ℂ =
          ⟪πB₀_fun b ⟨u₁, hu₁⟩, w₀⟫_ℂ := fun u₁ hu₁ => by
        refine Submodule.span_induction (fun y hy hu => ?_) (fun hu => ?_)
          (fun s₁ s₂ h₁ h₂ ih₁ ih₂ hu => ?_) (fun c s₁ h₁ ih hu => ?_) hu₁
        · obtain ⟨x₁, y₁, v₁, rfl⟩ := hy
          exact hstep1 x₁ y₁ v₁ w₀.1 hw₀ w₀.2
        · have h0 : (⟨0, hu⟩ : ↥H₁) = 0 := rfl
          rw [h0, map_zero, inner_zero_left, inner_zero_left]
        · have hm1 := Submodule.le_topologicalClosure V₀ h₁
          have hm2 := Submodule.le_topologicalClosure V₀ h₂
          have ha : (⟨s₁ + s₂, hu⟩ : ↥H₁) = ⟨s₁, hm1⟩ + ⟨s₂, hm2⟩ := rfl
          rw [ha, map_add, inner_add_left, inner_add_left, ih₁ hm1, ih₂ hm2]
        · have hm1 := Submodule.le_topologicalClosure V₀ h₁
          have hs : (⟨c • s₁, hu⟩ : ↥H₁) = c • ⟨s₁, hm1⟩ := rfl
          rw [hs, map_smul, inner_smul_left, inner_smul_left, ih hm1]
      exact hstep2 z₀.1 hz₀ z₀.2
    have hcl_w : ∀ z₀ ∈ V₁, ∀ w₀ : ↥H₁,
        ⟪z₀, πB₀_fun (star b) w₀⟫_ℂ = ⟪πB₀_fun b z₀, w₀⟫_ℂ := fun z₀ hz₀ w₀ => by
      have hcl : IsClosed { w' : ↥H₁ |
          ⟪z₀, πB₀_fun (star b) w'⟫_ℂ = ⟪πB₀_fun b z₀, w'⟫_ℂ } :=
        isClosed_eq (continuous_const.inner (πB₀_fun (star b)).continuous)
          (continuous_const.inner continuous_id)
      exact (hcl.closure_subset_iff.mpr fun w' hw' => hin z₀ hz₀ w' hw') (nonunitalV1_dense D π₀ w₀)
    have hcl_z : IsClosed { z' : ↥H₁ |
        ⟪z', πB₀_fun (star b) w⟫_ℂ = ⟪πB₀_fun b z', w⟫_ℂ } :=
      isClosed_eq (continuous_id.inner continuous_const)
        ((πB₀_fun b).continuous.inner continuous_const)
    exact (hcl_z.closure_subset_iff.mpr fun z' hz' => hcl_w z' hz' w) (nonunitalV1_dense D π₀ z)

private lemma nonunitalLeft_mul_right {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    (hπ₀_norm : ∀ e : TensorN D, ‖π₀ e‖ = ‖e‖) (a : A) (b : B) :
    nonunitalLeftRep D π₀ hπ₀_norm a * nonunitalRightRep D π₀ hπ₀_norm b =
      nonunitalPiH1 D π₀ hπ₀_norm (toTensorN D (a ⊗ₜ[ℂ] b)) :=
  nonunital_hcl_eq D π₀ fun x y v => by
    have hmB := Submodule.le_topologicalClosure (nonunitalV0 D π₀)
      (Submodule.subset_span ⟨x, b * y, v, rfl⟩)
    have hB : nonunitalRightRep D π₀ hπ₀_norm b ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v,
        Submodule.le_topologicalClosure (nonunitalV0 D π₀)
          (Submodule.subset_span ⟨x, y, v, rfl⟩)⟩ =
        ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] (b * y))) v, hmB⟩ :=
      Subtype.ext (nonunitalRight_gen D π₀ hπ₀_norm b x y v)
    change (nonunitalLeftRep D π₀ hπ₀_norm a (nonunitalRightRep D π₀ hπ₀_norm b _) : H₀) =
      (nonunitalPiH1 D π₀ hπ₀_norm (toTensorN D (a ⊗ₜ[ℂ] b)) _ : H₀)
    rw [hB, show (nonunitalLeftRep D π₀ hπ₀_norm a ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] (b * y))) v, hmB⟩ : H₀) =
        π₀ (toTensorN D ((a * x) ⊗ₜ[ℂ] (b * y))) v from nonunitalLeft_gen D π₀ hπ₀_norm a x (b * y) v]
    change _ = π₀ (toTensorN D (a ⊗ₜ[ℂ] b)) (π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v)
    rw [← ContinuousLinearMap.mul_apply, ← map_mul, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul]

private lemma nonunitalLeft_right_comm {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (D : CStarSeminormData A B) {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] (π₀ : TensorN D →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    (hπ₀_norm : ∀ e : TensorN D, ‖π₀ e‖ = ‖e‖) (a : A) (b : B) :
    nonunitalLeftRep D π₀ hπ₀_norm a * nonunitalRightRep D π₀ hπ₀_norm b =
      nonunitalRightRep D π₀ hπ₀_norm b * nonunitalLeftRep D π₀ hπ₀_norm a := by
  rw [nonunitalLeft_mul_right D π₀ hπ₀_norm a b]
  refine (nonunital_hcl_eq D π₀ fun x y v => ?_).symm
  have hmA := Submodule.le_topologicalClosure (nonunitalV0 D π₀)
    (Submodule.subset_span ⟨a * x, y, v, rfl⟩)
  have hA : nonunitalLeftRep D π₀ hπ₀_norm a ⟨π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v,
      Submodule.le_topologicalClosure (nonunitalV0 D π₀)
        (Submodule.subset_span ⟨x, y, v, rfl⟩)⟩ =
      ⟨π₀ (toTensorN D ((a * x) ⊗ₜ[ℂ] y)) v, hmA⟩ :=
    Subtype.ext (nonunitalLeft_gen D π₀ hπ₀_norm a x y v)
  change (nonunitalRightRep D π₀ hπ₀_norm b (nonunitalLeftRep D π₀ hπ₀_norm a _) : H₀) =
    (nonunitalPiH1 D π₀ hπ₀_norm (toTensorN D (a ⊗ₜ[ℂ] b)) _ : H₀)
  rw [hA, show (nonunitalRightRep D π₀ hπ₀_norm b ⟨π₀ (toTensorN D ((a * x) ⊗ₜ[ℂ] y)) v, hmA⟩ : H₀) =
      π₀ (toTensorN D ((a * x) ⊗ₜ[ℂ] (b * y))) v from nonunitalRight_gen D π₀ hπ₀_norm b (a * x) y v]
  change _ = π₀ (toTensorN D (a ⊗ₜ[ℂ] b)) (π₀ (toTensorN D (x ⊗ₜ[ℂ] y)) v)
  rw [← ContinuousLinearMap.mul_apply, ← map_mul, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul]

private lemma starLift_inr {R A C : Type*} [CommSemiring R] [StarRing R]
    [NonUnitalSemiring A] [StarRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [Semiring C] [Algebra R C] [StarRing C] [StarModule R C]
    (φ : A →⋆ₙₐ[R] C) (a : A) :
    Unitization.starLift φ (a : Unitization R A) = φ a :=
  DFunLike.congr_fun (Unitization.starLift.left_inv φ) a

private lemma unitizationFstStarHom_inr (E : Type*) [NonUnitalCStarAlgebra E] (x : E) :
    unitizationFstStarHom E (x : Unitization ℂ E) = 0 := by
  change (x : Unitization ℂ E).fst = 0
  simp

private lemma generalLeftRightUnital_comm {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (πA₀ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (πB₀ : B →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁))
    (hcomm : ∀ a b, πA₀ a * πB₀ b = πB₀ b * πA₀ a)
    (a' : Unitization ℂ A) (b' : Unitization ℂ B) :
    Unitization.starLift πA₀ a' * Unitization.starLift πB₀ b' =
      Unitization.starLift πB₀ b' * Unitization.starLift πA₀ a' := by
  let πA₀' : Unitization ℂ A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁) := Unitization.starLift πA₀
  let πB₀' : Unitization ℂ B →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁) := Unitization.starLift πB₀
  induction a' using Unitization.ind with
  | inl_add_inr c a =>
    induction b' using Unitization.ind with
    | inl_add_inr d b =>
      change πA₀' (algebraMap ℂ _ c + (a : Unitization ℂ A)) *
          πB₀' (algebraMap ℂ _ d + (b : Unitization ℂ B)) =
        πB₀' (algebraMap ℂ _ d + (b : Unitization ℂ B)) *
          πA₀' (algebraMap ℂ _ c + (a : Unitization ℂ A))
      simp only [map_add, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
        add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      rw [show πA₀' (a : Unitization ℂ A) = πA₀ a from starLift_inr πA₀ a,
        show πB₀' (b : Unitization ℂ B) = πB₀ b from starLift_inr πB₀ b, hcomm a b]
      simp only [smul_add, smul_smul, mul_comm d c]
      abel

private noncomputable def generalProdRepLM {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (πA₀ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (πB₀ : B →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) :
    (Unitization ℂ A ⊗[ℂ] Unitization ℂ B) →ₗ[ℂ] (H₁ →L[ℂ] H₁) :=
  TensorProduct.lift
    { toFun := fun a' =>
        { toFun := fun b' => Unitization.starLift πA₀ a' * Unitization.starLift πB₀ b'
          map_add' := fun b₁ b₂ => by rw [map_add, mul_add]
          map_smul' := fun c b => by ext v; simp [map_smul] }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b' => by dsimp; rw [map_add, add_mul]
      map_smul' := fun c a' => LinearMap.ext fun b' => by ext v; simp [map_smul] }

private lemma generalProdRepLM_tmul {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (πA₀ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (πB₀ : B →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁))
    (a' : Unitization ℂ A) (b' : Unitization ℂ B) :
    generalProdRepLM πA₀ πB₀ (a' ⊗ₜ[ℂ] b') =
      Unitization.starLift πA₀ a' * Unitization.starLift πB₀ b' :=
  TensorProduct.lift.tmul a' b'

private noncomputable def generalProdRep {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (πA₀ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (πB₀ : B →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁))
    (hcomm : ∀ a b, πA₀ a * πB₀ b = πB₀ b * πA₀ a) :
    (Unitization ℂ A ⊗[ℂ] Unitization ℂ B) →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁) where
  toFun := generalProdRepLM πA₀ πB₀
  map_zero' := (generalProdRepLM πA₀ πB₀).map_zero
  map_add' := (generalProdRepLM πA₀ πB₀).map_add
  map_one' := by
    change generalProdRepLM πA₀ πB₀ 1 = 1
    rw [Algebra.TensorProduct.one_def, generalProdRepLM_tmul, map_one, map_one, one_mul]
  commutes' c := by
    change generalProdRepLM πA₀ πB₀ (algebraMap ℂ _ c) = algebraMap ℂ _ c
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      ← TensorProduct.smul_tmul', map_smul, generalProdRepLM_tmul, map_one, map_one, one_mul,
      Algebra.algebraMap_eq_smul_one]
  map_mul' w₁ w₂ := by
    induction w₁ using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [add_mul, map_add, hx, hy]
    | tmul a₁ b₁ =>
      induction w₂ using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [mul_add, map_add, hx, hy]
      | tmul a₂ b₂ =>
        change generalProdRepLM πA₀ πB₀ ((a₁ ⊗ₜ[ℂ] b₁) * (a₂ ⊗ₜ[ℂ] b₂)) =
          generalProdRepLM πA₀ πB₀ (a₁ ⊗ₜ[ℂ] b₁) *
            generalProdRepLM πA₀ πB₀ (a₂ ⊗ₜ[ℂ] b₂)
        rw [Algebra.TensorProduct.tmul_mul_tmul, generalProdRepLM_tmul,
          generalProdRepLM_tmul, generalProdRepLM_tmul, map_mul, map_mul]
        calc Unitization.starLift πA₀ a₁ * Unitization.starLift πA₀ a₂ *
              (Unitization.starLift πB₀ b₁ * Unitization.starLift πB₀ b₂)
            = Unitization.starLift πA₀ a₁ *
                (Unitization.starLift πA₀ a₂ * Unitization.starLift πB₀ b₁) *
                Unitization.starLift πB₀ b₂ := by noncomm_ring
          _ = Unitization.starLift πA₀ a₁ *
                (Unitization.starLift πB₀ b₁ * Unitization.starLift πA₀ a₂) *
                Unitization.starLift πB₀ b₂ := by
              rw [generalLeftRightUnital_comm πA₀ πB₀ hcomm a₂ b₁]
          _ = (Unitization.starLift πA₀ a₁ * Unitization.starLift πB₀ b₁) *
                (Unitization.starLift πA₀ a₂ * Unitization.starLift πB₀ b₂) := by
              noncomm_ring
  map_star' w := by
    induction w using TensorProduct.induction_on with
    | zero =>
      change generalProdRepLM πA₀ πB₀ (star 0) = star (generalProdRepLM πA₀ πB₀ 0)
      simp only [star_zero, map_zero]
    | add x y hx hy =>
      change generalProdRepLM πA₀ πB₀ (star (x + y)) = star (generalProdRepLM πA₀ πB₀ (x + y))
      simp only [star_add, map_add, hx, hy]
    | tmul a' b' =>
      change generalProdRepLM πA₀ πB₀ (star (a' ⊗ₜ[ℂ] b')) =
        star (generalProdRepLM πA₀ πB₀ (a' ⊗ₜ[ℂ] b'))
      have hs : star (a' ⊗ₜ[ℂ] b') = star a' ⊗ₜ[ℂ] star b' := rfl
      rw [hs, generalProdRepLM_tmul, generalProdRepLM_tmul,
        generalLeftRightUnital_comm πA₀ πB₀ hcomm (star a') (star b')]
      simp only [map_star, star_mul]

private noncomputable def unitizationMap1LM (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    (Unitization ℂ A ⊗[ℂ] Unitization ℂ B) →ₗ[ℂ] Unitization ℂ B :=
  let εA := unitizationFstStarHom A
  TensorProduct.lift
    { toFun := fun a' =>
        { toFun := fun b' => εA a' • b'
          map_add' := fun b₁ b₂ => smul_add _ b₁ b₂
          map_smul' := fun c b => smul_comm (εA a') c b }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b' => by simp [map_add, add_smul]
      map_smul' := fun c a' => LinearMap.ext fun b' => by simp [map_smul, mul_smul] }

private lemma unitizationMap1LM_tmul (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (a' : Unitization ℂ A) (b' : Unitization ℂ B) :
    unitizationMap1LM A B (a' ⊗ₜ[ℂ] b') = unitizationFstStarHom A a' • b' :=
  TensorProduct.lift.tmul a' b'

private noncomputable def unitizationMap1 (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    (Unitization ℂ A ⊗[ℂ] Unitization ℂ B) →⋆ₐ[ℂ] Unitization ℂ B where
  toFun := unitizationMap1LM A B
  map_zero' := (unitizationMap1LM A B).map_zero
  map_add' := (unitizationMap1LM A B).map_add
  map_one' := by
    change unitizationMap1LM A B 1 = 1
    rw [Algebra.TensorProduct.one_def, unitizationMap1LM_tmul, map_one, one_smul]
  commutes' c := by
    change unitizationMap1LM A B (algebraMap ℂ _ c) = algebraMap ℂ _ c
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      ← TensorProduct.smul_tmul', map_smul, unitizationMap1LM_tmul, map_one, one_smul,
      Algebra.algebraMap_eq_smul_one]
  map_mul' w₁ w₂ := by
    induction w₁ using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [add_mul, map_add, hx, hy]
    | tmul a₁ b₁ =>
      induction w₂ using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [mul_add, map_add, hx, hy]
      | tmul a₂ b₂ =>
        change unitizationMap1LM A B ((a₁ ⊗ₜ[ℂ] b₁) * (a₂ ⊗ₜ[ℂ] b₂)) =
          unitizationMap1LM A B (a₁ ⊗ₜ[ℂ] b₁) * unitizationMap1LM A B (a₂ ⊗ₜ[ℂ] b₂)
        rw [Algebra.TensorProduct.tmul_mul_tmul, unitizationMap1LM_tmul,
          unitizationMap1LM_tmul, unitizationMap1LM_tmul, map_mul, smul_mul_smul_comm]
  map_star' w := by
    induction w using TensorProduct.induction_on with
    | zero =>
      change unitizationMap1LM A B (star 0) = star (unitizationMap1LM A B 0)
      simp only [star_zero, map_zero]
    | add x y hx hy =>
      change unitizationMap1LM A B (star (x + y)) = star (unitizationMap1LM A B (x + y))
      simp only [star_add, map_add, hx, hy]
    | tmul a' b' =>
      change unitizationMap1LM A B (star (a' ⊗ₜ[ℂ] b')) =
        star (unitizationMap1LM A B (a' ⊗ₜ[ℂ] b'))
      have hs : star (a' ⊗ₜ[ℂ] b') = star a' ⊗ₜ[ℂ] star b' := rfl
      rw [hs, unitizationMap1LM_tmul, unitizationMap1LM_tmul, map_star, star_smul]

private noncomputable def unitizationMap2LM (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    (Unitization ℂ A ⊗[ℂ] Unitization ℂ B) →ₗ[ℂ] Unitization ℂ A :=
  let εB := unitizationFstStarHom B
  TensorProduct.lift
    { toFun := fun a' =>
        { toFun := fun b' => εB b' • a'
          map_add' := fun b₁ b₂ => by simp [map_add, add_smul]
          map_smul' := fun c b => by simp [map_smul, mul_smul] }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b' => smul_add _ a₁ a₂
      map_smul' := fun c a' => LinearMap.ext fun b' => smul_comm (εB b') c a' }

private lemma unitizationMap2LM_tmul (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (a' : Unitization ℂ A) (b' : Unitization ℂ B) :
    unitizationMap2LM A B (a' ⊗ₜ[ℂ] b') = unitizationFstStarHom B b' • a' :=
  TensorProduct.lift.tmul a' b'

private noncomputable def unitizationMap2 (A B : Type u) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    (Unitization ℂ A ⊗[ℂ] Unitization ℂ B) →⋆ₐ[ℂ] Unitization ℂ A where
  toFun := unitizationMap2LM A B
  map_zero' := (unitizationMap2LM A B).map_zero
  map_add' := (unitizationMap2LM A B).map_add
  map_one' := by
    change unitizationMap2LM A B 1 = 1
    rw [Algebra.TensorProduct.one_def, unitizationMap2LM_tmul, map_one, one_smul]
  commutes' c := by
    change unitizationMap2LM A B (algebraMap ℂ _ c) = algebraMap ℂ _ c
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      ← TensorProduct.smul_tmul', map_smul, unitizationMap2LM_tmul, map_one, one_smul]
  map_mul' w₁ w₂ := by
    induction w₁ using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [add_mul, map_add, hx, hy]
    | tmul a₁ b₁ =>
      induction w₂ using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [mul_add, map_add, hx, hy]
      | tmul a₂ b₂ =>
        change unitizationMap2LM A B ((a₁ ⊗ₜ[ℂ] b₁) * (a₂ ⊗ₜ[ℂ] b₂)) =
          unitizationMap2LM A B (a₁ ⊗ₜ[ℂ] b₁) * unitizationMap2LM A B (a₂ ⊗ₜ[ℂ] b₂)
        rw [Algebra.TensorProduct.tmul_mul_tmul, unitizationMap2LM_tmul,
          unitizationMap2LM_tmul, unitizationMap2LM_tmul, map_mul, smul_mul_smul_comm]
  map_star' w := by
    induction w using TensorProduct.induction_on with
    | zero =>
      change unitizationMap2LM A B (star 0) = star (unitizationMap2LM A B 0)
      simp only [star_zero, map_zero]
    | add x y hx hy =>
      change unitizationMap2LM A B (star (x + y)) = star (unitizationMap2LM A B (x + y))
      simp only [star_add, map_add, hx, hy]
    | tmul a' b' =>
      change unitizationMap2LM A B (star (a' ⊗ₜ[ℂ] b')) =
        star (unitizationMap2LM A B (a' ⊗ₜ[ℂ] b'))
      have hs : star (a' ⊗ₜ[ℂ] b') = star a' ⊗ₜ[ℂ] star b' := rfl
      rw [hs, unitizationMap2LM_tmul, unitizationMap2LM_tmul, map_star, star_smul]

private noncomputable def unitizationInrTensorLM (A B : Type u)
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    (A ⊗[ℂ] B) →ₗ[ℂ] (Unitization ℂ A ⊗[ℂ] Unitization ℂ B) :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => (a : Unitization ℂ A) ⊗ₜ[ℂ] (b : Unitization ℂ B)
          map_add' := fun b₁ b₂ => by simp [Unitization.inr_add, TensorProduct.tmul_add]
          map_smul' := fun c b => by simp [Unitization.inr_smul, TensorProduct.tmul_smul] }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => by
        simp [Unitization.inr_add, TensorProduct.add_tmul]
      map_smul' := fun c a => LinearMap.ext fun b => by
        simp [Unitization.inr_smul, TensorProduct.smul_tmul'] }

lemma takesaki_min_le {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (N : Seminorm ℂ (A ⊗[ℂ] B)) (hN : IsCStarSeminorm N)
    (hpos : ∀ a : A, ∀ b : B, a ≠ 0 → b ≠ 0 → 0 < N (a ⊗ₜ[ℂ] b))
    (u : A ⊗[ℂ] B) :
    minSeminorm u ≤ N u := by
  let D : CStarSeminormData A B := ⟨N, hN⟩
  let E := TensorN D
  obtain ⟨H₀, _, _, _, π₀, hπ₀_norm⟩ := exists_faithful_rep (E := E)
  let V₀ := nonunitalV0 D π₀
  let H₁ := nonunitalH1 D π₀
  let πH₁ := nonunitalPiH1 D π₀ hπ₀_norm
  have hπH₁_norm := nonunitalPiH1_norm D π₀ hπ₀_norm
  let πA₀ := nonunitalLeftRep D π₀ hπ₀_norm
  let πB₀ := nonunitalRightRep D π₀ hπ₀_norm
  have hcompat := nonunitalLeft_mul_right D π₀ hπ₀_norm
  have hcomm := nonunitalLeft_right_comm D π₀ hπ₀_norm
  let εA := unitizationFstStarHom A
  let εB := unitizationFstStarHom B
  let Φ := generalProdRep πA₀ πB₀ hcomm
  let map₁ := unitizationMap1 A B
  let map₂ := unitizationMap2 A B
  let N' : Seminorm ℂ (Unitization ℂ A ⊗[ℂ] Unitization ℂ B) :=
    { toFun := fun w => max ‖Φ w‖ (max ‖map₁ w‖ ‖map₂ w‖)
      map_zero' := by simp
      add_le' := fun x y => by
        refine max_le ?_ (max_le ?_ ?_)
        · rw [map_add]
          exact (norm_add_le (Φ x) (Φ y)).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
        · rw [map_add]
          exact (norm_add_le (map₁ x) (map₁ y)).trans
            (add_le_add ((le_max_left _ _).trans (le_max_right _ _))
              ((le_max_left _ _).trans (le_max_right _ _)))
        · rw [map_add]
          exact (norm_add_le (map₂ x) (map₂ y)).trans
            (add_le_add ((le_max_right _ _).trans (le_max_right _ _))
              ((le_max_right _ _).trans (le_max_right _ _)))
      neg' := fun x => by simp
      smul' := fun c x => by
        simp only [map_smul, norm_smul]
        rw [← mul_max_of_nonneg _ _ (norm_nonneg c), ← mul_max_of_nonneg _ _ (norm_nonneg c)] }
  have hN' : IsCStarSeminorm N' :=
    { mul_le := fun x y => by
        change max ‖Φ (x * y)‖ (max ‖map₁ (x * y)‖ ‖map₂ (x * y)‖) ≤
          max ‖Φ x‖ (max ‖map₁ x‖ ‖map₂ x‖) * max ‖Φ y‖ (max ‖map₁ y‖ ‖map₂ y‖)
        refine max_le ?_ (max_le ?_ ?_)
        · rw [map_mul]
          exact (norm_mul_le (Φ x) (Φ y)).trans
            (mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _)
              (le_trans (norm_nonneg _) (le_max_left _ _)))
        · rw [map_mul]
          exact (norm_mul_le (map₁ x) (map₁ y)).trans
            (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
              ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)
              (le_trans (norm_nonneg _) (le_max_left _ _)))
        · rw [map_mul]
          exact (norm_mul_le (map₂ x) (map₂ y)).trans
            (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
              ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)
              (le_trans (norm_nonneg _) (le_max_left _ _)))
      star_eq := fun x => by
        change max ‖Φ (star x)‖ (max ‖map₁ (star x)‖ ‖map₂ (star x)‖) =
          max ‖Φ x‖ (max ‖map₁ x‖ ‖map₂ x‖)
        simp only [map_star, norm_star]
      star_mul_self := fun x => by
        change max ‖Φ (star x * x)‖ (max ‖map₁ (star x * x)‖ ‖map₂ (star x * x)‖) =
          (max ‖Φ x‖ (max ‖map₁ x‖ ‖map₂ x‖)) ^ 2
        rw [map_mul, map_star, map_mul, map_star, map_mul, map_star,
          CStarRing.norm_star_mul_self (x := Φ x),
          CStarRing.norm_star_mul_self (x := map₁ x),
          CStarRing.norm_star_mul_self (x := map₂ x),
          ← sq, ← sq, ← sq]
        exact max_sq_eq (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) }
  let D' : CStarSeminormData (Unitization ℂ A) (Unitization ℂ B) := ⟨N', hN'⟩
  let ιLM := unitizationInrTensorLM A B
  have hι_tmul : ∀ (a : A) (b : B), ιLM (a ⊗ₜ[ℂ] b) = (a : Unitization ℂ A) ⊗ₜ[ℂ] (b : Unitization ℂ B) :=
    fun a b => TensorProduct.lift.tmul a b
  have hmap₁_ι : ∀ w : A ⊗[ℂ] B, map₁ (ιLM w) = 0 := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul a b =>
      rw [hι_tmul]
      change unitizationMap1LM A B ((a : Unitization ℂ A) ⊗ₜ[ℂ] (b : Unitization ℂ B)) = 0
      rw [unitizationMap1LM_tmul, unitizationFstStarHom_inr, zero_smul]
  have hmap₂_ι : ∀ w : A ⊗[ℂ] B, map₂ (ιLM w) = 0 := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul a b =>
      rw [hι_tmul]
      change unitizationMap2LM A B ((a : Unitization ℂ A) ⊗ₜ[ℂ] (b : Unitization ℂ B)) = 0
      rw [unitizationMap2LM_tmul, unitizationFstStarHom_inr, zero_smul]
  have hΦ_ι : ∀ w : A ⊗[ℂ] B, Φ (ιLM w) = πH₁ (toTensorN D w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul a b =>
      rw [hι_tmul]
      change generalProdRepLM πA₀ πB₀
          ((a : Unitization ℂ A) ⊗ₜ[ℂ] (b : Unitization ℂ B)) =
        πH₁ (toTensorN D (a ⊗ₜ[ℂ] b))
      rw [generalProdRepLM_tmul, starLift_inr, starLift_inr]
      exact hcompat a b
  have hN'_ι : ∀ w : A ⊗[ℂ] B, N' (ιLM w) = N w := fun w => by
    change max ‖Φ (ιLM w)‖ (max ‖map₁ (ιLM w)‖ ‖map₂ (ιLM w)‖) = N w
    rw [hmap₁_ι w, hmap₂_ι w, hΦ_ι w, norm_zero, norm_zero, max_self, hπH₁_norm, norm_toTensorN]
    exact max_eq_left (apply_nonneg N w)
  have hpos' : ∀ a' : Unitization ℂ A, ∀ b' : Unitization ℂ B,
      a' ≠ 0 → b' ≠ 0 → 0 < D'.N (a' ⊗ₜ[ℂ] b') := fun a' b' ha' hb' => by
    by_cases hfa : a'.fst ≠ 0
    · have hnz : map₁ (a' ⊗ₜ[ℂ] b') ≠ 0 := by
        change unitizationMap1LM A B (a' ⊗ₜ[ℂ] b') ≠ 0
        rw [unitizationMap1LM_tmul]
        exact smul_ne_zero hfa hb'
      exact (norm_pos_iff.mpr hnz).trans_le ((le_max_left _ _).trans (le_max_right _ _))
    · by_cases hfb : b'.fst ≠ 0
      · have hnz : map₂ (a' ⊗ₜ[ℂ] b') ≠ 0 := by
          change unitizationMap2LM A B (a' ⊗ₜ[ℂ] b') ≠ 0
          rw [unitizationMap2LM_tmul]
          exact smul_ne_zero hfb ha'
        exact (norm_pos_iff.mpr hnz).trans_le ((le_max_right _ _).trans (le_max_right _ _))
      · push Not at hfa hfb
        have ha_eq : a' = (a'.snd : Unitization ℂ A) := by
          ext <;> simp [hfa]
        have hb_eq : b' = (b'.snd : Unitization ℂ B) := by
          ext <;> simp [hfb]
        have ha_ne : a'.snd ≠ 0 := fun h => ha' (by rw [ha_eq, h, Unitization.inr_zero])
        have hb_ne : b'.snd ≠ 0 := fun h => hb' (by rw [hb_eq, h, Unitization.inr_zero])
        rw [ha_eq, hb_eq, ← hι_tmul]
        change 0 < N' (ιLM (a'.snd ⊗ₜ[ℂ] b'.snd))
        rw [hN'_ι]
        exact hpos a'.snd b'.snd ha_ne hb_ne
  refine MinSeminormed.minSeminorm_le_of_all fun H K _ _ _ _ _ _ πA πB => ?_
  let πA' : Unitization ℂ A →⋆ₐ[ℂ] (H →L[ℂ] H) := Unitization.starLift πA
  let πB' : Unitization ℂ B →⋆ₐ[ℂ] (K →L[ℂ] K) := Unitization.starLift πB
  have hrep_eq : tensorRep πA πB u =
      tensorRep πA'.toNonUnitalStarAlgHom πB'.toNonUnitalStarAlgHom (ιLM u) := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul a b =>
      rw [hι_tmul]
      change tensorOp (πA a) (πB b) = tensorOp (πA' (a : Unitization ℂ A)) (πB' (b : Unitization ℂ B))
      rw [show πA' (a : Unitization ℂ A) = πA a from starLift_inr πA a,
        show πB' (b : Unitization ℂ B) = πB b from starLift_inr πB b]
  rw [hrep_eq]
  have h1 := MinSeminormed.norm_tensorRep_le
    πA'.toNonUnitalStarAlgHom πB'.toNonUnitalStarAlgHom (u := ιLM u)
  have h2 := unital_takesaki_min_le D' hpos' (ιLM u)
  exact h1.trans (h2.trans_eq (hN'_ι u))

end NonUnitalReduction

section ClosedIdeals

/-- Closed two-sided ideals in a non-unital C*-algebra are *-invariant. -/
lemma ideal_star_mem {D : Type*} [NonUnitalCStarAlgebra D]
    (I : Submodule ℂ D) (hclosed : IsClosed (I : Set D))
    (hideal : ∀ x : D, ∀ y ∈ I, x * y ∈ I ∧ y * x ∈ I)
    {y : D} (hy : y ∈ I) : star y ∈ I := by
  letI := CStarAlgebra.spectralOrder D
  haveI := CStarAlgebra.spectralOrderedRing D
  letI := CStarAlgebra.spectralOrder D⁺¹
  haveI := CStarAlgebra.spectralOrderedRing D⁺¹
  let x : D := star y * y
  have hx0 : 0 ≤ x := star_mul_self_nonneg y
  have hxI : x ∈ I := (hideal (star y) y hy).1
  let SI : NonUnitalStarSubalgebra ℝ D :=
    { carrier := { z : D | z ∈ I ∧ star z ∈ I }
      zero_mem' := ⟨I.zero_mem, by simp [I.zero_mem]⟩
      add_mem' := fun ha hb => ⟨I.add_mem ha.1 hb.1, by simpa [star_add] using I.add_mem ha.2 hb.2⟩
      mul_mem' := fun ha hb =>
        ⟨(hideal _ _ hb.1).1, by simpa [star_mul] using (hideal _ _ ha.2).1⟩
      smul_mem' := fun r {a} ha =>
        ⟨I.smul_mem (r : ℂ) ha.1, by
          simpa [star_smul, star_trivial] using I.smul_mem (r : ℂ) ha.2⟩
      star_mem' := fun ha => ⟨ha.2, by simpa using ha.1⟩ }
  have hSI_closed : IsClosed (SI : Set D) := hclosed.inter (hclosed.preimage continuous_star)
  have hxSI : x ∈ SI := ⟨hxI, by simpa [hx0.isSelfAdjoint.star_eq] using hxI⟩
  let f : ℕ → ℝ → ℝ := fun n t => min ((n : ℝ) * t) 1
  let e : ℕ → D := fun n => cfcₙ (f n) x
  have he_mem : ∀ n : ℕ, e n ∈ I := fun n => (cfcₙ_mem (f n) hxSI).1
  have he_sa : ∀ n : ℕ, IsSelfAdjoint (e n) := fun n => by
    dsimp [e]
    exact IsSelfAdjoint.cfcₙ
  have he_prod : ∀ n : ℕ, e n * star y ∈ I := fun n => (hideal (star y) (e n) (he_mem n)).2
  have hnorm_le : ∀ n : ℕ, 0 < n → ‖star y - e n * star y‖ ^ 2 ≤ (n : ℝ)⁻¹ := fun n hn => by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hstar_eq : star y - e n * star y = star (y - y * e n) := by
      simp [star_sub, star_mul, (he_sa n).star_eq]
    rw [hstar_eq, norm_star, sq, ← CStarRing.norm_star_mul_self]
    have h1 : ((star (y - y * e n) * (y - y * e n) : D) : D⁺¹) =
        ((1 : D⁺¹) - e n) * (x : D⁺¹) * ((1 : D⁺¹) - e n) := by
      rw [Unitization.inr_mul, Unitization.inr_star, Unitization.inr_sub, Unitization.inr_mul]
      simp only [star_sub, star_mul, (he_sa n).inr ℂ |>.star_eq, x, Unitization.inr_mul,
        Unitization.inr_star]
      noncomm_ring
    rw [← Unitization.norm_inr (𝕜 := ℂ), h1]
    have he_eq : (e n : D⁺¹) = cfc (f n) (x : D⁺¹) :=
      Unitization.real_cfcₙ_eq_cfc_inr x (f n) (by simp [f])
    have hx_sa : IsSelfAdjoint (x : D⁺¹) := hx0.isSelfAdjoint.inr ℂ
    let g : ℝ → ℝ := fun t => (1 - f n t) ^ 2 * t
    have hcfc_eq : ((1 : D⁺¹) - e n) * (x : D⁺¹) * ((1 : D⁺¹) - e n) = cfc g (x : D⁺¹) := by
      rw [he_eq]
      have hf_cont : Continuous (f n) := by
        dsimp only [f]
        exact (continuous_const.mul continuous_id).min continuous_const
      have h1sub : (1 : D⁺¹) - cfc (f n) (x : D⁺¹) = cfc (fun t => 1 - f n t) (x : D⁺¹) := by
        rw [← cfc_const_one (R := ℝ) (x : D⁺¹),
          ← cfc_sub (fun _ => 1) (f n) (x : D⁺¹) continuousOn_const hf_cont.continuousOn]
      rw [h1sub]
      conv_lhs => arg 1; arg 2; rw [← cfc_id' ℝ (x : D⁺¹)]
      rw [← cfc_mul (fun t => 1 - f n t) (fun t => t) (x : D⁺¹)
          (continuous_const.sub hf_cont).continuousOn continuousOn_id,
        ← cfc_mul (fun t => (1 - f n t) * t) (fun t => 1 - f n t) (x : D⁺¹)
          ((continuous_const.sub hf_cont).mul continuous_id).continuousOn
          (continuous_const.sub hf_cont).continuousOn]
      refine cfc_congr fun t _ => by simp only [g]; ring
    rw [hcfc_eq]
    refine norm_cfc_le (a := (x : D⁺¹)) (by positivity) fun t ht => ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg (Unitization.inr_nonneg_iff.mpr hx0) ht
    have hgt0 : 0 ≤ g t := mul_nonneg (sq_nonneg _) ht0
    rw [Real.norm_of_nonneg hgt0]
    dsimp only [g, f]
    by_cases hnt : 1 ≤ (n : ℝ) * t
    · rw [min_eq_right hnt, sub_self, sq, zero_mul, zero_mul]
      positivity
    · push Not at hnt
      rw [min_eq_left hnt.le]
      have h01 : 0 ≤ 1 - (n : ℝ) * t := sub_nonneg.mpr hnt.le
      have h10 : 1 - (n : ℝ) * t ≤ 1 := sub_le_self _ (mul_nonneg hn'.le ht0)
      have hsq : (1 - (n : ℝ) * t) ^ 2 ≤ 1 := by nlinarith
      have htn : t ≤ (n : ℝ)⁻¹ := by
        rw [inv_eq_one_div]
        exact ((lt_div_iff₀' hn').mpr (by linarith)).le
      calc (1 - (n : ℝ) * t) ^ 2 * t ≤ 1 * t := mul_le_mul_of_nonneg_right hsq ht0
        _ = t := one_mul t
        _ ≤ (n : ℝ)⁻¹ := htn
  have htend : Filter.Tendsto (fun n : ℕ => e n * star y) Filter.atTop (nhds (star y)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (mul_pos hε hε)
    refine ⟨N + 1, fun n hn => ?_⟩
    have hn0 : 0 < n := Nat.succ_le_iff.mp (Nat.le_trans (Nat.le_add_left 1 N) hn)
    rw [dist_eq_norm, norm_sub_rev]
    have h1 : ‖star y - e n * star y‖ ^ 2 ≤ (N + 1 : ℝ)⁻¹ := by
      refine (hnorm_le n hn0).trans ?_
      exact inv_anti₀ (by positivity) (by exact_mod_cast hn)
    have h2 : (N + 1 : ℝ)⁻¹ < ε ^ 2 := by simpa [one_div, sq] using hN
    nlinarith [norm_nonneg (star y - e n * star y)]
  exact hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall he_prod)

/-- Quotient norm on `D ⧸ I` for a closed two-sided ideal satisfies the C*-seminorm properties. -/
lemma ideal_quotient_norm_mul_le {D : Type*} [NonUnitalCStarAlgebra D]
    (I : Submodule ℂ D) (hideal : ∀ x : D, ∀ y ∈ I, x * y ∈ I ∧ y * x ∈ I) (x y : D) :
    ‖(Submodule.Quotient.mk (x * y) : D ⧸ I)‖ ≤
      ‖(Submodule.Quotient.mk x : D ⧸ I)‖ * ‖(Submodule.Quotient.mk y : D ⧸ I)‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ : ℝ := min 1 (ε / (‖(Submodule.Quotient.mk x : D ⧸ I)‖ +
    ‖(Submodule.Quotient.mk y : D ⧸ I)‖ + 2))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨x', hxq, hxnorm⟩ := Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk x : D ⧸ I) hδ
  obtain ⟨y', hyq, hynorm⟩ := Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk y : D ⧸ I) hδ
  have hxdiff : x - x' ∈ I := (Submodule.Quotient.eq I).mp hxq.symm
  have hydiff : y - y' ∈ I := (Submodule.Quotient.eq I).mp hyq.symm
  have hdiff : x * y - x' * y' ∈ I := by
    have hEq : x * y - x' * y' = x * (y - y') + (x - x') * y' := by noncomm_ring
    rw [hEq]
    exact I.add_mem (hideal x (y - y') hydiff).1 (hideal y' (x - x') hxdiff).2
  have hmk_eq : (Submodule.Quotient.mk (x * y) : D ⧸ I) = Submodule.Quotient.mk (x' * y') :=
    (Submodule.Quotient.eq I).mpr hdiff
  calc ‖(Submodule.Quotient.mk (x * y) : D ⧸ I)‖
      = ‖(Submodule.Quotient.mk (x' * y') : D ⧸ I)‖ := by rw [hmk_eq]
    _ ≤ ‖x' * y'‖ := Submodule.Quotient.norm_mk_le I (x' * y')
    _ ≤ ‖x'‖ * ‖y'‖ := norm_mul_le x' y'
    _ ≤ (‖(Submodule.Quotient.mk x : D ⧸ I)‖ + δ) *
          (‖(Submodule.Quotient.mk y : D ⧸ I)‖ + δ) := by
        gcongr
    _ = ‖(Submodule.Quotient.mk x : D ⧸ I)‖ * ‖(Submodule.Quotient.mk y : D ⧸ I)‖ +
          δ * (‖(Submodule.Quotient.mk x : D ⧸ I)‖ + ‖(Submodule.Quotient.mk y : D ⧸ I)‖ + δ) := by
        ring
    _ ≤ ‖(Submodule.Quotient.mk x : D ⧸ I)‖ * ‖(Submodule.Quotient.mk y : D ⧸ I)‖ + ε := by
        have hδ1 : δ ≤ 1 := min_le_left _ _
        have hδ2 : δ * (‖(Submodule.Quotient.mk x : D ⧸ I)‖ +
            ‖(Submodule.Quotient.mk y : D ⧸ I)‖ + 2) ≤ ε := by
          calc δ * (‖(Submodule.Quotient.mk x : D ⧸ I)‖ +
                ‖(Submodule.Quotient.mk y : D ⧸ I)‖ + 2)
              ≤ (ε / (‖(Submodule.Quotient.mk x : D ⧸ I)‖ +
                  ‖(Submodule.Quotient.mk y : D ⧸ I)‖ + 2)) *
                  (‖(Submodule.Quotient.mk x : D ⧸ I)‖ +
                    ‖(Submodule.Quotient.mk y : D ⧸ I)‖ + 2) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
            _ = ε := div_mul_cancel₀ ε (by positivity)
        have h1 : δ * (‖(Submodule.Quotient.mk x : D ⧸ I)‖ +
            ‖(Submodule.Quotient.mk y : D ⧸ I)‖ + δ) ≤
            δ * (‖(Submodule.Quotient.mk x : D ⧸ I)‖ +
              ‖(Submodule.Quotient.mk y : D ⧸ I)‖ + 2) := by
          gcongr
          linarith
        linarith

lemma ideal_quotient_norm_star {D : Type*} [NonUnitalCStarAlgebra D]
    (I : Submodule ℂ D) (hclosed : IsClosed (I : Set D))
    (hideal : ∀ x : D, ∀ y ∈ I, x * y ∈ I ∧ y * x ∈ I) (x : D) :
    ‖(Submodule.Quotient.mk (star x) : D ⧸ I)‖ = ‖(Submodule.Quotient.mk x : D ⧸ I)‖ := by
  have hle : ∀ a : D, ‖(Submodule.Quotient.mk (star a) : D ⧸ I)‖ ≤
      ‖(Submodule.Quotient.mk a : D ⧸ I)‖ := fun a => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨a', haq, hanorm⟩ :=
      Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk a : D ⧸ I) hε
    have hdiff : a - a' ∈ I := (Submodule.Quotient.eq I).mp haq.symm
    have hsdiff : star a - star a' ∈ I := by
      rw [← star_sub]
      exact ideal_star_mem I hclosed hideal hdiff
    have hmk_eq : (Submodule.Quotient.mk (star a) : D ⧸ I) = Submodule.Quotient.mk (star a') :=
      (Submodule.Quotient.eq I).mpr hsdiff
    calc ‖(Submodule.Quotient.mk (star a) : D ⧸ I)‖
        = ‖(Submodule.Quotient.mk (star a') : D ⧸ I)‖ := by rw [hmk_eq]
      _ ≤ ‖star a'‖ := Submodule.Quotient.norm_mk_le I (star a')
      _ = ‖a'‖ := norm_star a'
      _ ≤ ‖(Submodule.Quotient.mk a : D ⧸ I)‖ + ε := hanorm.le
  exact le_antisymm (hle x) (by simpa [star_star] using hle (star x))

lemma ideal_quotient_norm_star_mul_self {D : Type*} [NonUnitalCStarAlgebra D]
    (I : Submodule ℂ D) (hclosed : IsClosed (I : Set D))
    (hideal : ∀ x : D, ∀ y ∈ I, x * y ∈ I ∧ y * x ∈ I) (x : D) :
    ‖(Submodule.Quotient.mk x : D ⧸ I)‖ ^ 2 ≤
      ‖(Submodule.Quotient.mk (star x * x) : D ⧸ I)‖ := by
  let SI : NonUnitalStarSubalgebra ℂ D :=
    { carrier := (I : Set D)
      zero_mem' := I.zero_mem
      add_mem' := I.add_mem
      mul_mem' := fun {a b} _ hb => (hideal a b hb).1
      smul_mem' := fun c {a} ha => I.smul_mem c ha
      star_mem' := fun {a} ha => ideal_star_mem I hclosed hideal ha }
  haveI : IsClosed (SI : Set D) := hclosed
  letI := CStarAlgebra.spectralOrder SI
  haveI := CStarAlgebra.spectralOrderedRing SI
  letI := CStarAlgebra.spectralOrder D⁺¹
  haveI := CStarAlgebra.spectralOrderedRing D⁺¹
  have happrox := CStarAlgebra.increasingApproximateUnit SI
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨z, hz_eq, hznorm⟩ :=
    Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk (star x * x) : D ⧸ I) hε2
  have hzdiff : star x * x - z ∈ I := (Submodule.Quotient.eq I).mp hz_eq.symm
  let w : D := star x * x - z
  have hw_mem : w ∈ SI := hzdiff
  have hw_tend : Filter.Tendsto (fun e : SI => e * ⟨w, hw_mem⟩)
      (CStarAlgebra.approximateUnit SI) (nhds ⟨w, hw_mem⟩) :=
    happrox.tendsto_mul_right ⟨w, hw_mem⟩
  have hev_w : ∀ᶠ e : SI in CStarAlgebra.approximateUnit SI,
      ‖(e : D) * w - w‖ < ε / 2 := by
    have hball := (Metric.tendsto_nhds.mp hw_tend) (ε / 2) hε2
    refine hball.mono fun e he => ?_
    simpa [dist_eq_norm] using he
  haveI : Filter.NeBot (CStarAlgebra.approximateUnit SI) := happrox.neBot
  obtain ⟨e, he0, he1, hew⟩ :=
    (happrox.eventually_nonneg.and (happrox.eventually_norm.and hev_w)).exists
  let ιSI : SI →⋆ₙₐ[ℂ] D⁺¹ :=
    { toFun := fun s => ((s : D) : D⁺¹)
      map_zero' := by simp
      map_add' := fun a b => by simp
      map_mul' := fun a b => by simp [Unitization.inr_mul]
      map_smul' := fun c a => by simp
      map_star' := fun a => by simp [Unitization.inr_star] }
  have heD_nonneg : (0 : D⁺¹) ≤ ((e : D) : D⁺¹) :=
    OrderHomClass.mono ιSI he0
  have heD_norm : ‖((e : D) : D⁺¹)‖ ≤ 1 := by
    rw [Unitization.norm_inr]
    exact he1
  have hu0 : (0 : D⁺¹) ≤ 1 - ((e : D) : D⁺¹) := by
    rw [sub_nonneg]
    calc ((e : D) : D⁺¹) ≤ algebraMap ℝ D⁺¹ ‖((e : D) : D⁺¹)‖ :=
          heD_nonneg.isSelfAdjoint.le_algebraMap_norm_self
      _ ≤ algebraMap ℝ D⁺¹ 1 := by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
          exact smul_le_smul_of_nonneg_right heD_norm zero_le_one
      _ = 1 := map_one _
  have hu1 : ‖(1 : D⁺¹) - ((e : D) : D⁺¹)‖ ≤ 1 := by
    rw [CStarAlgebra.norm_le_one_iff_of_nonneg _ hu0]
    exact sub_le_self 1 heD_nonneg
  have hmk_eq : (Submodule.Quotient.mk x : D ⧸ I) =
      Submodule.Quotient.mk (x - x * (e : D)) := by
    refine (Submodule.Quotient.eq I).mpr ?_
    have hdiff : x - (x - x * (e : D)) = x * (e : D) := by abel
    rw [hdiff]
    exact (hideal x (e : D) e.2).1
  have hsq_eq : ‖x - x * (e : D)‖ ^ 2 =
      ‖((1 : D⁺¹) - ((e : D) : D⁺¹)) * ((star x * x : D) : D⁺¹) *
        ((1 : D⁺¹) - ((e : D) : D⁺¹))‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, ← Unitization.norm_inr (𝕜 := ℂ)]
    congr 1
    rw [Unitization.inr_mul, Unitization.inr_star, Unitization.inr_sub, Unitization.inr_mul]
    have hstar_e : star ((e : D) : D⁺¹) = ((e : D) : D⁺¹) := by
      rw [← Unitization.inr_star]
      exact congrArg Unitization.inr (congrArg Subtype.val he0.isSelfAdjoint.star_eq)
    simp only [star_sub, star_mul, Unitization.inr_mul, Unitization.inr_star, hstar_e]
    noncomm_ring
  have hsplit : ((1 : D⁺¹) - ((e : D) : D⁺¹)) * ((star x * x : D) : D⁺¹) *
        ((1 : D⁺¹) - ((e : D) : D⁺¹)) =
      ((1 : D⁺¹) - ((e : D) : D⁺¹)) * (z : D⁺¹) * ((1 : D⁺¹) - ((e : D) : D⁺¹)) +
        ((1 : D⁺¹) - ((e : D) : D⁺¹)) * (w : D⁺¹) * ((1 : D⁺¹) - ((e : D) : D⁺¹)) := by
    have hzw : ((star x * x : D) : D⁺¹) = (z : D⁺¹) + (w : D⁺¹) := by
      rw [← Unitization.inr_add]
      congr 1
      dsimp [w]
      abel
    rw [hzw, mul_add, add_mul]
  have hw_term : ‖((1 : D⁺¹) - ((e : D) : D⁺¹)) * (w : D⁺¹) *
      ((1 : D⁺¹) - ((e : D) : D⁺¹))‖ < ε / 2 := by
    have h1 : ((1 : D⁺¹) - ((e : D) : D⁺¹)) * (w : D⁺¹) = ((w - (e : D) * w : D) : D⁺¹) := by
      rw [sub_mul, one_mul, ← Unitization.inr_mul, ← Unitization.inr_sub]
    calc ‖((1 : D⁺¹) - ((e : D) : D⁺¹)) * (w : D⁺¹) * ((1 : D⁺¹) - ((e : D) : D⁺¹))‖
        ≤ ‖((1 : D⁺¹) - ((e : D) : D⁺¹)) * (w : D⁺¹)‖ * ‖(1 : D⁺¹) - ((e : D) : D⁺¹)‖ :=
          norm_mul_le _ _
      _ ≤ ‖((1 : D⁺¹) - ((e : D) : D⁺¹)) * (w : D⁺¹)‖ * 1 :=
          mul_le_mul_of_nonneg_left hu1 (norm_nonneg _)
      _ = ‖w - (e : D) * w‖ := by rw [mul_one, h1, Unitization.norm_inr]
      _ = ‖(e : D) * w - w‖ := norm_sub_rev _ _
      _ < ε / 2 := hew
  calc ‖(Submodule.Quotient.mk x : D ⧸ I)‖ ^ 2
      = ‖(Submodule.Quotient.mk (x - x * (e : D)) : D ⧸ I)‖ ^ 2 := by rw [hmk_eq]
    _ ≤ ‖x - x * (e : D)‖ ^ 2 := by
        gcongr
        exact Submodule.Quotient.norm_mk_le I _
    _ = ‖((1 : D⁺¹) - ((e : D) : D⁺¹)) * ((star x * x : D) : D⁺¹) *
          ((1 : D⁺¹) - ((e : D) : D⁺¹))‖ := hsq_eq
    _ ≤ ‖((1 : D⁺¹) - ((e : D) : D⁺¹)) * (z : D⁺¹) * ((1 : D⁺¹) - ((e : D) : D⁺¹))‖ +
          ‖((1 : D⁺¹) - ((e : D) : D⁺¹)) * (w : D⁺¹) * ((1 : D⁺¹) - ((e : D) : D⁺¹))‖ := by
        rw [hsplit]
        exact norm_add_le _ _
    _ ≤ ‖(1 : D⁺¹) - ((e : D) : D⁺¹)‖ * ‖(z : D⁺¹)‖ * ‖(1 : D⁺¹) - ((e : D) : D⁺¹)‖ +
          ‖((1 : D⁺¹) - ((e : D) : D⁺¹)) * (w : D⁺¹) * ((1 : D⁺¹) - ((e : D) : D⁺¹))‖ := by
        gcongr
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖z‖ * 1 + ε / 2 := by
        rw [Unitization.norm_inr]
        gcongr
    _ = ‖z‖ + ε / 2 := by ring
    _ ≤ (‖(Submodule.Quotient.mk (star x * x) : D ⧸ I)‖ + ε / 2) + ε / 2 := by gcongr
    _ = ‖(Submodule.Quotient.mk (star x * x) : D ⧸ I)‖ + ε := by ring

/-- Every nonzero closed two-sided ideal of `MinTensor A B` contains a nonzero elementary
tensor, deduced from Takesaki's theorem (Part 1). -/
lemma part2_of_takesaki
    (htak : ∀ {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
      (N : Seminorm ℂ (A ⊗[ℂ] B)),
      IsCStarSeminorm N →
      (∀ a : A, ∀ b : B, a ≠ 0 → b ≠ 0 → 0 < N (a ⊗ₜ[ℂ] b)) →
      ∀ u : A ⊗[ℂ] B, minSeminorm u ≤ N u)
    {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (I : Submodule ℂ (MinTensor A B)) (hclosed : IsClosed (I : Set (MinTensor A B)))
    (hideal : ∀ x : MinTensor A B, ∀ y ∈ I, x * y ∈ I ∧ y * x ∈ I)
    (hne : I ≠ ⊥) :
    ∃ (a : A) (b : B), a ≠ 0 ∧ b ≠ 0 ∧ toMinTensor (a ⊗ₜ[ℂ] b) ∈ I := by
  by_contra hnone
  push Not at hnone
  let q : MinTensor A B →L[ℂ] (MinTensor A B ⧸ I) :=
    I.mkQ.mkContinuous 1 fun y => by
      rw [one_mul]
      exact Submodule.Quotient.norm_mk_le I y
  let N : Seminorm ℂ (A ⊗[ℂ] B) :=
    { toFun := fun u => ‖q (toMinTensor u)‖
      map_zero' := by simp
      add_le' := fun x y => by
        simpa [map_add] using norm_add_le (q (toMinTensor x)) (q (toMinTensor y))
      neg' := fun x => by
        simpa [map_neg] using norm_neg (q (toMinTensor x))
      smul' := fun c x => by
        simpa [map_smul] using norm_smul c (q (toMinTensor x)) }
  have hN : IsCStarSeminorm N :=
    { mul_le := fun x y => by
        change ‖(Submodule.Quotient.mk (toMinTensor (x * y)) : MinTensor A B ⧸ I)‖ ≤
          ‖(Submodule.Quotient.mk (toMinTensor x) : MinTensor A B ⧸ I)‖ *
            ‖(Submodule.Quotient.mk (toMinTensor y) : MinTensor A B ⧸ I)‖
        rw [map_mul]
        exact ideal_quotient_norm_mul_le I hideal (toMinTensor x) (toMinTensor y)
      star_eq := fun x => by
        change ‖(Submodule.Quotient.mk (toMinTensor (star x)) : MinTensor A B ⧸ I)‖ =
          ‖(Submodule.Quotient.mk (toMinTensor x) : MinTensor A B ⧸ I)‖
        rw [map_star]
        exact ideal_quotient_norm_star I hclosed hideal (toMinTensor x)
      star_mul_self := fun x => by
        change ‖(Submodule.Quotient.mk (toMinTensor (star x * x)) : MinTensor A B ⧸ I)‖ =
          ‖(Submodule.Quotient.mk (toMinTensor x) : MinTensor A B ⧸ I)‖ ^ 2
        rw [map_mul, map_star]
        refine le_antisymm ?_ (ideal_quotient_norm_star_mul_self I hclosed hideal (toMinTensor x))
        calc ‖(Submodule.Quotient.mk (star (toMinTensor x) * toMinTensor x) :
              MinTensor A B ⧸ I)‖
            ≤ ‖(Submodule.Quotient.mk (star (toMinTensor x)) : MinTensor A B ⧸ I)‖ *
                ‖(Submodule.Quotient.mk (toMinTensor x) : MinTensor A B ⧸ I)‖ :=
              ideal_quotient_norm_mul_le I hideal _ _
          _ = ‖(Submodule.Quotient.mk (toMinTensor x) : MinTensor A B ⧸ I)‖ ^ 2 := by
              rw [ideal_quotient_norm_star I hclosed hideal, sq] }
  have hpos : ∀ a : A, ∀ b : B, a ≠ 0 → b ≠ 0 → 0 < N (a ⊗ₜ[ℂ] b) := fun a b ha hb => by
    have hnotin : toMinTensor (a ⊗ₜ[ℂ] b) ∉ I := hnone a b ha hb
    have hne0 : ‖(Submodule.Quotient.mk (toMinTensor (a ⊗ₜ[ℂ] b)) : MinTensor A B ⧸ I)‖ ≠ 0 := by
      intro h0
      have hmem : toMinTensor (a ⊗ₜ[ℂ] b) ∈ I := by
        haveI : IsClosed (I.toAddSubgroup : Set (MinTensor A B)) := hclosed
        have := QuotientAddGroup.norm_mk_eq_zero (S := I.toAddSubgroup)
          (m := toMinTensor (a ⊗ₜ[ℂ] b))
        exact this.mp h0
      exact hnotin hmem
    change 0 < ‖(Submodule.Quotient.mk (toMinTensor (a ⊗ₜ[ℂ] b)) : MinTensor A B ⧸ I)‖
    exact (norm_nonneg _).lt_of_ne' hne0
  have hmin_le := htak N hN hpos
  have hnorm_toMin : ∀ u : A ⊗[ℂ] B, ‖toMinTensor u‖ = minSeminorm u := fun u => by
    let u' : MinSeminormed A B := u
    change ‖((SeparationQuotient.mk u' : MinPreTensor A B) : MinTensor A B)‖ = minSeminorm u
    rw [Completion.norm_coe, SeparationQuotient.norm_mk]
    rfl
  have hdense_range : DenseRange (toMinTensor (A := A) (B := B)) := by
    have hpre : DenseRange (fun u : MinSeminormed A B =>
        (SeparationQuotient.mk u : MinPreTensor A B)) :=
      SeparationQuotient.surjective_mk.denseRange
    exact (Completion.denseRange_coe (α := MinPreTensor A B)).comp hpre
      (Completion.continuous_coe _)
  have hall : ∀ y : MinTensor A B, ‖y‖ ≤ ‖q y‖ := fun y => by
    refine hdense_range.induction_on y (p := fun y => ‖y‖ ≤ ‖q y‖) ?_ fun u => ?_
    · exact isClosed_le continuous_norm (continuous_norm.comp q.continuous)
    · rw [hnorm_toMin u]
      exact hmin_le u
  obtain ⟨y, hyI, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hqy0 : q y = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hyI
  have hy_le := hall y
  rw [hqy0, norm_zero] at hy_le
  exact hy0 (norm_eq_zero.mp (le_antisymm hy_le (norm_nonneg _)))

end ClosedIdeals

end OMA.S_mo_447358.Proof

theorem OMA.solution : type_of% @OMA.S_mo_447358.main := by
  refine ⟨fun {A B} _ _ N hN hpos u => ?_,
    OMA.S_mo_447358.Proof.part2_of_takesaki OMA.S_mo_447358.Proof.takesaki_min_le⟩
  have hle := OMA.S_mo_447358.Proof.takesaki_min_le N hN hpos u
  refine ⟨hle, fun h0 => ?_⟩
  rw [h0] at hle
  exact OMA.S_mo_447358.Proof.eq_zero_of_minSeminorm_eq_zero
    (le_antisymm hle (OMA.S_mo_447358.MinSeminormed.minSeminorm_nonneg u))
