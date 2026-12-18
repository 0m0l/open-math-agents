-- Credit: @longvvy
import OMAReductions.R_mo_223592_R1

open OMA.S_mo_223592
open OMA.R_mo_223592_R1
open scoped InnerProductSpace

namespace OMA.Proof_mo_223592_R1_H1

private noncomputable def leftActionBidual {A : Type} [CStarAlgebra A]
    (Φ : Bidual A) : StrongDual ℂ A →L[ℂ] StrongDual ℂ A :=
  (ContinuousLinearMap.compL ℂ A (StrongDual ℂ A) ℂ Φ).comp
    (((ContinuousLinearMap.compL ℂ A (A →L[ℂ] A) (StrongDual ℂ A)).flip
      (ContinuousLinearMap.mul ℂ A).flip).comp
      (ContinuousLinearMap.compL ℂ A A ℂ))

private lemma leftActionBidual_apply {A : Type} [CStarAlgebra A]
    (Φ : Bidual A) (f : StrongDual ℂ A) (b : A) :
    leftActionBidual Φ f b = Φ (f.comp ((ContinuousLinearMap.mul ℂ A).flip b)) :=
  rfl

private def IsPos {A : Type} [CStarAlgebra A] (φ : StrongDual ℂ A) : Prop :=
  letI := CStarAlgebra.spectralOrder A
  ∀ x : A, 0 ≤ x → (φ x).im = 0 ∧ 0 ≤ (φ x).re

private noncomputable def rePart {A : Type} [CStarAlgebra A] (a : A) : selfAdjoint A :=
  ⟨((2 : ℂ)⁻¹) • (a + star a), by
    rw [selfAdjoint.mem_iff, star_smul, star_add, star_star, add_comm]
    congr 1
    simp⟩

private noncomputable def imPart {A : Type} [CStarAlgebra A] (a : A) : selfAdjoint A :=
  ⟨(-(Complex.I / 2)) • (a - star a), by
    rw [selfAdjoint.mem_iff, star_smul, star_sub, star_star]
    have h1 : star (-(Complex.I / 2)) = Complex.I / 2 := by simp; ring
    rw [h1, ← neg_sub a (star a), smul_neg, ← neg_smul]⟩

private lemma rePart_add_I_smul_imPart {A : Type} [CStarAlgebra A] (a : A) :
    (rePart a : A) + Complex.I • (imPart a : A) = a := by
  change ((2 : ℂ)⁻¹) • (a + star a) + Complex.I • ((-(Complex.I / 2)) • (a - star a)) = a
  rw [smul_smul]
  have hI : Complex.I * -(Complex.I / 2) = (2 : ℂ)⁻¹ := by
    have : Complex.I * Complex.I = -1 := Complex.I_mul_I
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hI, ← smul_add]
  have hadd : (a + star a) + (a - star a) = (2 : ℂ) • a := by
    rw [two_smul]
    abel
  rw [hadd, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

private lemma rePart_add {A : Type} [CStarAlgebra A] (a b : A) :
    rePart (a + b) = rePart a + rePart b := by
  ext
  change ((2 : ℂ)⁻¹) • ((a + b) + star (a + b)) =
    ((2 : ℂ)⁻¹) • (a + star a) + ((2 : ℂ)⁻¹) • (b + star b)
  rw [star_add, ← smul_add]
  congr 1
  abel

private lemma imPart_add {A : Type} [CStarAlgebra A] (a b : A) :
    imPart (a + b) = imPart a + imPart b := by
  ext
  change (-(Complex.I / 2)) • ((a + b) - star (a + b)) =
    (-(Complex.I / 2)) • (a - star a) + (-(Complex.I / 2)) • (b - star b)
  rw [star_add, ← smul_add]
  congr 1
  abel

private lemma coe_real_smul {A : Type} [CStarAlgebra A] (r : ℝ) (a : A) :
    (r : ℂ) • a = r • a := by
  rw [← mul_one (r : ℂ), ← Complex.real_smul, smul_assoc, one_smul]

private lemma rePart_real_smul {A : Type} [CStarAlgebra A] (r : ℝ) (a : A) :
    rePart ((r : ℂ) • a) = r • rePart a := by
  ext
  change ((2 : ℂ)⁻¹) • ((r : ℂ) • a + star ((r : ℂ) • a)) = r • (((2 : ℂ)⁻¹) • (a + star a))
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, ← smul_add, smul_comm, coe_real_smul]

private lemma imPart_real_smul {A : Type} [CStarAlgebra A] (r : ℝ) (a : A) :
    imPart ((r : ℂ) • a) = r • imPart a := by
  ext
  change (-(Complex.I / 2)) • ((r : ℂ) • a - star ((r : ℂ) • a)) =
    r • ((-(Complex.I / 2)) • (a - star a))
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, ← smul_sub, smul_comm, coe_real_smul]

private lemma rePart_I_smul {A : Type} [CStarAlgebra A] (a : A) :
    rePart (Complex.I • a) = -imPart a := by
  ext
  change ((2 : ℂ)⁻¹) • (Complex.I • a + star (Complex.I • a)) =
    -((-(Complex.I / 2)) • (a - star a))
  rw [star_smul, Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg, ← smul_sub,
    smul_smul, ← neg_smul, neg_neg]
  congr 1
  ring

private lemma imPart_I_smul {A : Type} [CStarAlgebra A] (a : A) :
    imPart (Complex.I • a) = rePart a := by
  ext
  change (-(Complex.I / 2)) • (Complex.I • a - star (Complex.I • a)) =
    ((2 : ℂ)⁻¹) • (a + star a)
  rw [star_smul, Complex.star_def, Complex.conj_I]
  have hinner : Complex.I • a - (-Complex.I) • star a = Complex.I • (a + star a) := by
    rw [neg_smul, sub_neg_eq_add, smul_add]
  rw [hinner, smul_smul]
  congr 1
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma rePart_selfAdjoint {A : Type} [CStarAlgebra A] (x : selfAdjoint A) :
    rePart (x : A) = x := by
  ext
  change ((2 : ℂ)⁻¹) • ((x : A) + star (x : A)) = (x : A)
  rw [x.2.star_eq, ← two_smul ℂ (x : A), smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
    one_smul]

private lemma imPart_selfAdjoint {A : Type} [CStarAlgebra A] (x : selfAdjoint A) :
    imPart (x : A) = 0 := by
  ext
  change (-(Complex.I / 2)) • ((x : A) - star (x : A)) = 0
  rw [x.2.star_eq, sub_self, smul_zero]

private lemma norm_rePart_le {A : Type} [CStarAlgebra A] (a : A) :
    ‖(rePart a : A)‖ ≤ ‖a‖ := by
  change ‖((2 : ℂ)⁻¹) • (a + star a)‖ ≤ ‖a‖
  rw [norm_smul, norm_inv, Complex.norm_ofNat]
  have h1 : ‖a + star a‖ ≤ ‖a‖ + ‖star a‖ := norm_add_le a (star a)
  rw [norm_star] at h1
  linarith

private lemma norm_imPart_le {A : Type} [CStarAlgebra A] (a : A) :
    ‖(imPart a : A)‖ ≤ ‖a‖ := by
  change ‖(-(Complex.I / 2)) • (a - star a)‖ ≤ ‖a‖
  rw [norm_smul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
  have h1 : ‖a - star a‖ ≤ ‖a‖ + ‖star a‖ := norm_sub_le a (star a)
  rw [norm_star] at h1
  linarith

private lemma norm_algebraMap_real_le {A : Type} [CStarAlgebra A] (r : ℝ) :
    ‖algebraMap ℝ A r‖ ≤ |r| := by
  rw [Algebra.algebraMap_eq_smul_one, norm_smul, Real.norm_eq_abs]
  have h1 : ‖(1 : A)‖ ≤ 1 := by
    by_cases h : (1 : A) = 0
    · rw [h, norm_zero]; norm_num
    · have : Nontrivial A := ⟨⟨1, 0, h⟩⟩
      rw [norm_one]
  exact mul_le_of_le_one_right (abs_nonneg r) h1

private lemma isSelfAdjoint_algebraMap_real {A : Type} [CStarAlgebra A] (r : ℝ) :
    IsSelfAdjoint (algebraMap ℝ A r) := by
  rw [IsSelfAdjoint, Algebra.algebraMap_eq_smul_one, star_smul, star_trivial, star_one]

private lemma algebraMap_real_nonneg {A : Type} [CStarAlgebra A] {r : ℝ} (hr : 0 ≤ r) :
    let _ := CStarAlgebra.spectralOrder A
    (0 : A) ≤ algebraMap ℝ A r := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have hsq : r = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt hr).symm
  rw [hsq, map_mul]
  have hsa : IsSelfAdjoint (algebraMap ℝ A (Real.sqrt r)) :=
    isSelfAdjoint_algebraMap_real (Real.sqrt r)
  have hmul : star (algebraMap ℝ A (Real.sqrt r)) * algebraMap ℝ A (Real.sqrt r) =
      algebraMap ℝ A (Real.sqrt r) * algebraMap ℝ A (Real.sqrt r) := by
    rw [hsa.star_eq]
  rw [← hmul]
  exact star_mul_self_nonneg _

private lemma selfAdjoint_im_zero_of_isPos {A : Type} [CStarAlgebra A]
    {φ : StrongDual ℂ A} (hφ : IsPos φ) (x : selfAdjoint A) :
    (φ (x : A)).im = 0 := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  set y : A := algebraMap ℝ A ‖(x : A)‖
  have hy0 : (0 : A) ≤ y := algebraMap_real_nonneg (norm_nonneg _)
  have hxy : (x : A) ≤ y := IsSelfAdjoint.le_algebraMap_norm_self x.2
  have hsub0 : (0 : A) ≤ y - (x : A) := sub_nonneg.mpr hxy
  have h1 := (hφ y hy0).1
  have h2 := (hφ (y - (x : A)) hsub0).1
  rw [map_sub, Complex.sub_im, h1, zero_sub, neg_eq_zero] at h2
  exact h2

private lemma isPos_map_star {A : Type} [CStarAlgebra A]
    {φ : StrongDual ℂ A} (hφ : IsPos φ) (a : A) :
    φ (star a) = starRingEnd ℂ (φ a) := by
  have ha := rePart_add_I_smul_imPart a
  have hstar : star a = (rePart a : A) - Complex.I • (imPart a : A) := by
    conv_lhs => rw [← ha]
    rw [star_add, (rePart a).2.star_eq, star_smul, Complex.star_def, Complex.conj_I,
      (imPart a).2.star_eq, neg_smul, ← sub_eq_add_neg]
  have hre : (φ (rePart a : A)).im = 0 := selfAdjoint_im_zero_of_isPos hφ (rePart a)
  have him : (φ (imPart a : A)).im = 0 := selfAdjoint_im_zero_of_isPos hφ (imPart a)
  rw [hstar]
  conv_rhs => rw [← ha]
  simp only [map_sub, map_add, map_smul, smul_eq_mul]
  apply Complex.ext
  · simp [him]
  · simp [hre, him]

private lemma herm_decomp_pos {A : Type} [CStarAlgebra A]
    (h : StrongDual ℂ A) (h_symm : ∀ a : A, h (star a) = starRingEnd ℂ (h a)) :
    ∃ φ₁ φ₂ : StrongDual ℂ A, IsPos φ₁ ∧ IsPos φ₂ ∧ h = φ₁ - φ₂ := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have h_im_zero : ∀ x : selfAdjoint A, (h (x : A)).im = 0 := by
    intro x
    have hs := h_symm (x : A)
    rw [x.2.star_eq] at hs
    have him := congr_arg Complex.im hs
    simp only [Complex.conj_im] at him
    linarith
  let hR : selfAdjoint A →ₗ[ℝ] ℝ :=
    { toFun := fun x => (h (x : A)).re
      map_add' := fun x y => by
        change (h ((x : A) + (y : A))).re = (h (x : A)).re + (h (y : A)).re
        rw [map_add, Complex.add_re]
      map_smul' := fun r x => by
        change (h (r • (x : A))).re = r * (h (x : A)).re
        rw [← coe_real_smul, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero] }
  have hhR_le : ∀ x : selfAdjoint A, hR x ≤ ‖h‖ * ‖(x : A)‖ := by
    intro x
    calc hR x = (h (x : A)).re := rfl
      _ ≤ ‖h (x : A)‖ := Complex.re_le_norm _
      _ ≤ ‖h‖ * ‖(x : A)‖ := h.le_opNorm _
  let S : selfAdjoint A → Set ℝ := fun x =>
    { r : ℝ | ∃ y c : selfAdjoint A,
        (0 : A) ≤ (y : A) ∧ (0 : A) ≤ (c : A) ∧ (x : A) + (c : A) ≤ (y : A) ∧
        r = ‖h‖ * ‖(y : A)‖ - hR c }
  have hS_upper : ∀ x : selfAdjoint A, ∃ r ∈ S x, r ≤ ‖h‖ * ‖(x : A)‖ := by
    intro x
    let y : selfAdjoint A := ⟨algebraMap ℝ A ‖(x : A)‖, isSelfAdjoint_algebraMap_real _⟩
    refine ⟨‖h‖ * ‖(y : A)‖ - hR 0, ⟨y, 0, algebraMap_real_nonneg (norm_nonneg _), le_rfl, ?_, rfl⟩, ?_⟩
    · simp only [ZeroMemClass.coe_zero, add_zero]
      exact IsSelfAdjoint.le_algebraMap_norm_self x.2
    · rw [map_zero, sub_zero]
      have hy : ‖(y : A)‖ ≤ ‖(x : A)‖ := by
        simpa [y, abs_of_nonneg (norm_nonneg (x : A))] using norm_algebraMap_real_le (A := A) ‖(x : A)‖
      exact mul_le_mul_of_nonneg_left hy (norm_nonneg h)
  have hS_nonempty : ∀ x : selfAdjoint A, (S x).Nonempty := fun x => by
    obtain ⟨r, hr, _⟩ := hS_upper x
    exact ⟨r, hr⟩
  have hS_lower : ∀ x : selfAdjoint A, ∀ r ∈ S x, -‖h‖ * ‖(x : A)‖ ≤ r := by
    intro x r hr
    rcases hr with ⟨y, c, hy0, hc0, hxc, rfl⟩
    have hnx : -(x : A) ≤ algebraMap ℝ A ‖(x : A)‖ := by
      have h1 : (-x : selfAdjoint A).1 ≤ algebraMap ℝ A ‖(-x : selfAdjoint A).1‖ :=
        IsSelfAdjoint.le_algebraMap_norm_self (-x).2
      simpa [norm_neg] using h1
    have hc_le : (c : A) ≤ (y : A) + algebraMap ℝ A ‖(x : A)‖ := by
      have h1 : (c : A) = ((x : A) + (c : A)) + (-(x : A)) := by abel
      rw [h1]
      exact add_le_add hxc hnx
    have hnorm_c : ‖(c : A)‖ ≤ ‖(y : A)‖ + ‖(x : A)‖ := by
      calc ‖(c : A)‖ ≤ ‖(y : A) + algebraMap ℝ A ‖(x : A)‖‖ :=
            CStarAlgebra.norm_le_norm_of_nonneg_of_le hc0 hc_le
        _ ≤ ‖(y : A)‖ + ‖algebraMap ℝ A ‖(x : A)‖‖ := norm_add_le _ _
        _ ≤ ‖(y : A)‖ + ‖(x : A)‖ := by
            have := norm_algebraMap_real_le (A := A) ‖(x : A)‖
            rw [abs_of_nonneg (norm_nonneg _)] at this
            linarith
    have hrc : hR c ≤ ‖h‖ * (‖(y : A)‖ + ‖(x : A)‖) := by
      calc hR c ≤ ‖h‖ * ‖(c : A)‖ := hhR_le c
        _ ≤ ‖h‖ * (‖(y : A)‖ + ‖(x : A)‖) :=
            mul_le_mul_of_nonneg_left hnorm_c (norm_nonneg h)
    linarith
  have hS_bdd : ∀ x : selfAdjoint A, BddBelow (S x) := fun x =>
    ⟨-‖h‖ * ‖(x : A)‖, hS_lower x⟩
  let q : selfAdjoint A → ℝ := fun x => sInf (S x)
  have hq_le_norm : ∀ x : selfAdjoint A, q x ≤ ‖h‖ * ‖(x : A)‖ := by
    intro x
    obtain ⟨r, hr, hle⟩ := hS_upper x
    exact le_trans (csInf_le (hS_bdd x) hr) hle
  have hq_pos_hom : ∀ (t : ℝ), 0 < t → ∀ x : selfAdjoint A, q (t • x) = t * q x := by
    intro t ht x
    have hle1 : q (t • x) ≤ t * q x := by
      rw [← div_le_iff₀' ht]
      apply le_csInf (hS_nonempty x)
      rintro r ⟨y, c, hy0, hc0, hxc, rfl⟩
      rw [div_le_iff₀' ht]
      have hty0 : (0 : A) ≤ (t • y : selfAdjoint A) := by
        change (0 : A) ≤ t • (y : A)
        rw [← smul_zero t]
        exact smul_le_smul_of_nonneg_left hy0 ht.le
      have htc0 : (0 : A) ≤ (t • c : selfAdjoint A) := by
        change (0 : A) ≤ t • (c : A)
        rw [← smul_zero t]
        exact smul_le_smul_of_nonneg_left hc0 ht.le
      have htxc : ((t • x : selfAdjoint A) : A) + (t • c : selfAdjoint A) ≤ (t • y : selfAdjoint A) := by
        change t • (x : A) + t • (c : A) ≤ t • (y : A)
        rw [← smul_add]
        exact smul_le_smul_of_nonneg_left hxc ht.le
      have hmem : t * (‖h‖ * ‖(y : A)‖ - hR c) ∈ S (t • x) := by
        refine ⟨t • y, t • c, hty0, htc0, htxc, ?_⟩
        change t * (‖h‖ * ‖(y : A)‖ - hR c) = ‖h‖ * ‖t • (y : A)‖ - hR (t • c)
        rw [norm_smul, Real.norm_of_nonneg ht.le, map_smul, smul_eq_mul]
        ring
      exact csInf_le (hS_bdd (t • x)) hmem
    have hle2 : t * q x ≤ q (t • x) := by
      have htinv : 0 < t⁻¹ := inv_pos.mpr ht
      have h1 : q (t⁻¹ • (t • x)) ≤ t⁻¹ * q (t • x) := by
        rw [← div_le_iff₀' htinv]
        apply le_csInf (hS_nonempty (t • x))
        rintro r ⟨y, c, hy0, hc0, hxc, rfl⟩
        rw [div_le_iff₀' htinv]
        have hty0 : (0 : A) ≤ (t⁻¹ • y : selfAdjoint A) := by
          change (0 : A) ≤ t⁻¹ • (y : A)
          rw [← smul_zero t⁻¹]
          exact smul_le_smul_of_nonneg_left hy0 htinv.le
        have htc0 : (0 : A) ≤ (t⁻¹ • c : selfAdjoint A) := by
          change (0 : A) ≤ t⁻¹ • (c : A)
          rw [← smul_zero t⁻¹]
          exact smul_le_smul_of_nonneg_left hc0 htinv.le
        have htxc : ((t⁻¹ • (t • x) : selfAdjoint A) : A) + (t⁻¹ • c : selfAdjoint A) ≤
            (t⁻¹ • y : selfAdjoint A) := by
          change t⁻¹ • ((t • x : selfAdjoint A) : A) + t⁻¹ • (c : A) ≤ t⁻¹ • (y : A)
          rw [← smul_add]
          exact smul_le_smul_of_nonneg_left hxc htinv.le
        have hmem : t⁻¹ * (‖h‖ * ‖(y : A)‖ - hR c) ∈ S (t⁻¹ • (t • x)) := by
          refine ⟨t⁻¹ • y, t⁻¹ • c, hty0, htc0, htxc, ?_⟩
          change t⁻¹ * (‖h‖ * ‖(y : A)‖ - hR c) = ‖h‖ * ‖t⁻¹ • (y : A)‖ - hR (t⁻¹ • c)
          rw [norm_smul, Real.norm_of_nonneg htinv.le, map_smul, smul_eq_mul]
          ring
        exact csInf_le (hS_bdd (t⁻¹ • (t • x))) hmem
      rw [inv_smul_smul₀ ht.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 ht.le
      rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h2
      exact h2
    exact le_antisymm hle1 hle2
  have hq_add : ∀ x₁ x₂ : selfAdjoint A, q (x₁ + x₂) ≤ q x₁ + q x₂ := by
    intro x₁ x₂
    have hstep1 : ∀ r₁ ∈ S x₁, q (x₁ + x₂) - r₁ ≤ q x₂ := by
      rintro r₁ ⟨y₁, c₁, hy₁, hc₁, hxc₁, rfl⟩
      apply le_csInf (hS_nonempty x₂)
      rintro r₂ ⟨y₂, c₂, hy₂, hc₂, hxc₂, rfl⟩
      rw [sub_le_iff_le_add]
      have hmem : ‖h‖ * ‖((y₁ + y₂ : selfAdjoint A) : A)‖ - hR (c₁ + c₂) ∈ S (x₁ + x₂) := by
        refine ⟨y₁ + y₂, c₁ + c₂, add_nonneg hy₁ hy₂, add_nonneg hc₁ hc₂, ?_, rfl⟩
        change ((x₁ : A) + (x₂ : A)) + ((c₁ : A) + (c₂ : A)) ≤ (y₁ : A) + (y₂ : A)
        have : ((x₁ : A) + (x₂ : A)) + ((c₁ : A) + (c₂ : A)) =
            ((x₁ : A) + (c₁ : A)) + ((x₂ : A) + (c₂ : A)) := by abel
        rw [this]
        exact add_le_add hxc₁ hxc₂
      have htri : ‖h‖ * ‖((y₁ + y₂ : selfAdjoint A) : A)‖ - hR (c₁ + c₂) ≤
          (‖h‖ * ‖(y₂ : A)‖ - hR c₂) + (‖h‖ * ‖(y₁ : A)‖ - hR c₁) := by
        change ‖h‖ * ‖(y₁ : A) + (y₂ : A)‖ - hR (c₁ + c₂) ≤ _
        rw [map_add]
        have hn : ‖(y₁ : A) + (y₂ : A)‖ ≤ ‖(y₁ : A)‖ + ‖(y₂ : A)‖ := norm_add_le _ _
        have hm := mul_le_mul_of_nonneg_left hn (norm_nonneg h)
        linarith
      exact le_trans (csInf_le (hS_bdd (x₁ + x₂)) hmem) htri
    have hstep2 : q (x₁ + x₂) - q x₂ ≤ q x₁ := by
      apply le_csInf (hS_nonempty x₁)
      intro r₁ hr₁
      have := hstep1 r₁ hr₁
      linarith
    linarith
  have hq0 : 0 ≤ q 0 := by
    apply le_csInf (hS_nonempty 0)
    intro r hr
    have hlow := hS_lower 0 r hr
    simpa using hlow
  let f₀ : selfAdjoint A →ₗ.[ℝ] ℝ := ⟨⊥, 0⟩
  obtain ⟨φR, _, hφR_le⟩ :=
    exists_extension_of_le_sublinear f₀ q hq_pos_hom hq_add (by
      intro ⟨x, hx⟩
      rw [Submodule.mem_bot] at hx
      subst hx
      simpa [f₀] using hq0)
  have hφR_abs : ∀ x : selfAdjoint A, |φR x| ≤ ‖h‖ * ‖(x : A)‖ := by
    intro x
    rw [abs_le]
    constructor
    · have h1 := hφR_le (-x)
      rw [map_neg] at h1
      have h2 := hq_le_norm (-x)
      have h3 : ‖((-x : selfAdjoint A) : A)‖ = ‖(x : A)‖ := norm_neg _
      rw [h3] at h2
      linarith
    · exact le_trans (hφR_le x) (hq_le_norm x)
  have hφR_nonneg : ∀ c : selfAdjoint A, (0 : A) ≤ (c : A) → 0 ≤ φR c := by
    intro c hc
    have hmem : (0 : ℝ) ∈ S (-c) := by
      refine ⟨0, 0, le_rfl, le_rfl, ?_, ?_⟩
      · change -(c : A) + 0 ≤ 0
        rw [add_zero]
        exact neg_nonpos.mpr hc
      · simp
    have h1 := le_trans (hφR_le (-c)) (csInf_le (hS_bdd (-c)) hmem)
    rw [map_neg] at h1
    linarith
  have hφR_ge_hR : ∀ c : selfAdjoint A, (0 : A) ≤ (c : A) → hR c ≤ φR c := by
    intro c hc
    have hmem : -hR c ∈ S (-c) := by
      refine ⟨0, c, le_rfl, hc, ?_, ?_⟩
      · change -(c : A) + (c : A) ≤ 0
        rw [neg_add_cancel]
      · simp
    have h1 := le_trans (hφR_le (-c)) (csInf_le (hS_bdd (-c)) hmem)
    rw [map_neg] at h1
    linarith
  let φ_lin : A →ₗ[ℂ] ℂ :=
    { toFun := fun a => ⟨φR (rePart a), φR (imPart a)⟩
      map_add' := fun a b => by
        apply Complex.ext <;> simp [rePart_add, imPart_add]
      map_smul' := fun c a => by
        have hca : c • a = (c.re : ℂ) • a + (c.im : ℂ) • (Complex.I • a) := by
          rw [smul_smul, ← add_smul]
          congr 1
          apply Complex.ext <;> simp
        rw [hca]
        apply Complex.ext
        · change φR (rePart ((c.re : ℂ) • a + (c.im : ℂ) • (Complex.I • a))) =
            (c * ⟨φR (rePart a), φR (imPart a)⟩).re
          rw [rePart_add, rePart_real_smul, rePart_real_smul, rePart_I_smul,
            map_add, map_smul, map_smul, map_neg, smul_eq_mul, smul_eq_mul]
          simp [Complex.mul_re]
          ring
        · change φR (imPart ((c.re : ℂ) • a + (c.im : ℂ) • (Complex.I • a))) =
            (c * ⟨φR (rePart a), φR (imPart a)⟩).im
          rw [imPart_add, imPart_real_smul, imPart_real_smul, imPart_I_smul,
            map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          simp [Complex.mul_im] }
  let φ₁ : StrongDual ℂ A :=
    φ_lin.mkContinuous (2 * ‖h‖) (fun a => by
      have hre : |φR (rePart a)| ≤ ‖h‖ * ‖a‖ :=
        le_trans (hφR_abs (rePart a))
          (mul_le_mul_of_nonneg_left (norm_rePart_le a) (norm_nonneg h))
      have him : |φR (imPart a)| ≤ ‖h‖ * ‖a‖ :=
        le_trans (hφR_abs (imPart a))
          (mul_le_mul_of_nonneg_left (norm_imPart_le a) (norm_nonneg h))
      have hnorm : ‖φ_lin a‖ ≤ |(φ_lin a).re| + |(φ_lin a).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      change ‖φ_lin a‖ ≤ 2 * ‖h‖ * ‖a‖
      have : |(φ_lin a).re| = |φR (rePart a)| := rfl
      have : |(φ_lin a).im| = |φR (imPart a)| := rfl
      linarith)
  have hφ₁_sa : ∀ x : selfAdjoint A, (φ₁ (x : A)).im = 0 ∧ (φ₁ (x : A)).re = φR x := by
    intro x
    change φR (imPart (x : A)) = 0 ∧ φR (rePart (x : A)) = φR x
    rw [imPart_selfAdjoint, rePart_selfAdjoint, map_zero]
    exact ⟨rfl, rfl⟩
  have hφ₁_pos : IsPos φ₁ := by
    intro x hx
    let xs : selfAdjoint A := ⟨x, IsSelfAdjoint.of_nonneg hx⟩
    have h1 := hφ₁_sa xs
    exact ⟨h1.1, h1.2 ▸ hφR_nonneg xs hx⟩
  have hφ₂_pos : IsPos (φ₁ - h) := by
    intro x hx
    let xs : selfAdjoint A := ⟨x, IsSelfAdjoint.of_nonneg hx⟩
    have h1 : (φ₁ x).im = 0 ∧ (φ₁ x).re = φR xs := hφ₁_sa xs
    have h2 : (h x).im = 0 := h_im_zero xs
    constructor
    · change (φ₁ x - h x).im = 0
      rw [Complex.sub_im, h1.1, h2, sub_self]
    · change 0 ≤ (φ₁ x - h x).re
      rw [Complex.sub_re, h1.2]
      exact sub_nonneg.mpr (hφR_ge_hR xs hx)
  exact ⟨φ₁, φ₁ - h, hφ₁_pos, hφ₂_pos, by abel⟩

private noncomputable def starDual {A : Type} [CStarAlgebra A]
    (f : StrongDual ℂ A) : StrongDual ℂ A :=
  LinearMap.mkContinuous
    { toFun := fun a => starRingEnd ℂ (f (star a))
      map_add' := fun a b => by rw [star_add, map_add, map_add]
      map_smul' := fun c a => by
        simp only [star_smul, map_smul, smul_eq_mul, map_mul, RingHom.id_apply,
          Complex.star_def, starRingEnd_self_apply] }
    ‖f‖
    (fun a => by
      change ‖starRingEnd ℂ (f (star a))‖ ≤ ‖f‖ * ‖a‖
      rw [Complex.norm_conj]
      calc ‖f (star a)‖ ≤ ‖f‖ * ‖star a‖ := f.le_opNorm _
        _ = ‖f‖ * ‖a‖ := by rw [norm_star])

private lemma exists_pos_decomp {A : Type} [CStarAlgebra A] (f : StrongDual ℂ A) :
    ∃ φ₁ φ₂ φ₃ φ₄ : StrongDual ℂ A,
      IsPos φ₁ ∧ IsPos φ₂ ∧ IsPos φ₃ ∧ IsPos φ₄ ∧
      f = (φ₁ - φ₂) + Complex.I • (φ₃ - φ₄) := by
  let h₁ : StrongDual ℂ A := ((2 : ℂ)⁻¹) • (f + starDual f)
  let h₂ : StrongDual ℂ A := (-(Complex.I / 2)) • (f - starDual f)
  have hh₁_symm : ∀ a : A, h₁ (star a) = starRingEnd ℂ (h₁ a) := by
    intro a
    change (2 : ℂ)⁻¹ * (f (star a) + starRingEnd ℂ (f (star (star a)))) =
      starRingEnd ℂ ((2 : ℂ)⁻¹ * (f a + starRingEnd ℂ (f (star a))))
    rw [star_star, map_mul, map_add, starRingEnd_self_apply, map_inv₀, map_ofNat, add_comm]
  have hh₂_symm : ∀ a : A, h₂ (star a) = starRingEnd ℂ (h₂ a) := by
    intro a
    change -(Complex.I / 2) * (f (star a) - starRingEnd ℂ (f (star (star a)))) =
      starRingEnd ℂ (-(Complex.I / 2) * (f a - starRingEnd ℂ (f (star a))))
    rw [star_star, map_mul, map_sub, starRingEnd_self_apply, map_neg, map_div₀,
      Complex.conj_I, map_ofNat]
    ring
  have hf_eq : f = h₁ + Complex.I • h₂ := by
    ext a
    change f a = (2 : ℂ)⁻¹ * (f a + starRingEnd ℂ (f (star a))) +
      Complex.I * (-(Complex.I / 2) * (f a - starRingEnd ℂ (f (star a))))
    ring_nf
    rw [Complex.I_sq]
    ring
  obtain ⟨φ₁, φ₂, hφ₁, hφ₂, hh₁⟩ := herm_decomp_pos h₁ hh₁_symm
  obtain ⟨φ₃, φ₄, hφ₃, hφ₄, hh₂⟩ := herm_decomp_pos h₂ hh₂_symm
  exact ⟨φ₁, φ₂, φ₃, φ₄, hφ₁, hφ₂, hφ₃, hφ₄, by rw [hf_eq, hh₁, hh₂]⟩

private lemma arens_eq_of_hilbert {A H : Type} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ Ψ : Bidual A) (φ : StrongDual ℂ A)
    (ι_lin : A →ₗ[ℂ] H) (hι_inner : ∀ a b : A, ⟪ι_lin a, ι_lin b⟫_ℂ = φ (star a * b)) :
    arensMul Φ Ψ φ = Ψ (leftActionBidual Φ φ) := by
  have hι_norm : ∀ a : A, ‖ι_lin a‖ ≤ Real.sqrt ‖φ‖ * ‖a‖ := by
    intro a
    have hsq : ‖ι_lin a‖ ^ 2 ≤ (Real.sqrt ‖φ‖ * ‖a‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (norm_nonneg φ)]
      have hre : ‖ι_lin a‖ ^ 2 = (⟪ι_lin a, ι_lin a⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K]
        simp [sq]
      rw [hre, hι_inner a a]
      calc (φ (star a * a)).re ≤ ‖φ (star a * a)‖ := Complex.re_le_norm _
        _ ≤ ‖φ‖ * ‖star a * a‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * (‖star a‖ * ‖a‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg φ)
        _ = ‖φ‖ * ‖a‖ ^ 2 := by rw [norm_star]; ring
    nlinarith [norm_nonneg (ι_lin a), mul_nonneg (Real.sqrt_nonneg ‖φ‖) (norm_nonneg a)]
  let ι : A →L[ℂ] H := ι_lin.mkContinuous (Real.sqrt ‖φ‖) hι_norm
  have hι_apply : ∀ a : A, ι a = ι_lin a := fun _ => rfl
  have hφ_mul : ∀ a b : A, φ (a * b) = ⟪ι (star a), ι b⟫_ℂ := by
    intro a b
    rw [hι_apply, hι_apply, hι_inner, star_star]
  let evalRight : H → StrongDual ℂ A := fun u =>
    LinearMap.mkContinuous
      { toFun := fun b => ⟪u, ι b⟫_ℂ
        map_add' := fun b₁ b₂ => by rw [map_add, inner_add_right]
        map_smul' := fun c b => by
          rw [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      (‖u‖ * ‖ι‖)
      (fun b => by
        calc ‖⟪u, ι b⟫_ℂ‖ ≤ ‖u‖ * ‖ι b‖ := norm_inner_le_norm u (ι b)
          _ ≤ ‖u‖ * (‖ι‖ * ‖b‖) := mul_le_mul_of_nonneg_left (ι.le_opNorm b) (norm_nonneg u)
          _ = (‖u‖ * ‖ι‖) * ‖b‖ := by ring)
  have hevalRight_norm : ∀ u : H, ‖evalRight u‖ ≤ ‖u‖ * ‖ι‖ := fun u =>
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg ι)) (fun b => by
      calc ‖⟪u, ι b⟫_ℂ‖ ≤ ‖u‖ * ‖ι b‖ := norm_inner_le_norm u (ι b)
        _ ≤ ‖u‖ * (‖ι‖ * ‖b‖) := mul_le_mul_of_nonneg_left (ι.le_opNorm b) (norm_nonneg u)
        _ = (‖u‖ * ‖ι‖) * ‖b‖ := by ring)
  let α_Ψ : StrongDual ℂ H :=
    LinearMap.mkContinuous
      { toFun := fun u => starRingEnd ℂ (Ψ (evalRight u))
        map_add' := fun u₁ u₂ => by
          have hadd : evalRight (u₁ + u₂) = evalRight u₁ + evalRight u₂ := by
            ext b; exact inner_add_left u₁ u₂ (ι b)
          rw [hadd, map_add, map_add]
        map_smul' := fun c u => by
          have hsm : evalRight (c • u) = (starRingEnd ℂ c) • evalRight u := by
            ext b
            change ⟪c • u, ι b⟫_ℂ = starRingEnd ℂ c * ⟪u, ι b⟫_ℂ
            rw [inner_smul_left]
          rw [hsm, map_smul, smul_eq_mul, map_mul, starRingEnd_self_apply, RingHom.id_apply,
            smul_eq_mul] }
      (‖Ψ‖ * ‖ι‖)
      (fun u => by
        change ‖starRingEnd ℂ (Ψ (evalRight u))‖ ≤ ‖Ψ‖ * ‖ι‖ * ‖u‖
        rw [Complex.norm_conj]
        calc ‖Ψ (evalRight u)‖ ≤ ‖Ψ‖ * ‖evalRight u‖ := Ψ.le_opNorm _
          _ ≤ ‖Ψ‖ * (‖u‖ * ‖ι‖) := mul_le_mul_of_nonneg_left (hevalRight_norm u) (norm_nonneg Ψ)
          _ = ‖Ψ‖ * ‖ι‖ * ‖u‖ := by ring)
  let v_Ψ : H := (InnerProductSpace.toDual ℂ H).symm α_Ψ
  have hv_Ψ : ∀ u : H, Ψ (evalRight u) = ⟪u, v_Ψ⟫_ℂ := by
    intro u
    have h1 : ⟪v_Ψ, u⟫_ℂ = α_Ψ u := by
      simp [v_Ψ]
    have h2 : starRingEnd ℂ ⟪v_Ψ, u⟫_ℂ = starRingEnd ℂ (α_Ψ u) := congr_arg (starRingEnd ℂ) h1
    rw [inner_conj_symm] at h2
    change ⟪u, v_Ψ⟫_ℂ = starRingEnd ℂ (starRingEnd ℂ (Ψ (evalRight u))) at h2
    rw [starRingEnd_self_apply] at h2
    exact h2.symm
  let evalLeft : H → StrongDual ℂ A := fun v =>
    LinearMap.mkContinuous
      { toFun := fun a => ⟪ι (star a), v⟫_ℂ
        map_add' := fun a₁ a₂ => by rw [star_add, map_add, inner_add_left]
        map_smul' := fun c a => by
          rw [star_smul, map_smul, inner_smul_left, Complex.star_def,
            starRingEnd_self_apply, RingHom.id_apply, smul_eq_mul] }
      (‖ι‖ * ‖v‖)
      (fun a => by
        calc ‖⟪ι (star a), v⟫_ℂ‖ ≤ ‖ι (star a)‖ * ‖v‖ := norm_inner_le_norm (ι (star a)) v
          _ ≤ (‖ι‖ * ‖star a‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (ι.le_opNorm _) (norm_nonneg v)
          _ = (‖ι‖ * ‖v‖) * ‖a‖ := by rw [norm_star]; ring)
  have hevalLeft_norm : ∀ v : H, ‖evalLeft v‖ ≤ ‖ι‖ * ‖v‖ := fun v =>
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg ι) (norm_nonneg v)) (fun a => by
      calc ‖⟪ι (star a), v⟫_ℂ‖ ≤ ‖ι (star a)‖ * ‖v‖ := norm_inner_le_norm (ι (star a)) v
        _ ≤ (‖ι‖ * ‖star a‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ι.le_opNorm _) (norm_nonneg v)
        _ = (‖ι‖ * ‖v‖) * ‖a‖ := by rw [norm_star]; ring)
  let β_Φ : StrongDual ℂ H :=
    LinearMap.mkContinuous
      { toFun := fun v => Φ (evalLeft v)
        map_add' := fun v₁ v₂ => by
          have hadd : evalLeft (v₁ + v₂) = evalLeft v₁ + evalLeft v₂ := by
            ext a; exact inner_add_right (ι (star a)) v₁ v₂
          rw [hadd, map_add]
        map_smul' := fun c v => by
          have hsm : evalLeft (c • v) = c • evalLeft v := by
            ext a; exact inner_smul_right (ι (star a)) v c
          rw [hsm, map_smul, RingHom.id_apply] }
      (‖Φ‖ * ‖ι‖)
      (fun v => by
        calc ‖Φ (evalLeft v)‖ ≤ ‖Φ‖ * ‖evalLeft v‖ := Φ.le_opNorm _
          _ ≤ ‖Φ‖ * (‖ι‖ * ‖v‖) := mul_le_mul_of_nonneg_left (hevalLeft_norm v) (norm_nonneg Φ)
          _ = ‖Φ‖ * ‖ι‖ * ‖v‖ := by ring)
  let w_Φ : H := (InnerProductSpace.toDual ℂ H).symm β_Φ
  have hw_Φ : ∀ v : H, Φ (evalLeft v) = ⟪w_Φ, v⟫_ℂ := by
    intro v
    simp [w_Φ, β_Φ]
  have hright_eq : rightActionBidual Ψ φ = evalLeft v_Ψ := by
    ext a
    rw [rightActionBidual_apply]
    have hcomp : φ.comp (ContinuousLinearMap.mul ℂ A a) = evalRight (ι (star a)) := by
      ext b
      exact hφ_mul a b
    rw [hcomp, hv_Ψ]
    rfl
  have hleft_eq : leftActionBidual Φ φ = evalRight w_Φ := by
    ext b
    rw [leftActionBidual_apply]
    have hcomp : φ.comp ((ContinuousLinearMap.mul ℂ A).flip b) = evalLeft (ι b) := by
      ext a
      exact hφ_mul a b
    rw [hcomp, hw_Φ]
    rfl
  rw [arensMul_apply, hright_eq, hleft_eq, hw_Φ, hv_Ψ]

private structure GNS (A : Type) where
  val : A

private lemma arens_eq_of_isPos {A : Type} [CStarAlgebra A]
    (Φ Ψ : Bidual A) (φ : StrongDual ℂ A) (hφ : IsPos φ) :
    arensMul Φ Ψ φ = Ψ (leftActionBidual Φ φ) := by
  let e : GNS A ≃ A := ⟨GNS.val, GNS.mk, fun _ => rfl, fun _ => rfl⟩
  let _ : AddCommGroup (GNS A) := e.addCommGroup
  let _ : Module ℂ (GNS A) := e.module ℂ
  let core : PreInnerProductSpace.Core ℂ (GNS A) :=
    { inner := fun x y => φ (star x.val * y.val)
      conj_inner_symm := fun x y => by
        change starRingEnd ℂ (φ (star y.val * x.val)) = φ (star x.val * y.val)
        rw [← isPos_map_star hφ, star_mul, star_star]
      re_inner_nonneg := fun x => by
        let _ := CStarAlgebra.spectralOrder A
        let _ := CStarAlgebra.spectralOrderedRing A
        exact (hφ (star x.val * x.val) (star_mul_self_nonneg x.val)).2
      add_left := fun x y z => by
        change φ (star (x.val + y.val) * z.val) =
          φ (star x.val * z.val) + φ (star y.val * z.val)
        rw [star_add, add_mul, map_add]
      smul_left := fun x y r => by
        change φ (star (r • x.val) * y.val) =
          starRingEnd ℂ r * φ (star x.val * y.val)
        rw [star_smul, smul_mul_assoc, map_smul, smul_eq_mul, Complex.star_def] }
  let _ : SeminormedAddCommGroup (GNS A) :=
    @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (GNS A) _ _ _ core
  let _ : InnerProductSpace ℂ (GNS A) := InnerProductSpace.ofCore core
  let Q := SeparationQuotient (GNS A)
  let H := UniformSpace.Completion Q
  let qmk : A →ₗ[ℂ] Q :=
    { toFun := fun a => SeparationQuotient.mk (GNS.mk a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ι_lin : A →ₗ[ℂ] H :=
    (UniformSpace.Completion.toComplL : Q →L[ℂ] H).toLinearMap.comp qmk
  have hι_inner : ∀ a b : A, ⟪ι_lin a, ι_lin b⟫_ℂ = φ (star a * b) := by
    intro a b
    change ⟪((SeparationQuotient.mk (GNS.mk a) : Q) : H),
      ((SeparationQuotient.mk (GNS.mk b) : Q) : H)⟫_ℂ = φ (star a * b)
    rw [UniformSpace.Completion.inner_coe, SeparationQuotient.inner_mk_mk]
    rfl
  exact arens_eq_of_hilbert Φ Ψ φ ι_lin hι_inner

end OMA.Proof_mo_223592_R1_H1

theorem OMA.solution : OMA.R_mo_223592_R1.H1 := by
  intro A _ Φ Ψ f g hg
  have hg_eq : g = OMA.Proof_mo_223592_R1_H1.leftActionBidual Φ f := by
    ext b
    exact hg b
  rw [hg_eq]
  obtain ⟨φ₁, φ₂, φ₃, φ₄, h₁, h₂, h₃, h₄, hf⟩ :=
    OMA.Proof_mo_223592_R1_H1.exists_pos_decomp f
  rw [hf]
  simp only [map_add, map_sub, map_smul, smul_eq_mul,
    OMA.Proof_mo_223592_R1_H1.arens_eq_of_isPos Φ Ψ φ₁ h₁,
    OMA.Proof_mo_223592_R1_H1.arens_eq_of_isPos Φ Ψ φ₂ h₂,
    OMA.Proof_mo_223592_R1_H1.arens_eq_of_isPos Φ Ψ φ₃ h₃,
    OMA.Proof_mo_223592_R1_H1.arens_eq_of_isPos Φ Ψ φ₄ h₄]
