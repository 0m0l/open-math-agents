import OMAStatements.S_mo_350314

-- Problem: Approximate Multivariate Gaussian Integration by Parts
-- Upstream: formal-conjectures statements/mo-350314.lean:0 (declaration OMA.S_mo_350314.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)

import Mathlib

open MeasureTheory

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma B1 {n : ℕ} (f : Vec n → ℝ) (hf : ContDiff ℝ 2 f) (M : ℝ)
    (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (x : Vec n) :
    ‖fderiv ℝ f x - fderiv ℝ f 0‖ ≤ M * ‖x‖ := by
  have hg : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd : ∀ y ∈ (Set.univ : Set (Vec n)), DifferentiableAt ℝ (fderiv ℝ f) y :=
    fun y _ => (hg.differentiable (by norm_num)) y
  have := (convex_univ : Convex ℝ (Set.univ : Set (Vec n))).norm_image_sub_le_of_norm_fderiv_le
    hd (fun y _ => hM y) (Set.mem_univ 0) (Set.mem_univ x)
  simpa using this

lemma B2 {n : ℕ} (f : Vec n → ℝ) (hf : ContDiff ℝ 2 f) (M : ℝ)
    (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (x : Vec n) :
    |f x - f 0 - fderiv ℝ f 0 x| ≤ M * ‖x‖ ^ 2 := by
  have hM0 : 0 ≤ M := by
    have := hM 0
    exact le_trans (ContinuousLinearMap.opNorm_nonneg _) this
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  let φ : ℝ → ℝ := fun s => f (s • x) - s * fderiv ℝ f 0 x
  have hφ : ∀ s : ℝ, HasDerivAt φ (fderiv ℝ f (s • x) x - fderiv ℝ f 0 x) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => s • x) x s := by
      simpa using (hasDerivAt_id s).smul_const x
    have h2 := (hdf (s • x)).hasFDerivAt.comp_hasDerivAt s h1
    have h3 : HasDerivAt (fun s : ℝ => s * fderiv ℝ f 0 x) (fderiv ℝ f 0 x) s := by
      simpa using (hasDerivAt_id s).mul_const (fderiv ℝ f 0 x)
    exact h2.sub h3
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := φ)
    (f' := fun s => fderiv ℝ f (s • x) x - fderiv ℝ f 0 x) (C := M * ‖x‖ ^ 2)
    (fun s _ => (hφ s).hasDerivWithinAt) (by
      intro s hs
      have h1 := B1 f hf M hM (s • x)
      have h2 : ‖fderiv ℝ f (s • x) x - fderiv ℝ f 0 x‖ ≤
          ‖fderiv ℝ f (s • x) - fderiv ℝ f 0‖ * ‖x‖ := by
        have := (fderiv ℝ f (s • x) - fderiv ℝ f 0).le_opNorm x
        simpa using this
      have h3 : M * ‖s • x‖ ≤ M * ‖x‖ := by
        apply mul_le_mul_of_nonneg_left _ hM0
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hs.2.le
      calc ‖fderiv ℝ f (s • x) x - fderiv ℝ f 0 x‖
          ≤ ‖fderiv ℝ f (s • x) - fderiv ℝ f 0‖ * ‖x‖ := h2
        _ ≤ (M * ‖x‖) * ‖x‖ := by
            apply mul_le_mul_of_nonneg_right (h1.trans h3) (norm_nonneg _)
        _ = M * ‖x‖ ^ 2 := by ring)
  simp only [φ, one_smul, zero_smul, map_zero, one_mul, zero_mul, sub_zero, Real.norm_eq_abs] at key
  convert key using 2
  ring

lemma mainpf (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Z : Ω → Vec n) (f : Vec n → ℝ) (M : ℝ)
      (hZ : MemLp Z 3 μ) (hZ0 : (∫ ω, Z ω ∂μ) = 0) (hf : ContDiff ℝ 2 f)
      (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (i : Fin n) :
        |(∫ ω, Z ω i * f (Z ω) ∂μ) -
          (∫ ω, fderiv ℝ f (Z ω) (∫ s, (Z s i) • Z s ∂μ) ∂μ)| ≤
        2 * M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
  have hM0 : 0 ≤ M := by
    have := hM 0
    exact le_trans (ContinuousLinearMap.opNorm_nonneg _) this
  have hfc : Continuous f := hf.continuous
  have hgc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hZm : AEStronglyMeasurable Z μ := hZ.1
  have hZ1 : MemLp Z 1 μ := hZ.mono_exponent (by norm_num)
  have hZ2' : MemLp Z (2 : ℕ) μ := hZ.mono_exponent (by norm_num)
  have hZ3' : MemLp Z (3 : ℕ) μ := by simpa using hZ
  have hIZ : Integrable Z μ := memLp_one_iff_integrable.1 hZ1
  have hI1 : Integrable (fun ω => ‖Z ω‖) μ := hIZ.norm
  have hI2 : Integrable (fun ω => ‖Z ω‖ ^ 2) μ := hZ2'.integrable_norm_pow (by norm_num)
  have hI3 : Integrable (fun ω => ‖Z ω‖ ^ 3) μ := hZ3'.integrable_norm_pow (by norm_num)
  have hproj : ∀ ω, |Z ω i| ≤ ‖Z ω‖ := fun ω => by
    simpa using PiLp.norm_apply_le (Z ω) i
  have hIi : Integrable (fun ω => Z ω i) μ :=
    (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).integrable_comp hIZ
  have hmi : ∫ ω, Z ω i ∂μ = 0 := by
    have := (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).integral_comp_comm hIZ
    simpa [hZ0] using this
  have hnsm : ∀ ω, ‖(Z ω i) • Z ω‖ ≤ ‖Z ω‖ ^ 2 := fun ω => by
    rw [norm_smul, Real.norm_eq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hproj ω) (norm_nonneg _)
  have hvint : Integrable (fun ω => (Z ω i) • Z ω) μ :=
    Integrable.mono' hI2 (hIi.1.smul hZm) (ae_of_all _ hnsm)
  set v := ∫ ω, (Z ω i) • Z ω ∂μ with hvdef
  have hv : ‖v‖ ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂μ :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono hvint.norm hI2 (fun ω => hnsm ω))
  set g := fderiv ℝ f with hgdef
  have hg0c : Continuous (fun x : Vec n => g 0 x) := (g 0).continuous
  let D1 : Ω → ℝ := fun ω => Z ω i * (f (Z ω) - f 0 - g 0 (Z ω))
  let D2 : Ω → ℝ := fun ω => (g (Z ω) - g 0) v
  have hD1m : AEStronglyMeasurable D1 μ :=
    hIi.1.mul (((hfc.comp_aestronglyMeasurable hZm).sub aestronglyMeasurable_const).sub
      (hg0c.comp_aestronglyMeasurable hZm))
  have hD1b : ∀ ω, ‖D1 ω‖ ≤ M * ‖Z ω‖ ^ 3 := fun ω => by
    simp only [D1, norm_mul, Real.norm_eq_abs]
    have h1 := B2 f hf M hM (Z ω)
    have h2 := hproj ω
    calc |Z ω i| * |f (Z ω) - f 0 - g 0 (Z ω)| ≤ ‖Z ω‖ * (M * ‖Z ω‖ ^ 2) :=
          mul_le_mul h2 h1 (abs_nonneg _) (norm_nonneg _)
      _ = M * ‖Z ω‖ ^ 3 := by ring
  have hD1i : Integrable D1 μ :=
    Integrable.mono' (hI3.const_mul M) hD1m (ae_of_all _ hD1b)
  have hD2m : AEStronglyMeasurable D2 μ :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_aestronglyMeasurable
      ((hgc.comp_aestronglyMeasurable hZm).sub aestronglyMeasurable_const)
  have hD2b : ∀ ω, ‖D2 ω‖ ≤ M * ‖v‖ * ‖Z ω‖ := fun ω => by
    simp only [D2]
    calc ‖(g (Z ω) - g 0) v‖ ≤ ‖g (Z ω) - g 0‖ * ‖v‖ := (g (Z ω) - g 0).le_opNorm v
      _ ≤ (M * ‖Z ω‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (B1 f hf M hM (Z ω)) (norm_nonneg _)
      _ = M * ‖v‖ * ‖Z ω‖ := by ring
  have hD2i : Integrable D2 μ :=
    Integrable.mono' (hI1.const_mul (M * ‖v‖)) hD2m (ae_of_all _ hD2b)
  have hgint : Integrable (fun ω => g 0 ((Z ω i) • Z ω)) μ :=
    (g 0).integrable_comp hvint
  have hA : ∫ ω, Z ω i * f (Z ω) ∂μ = g 0 v + ∫ ω, D1 ω ∂μ := by
    have e : ∀ ω, Z ω i * f (Z ω) = f 0 * Z ω i + g 0 ((Z ω i) • Z ω) + D1 ω := fun ω => by
      simp only [D1, map_smul, smul_eq_mul]; ring
    simp_rw [e]
    have i1 : Integrable (fun ω => f 0 * Z ω i) μ := hIi.const_mul _
    have i12 : Integrable (fun ω => f 0 * Z ω i + g 0 ((Z ω i) • Z ω)) μ := i1.add hgint
    rw [integral_add i12 hD1i, integral_add i1 hgint,
      integral_const_mul, hmi, (g 0).integral_comp_comm hvint]
    ring
  have hB : ∫ ω, g (Z ω) v ∂μ = g 0 v + ∫ ω, D2 ω ∂μ := by
    have e : ∀ ω, g (Z ω) v = g 0 v + D2 ω := fun ω => by
      simp only [D2, ContinuousLinearMap.sub_apply]; ring
    simp_rw [e]
    rw [integral_add (integrable_const _) hD2i]
    simp
  have hAB : (∫ ω, Z ω i * f (Z ω) ∂μ) - (∫ ω, g (Z ω) v ∂μ) =
      (∫ ω, D1 ω ∂μ) - ∫ ω, D2 ω ∂μ := by
    rw [hA, hB]; ring
  have b1 : |∫ ω, D1 ω ∂μ| ≤ M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
    have := norm_integral_le_of_norm_le (hI3.const_mul M) (ae_of_all _ hD1b)
    rwa [Real.norm_eq_abs, integral_const_mul] at this
  have b2 : |∫ ω, D2 ω ∂μ| ≤ M * ‖v‖ * ∫ ω, ‖Z ω‖ ∂μ := by
    have := norm_integral_le_of_norm_le (hI1.const_mul (M * ‖v‖)) (ae_of_all _ hD2b)
    rwa [Real.norm_eq_abs, integral_const_mul] at this
  set a := ∫ ω, ‖Z ω‖ ∂μ with hadef
  have ha0 : 0 ≤ a := integral_nonneg (fun ω => norm_nonneg _)
  have cheb : a * ∫ ω, ‖Z ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
    have j1 : Integrable (fun ω => a * ‖Z ω‖ ^ 2) μ := hI2.const_mul a
    have j2 : Integrable (fun ω => a ^ 2 * ‖Z ω‖) μ := hI1.const_mul _
    have j12 : Integrable (fun ω => ‖Z ω‖ ^ 3 - a * ‖Z ω‖ ^ 2) μ := hI3.sub j1
    have j123 : Integrable (fun ω => ‖Z ω‖ ^ 3 - a * ‖Z ω‖ ^ 2 - a ^ 2 * ‖Z ω‖) μ := j12.sub j2
    have hψ : 0 ≤ ∫ ω, (‖Z ω‖ ^ 3 - a * ‖Z ω‖ ^ 2 - a ^ 2 * ‖Z ω‖ + a ^ 3) ∂μ :=
      integral_nonneg (fun ω => by
        have hx := norm_nonneg (Z ω)
        have e : ‖Z ω‖ ^ 3 - a * ‖Z ω‖ ^ 2 - a ^ 2 * ‖Z ω‖ + a ^ 3 =
            (‖Z ω‖ - a) ^ 2 * (‖Z ω‖ + a) := by ring
        show 0 ≤ ‖Z ω‖ ^ 3 - a * ‖Z ω‖ ^ 2 - a ^ 2 * ‖Z ω‖ + a ^ 3
        rw [e]
        exact mul_nonneg (sq_nonneg _) (add_nonneg hx ha0))
    rw [integral_add j123 (integrable_const _), integral_sub j12 j2, integral_sub hI3 j1,
      integral_const_mul, integral_const_mul] at hψ
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hψ
    rw [← hadef] at hψ
    nlinarith [hψ]
  have hva : ‖v‖ * a ≤ ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
    calc ‖v‖ * a ≤ (∫ ω, ‖Z ω‖ ^ 2 ∂μ) * a := mul_le_mul_of_nonneg_right hv ha0
      _ = a * ∫ ω, ‖Z ω‖ ^ 2 ∂μ := by ring
      _ ≤ _ := cheb
  rw [hAB]
  calc |(∫ ω, D1 ω ∂μ) - ∫ ω, D2 ω ∂μ| ≤ |∫ ω, D1 ω ∂μ| + |∫ ω, D2 ω ∂μ| := abs_sub _ _
    _ ≤ M * (∫ ω, ‖Z ω‖ ^ 3 ∂μ) + M * ‖v‖ * a := add_le_add b1 b2
    _ ≤ M * (∫ ω, ‖Z ω‖ ^ 3 ∂μ) + M * (∫ ω, ‖Z ω‖ ^ 3 ∂μ) := by
        have := mul_le_mul_of_nonneg_left hva hM0
        nlinarith [this]
    _ = 2 * M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_350314.main := by
  intro n Ω _ μ _ Z f M hZ hZ0 hf hM i
  exact mainpf n Ω μ Z f M hZ hZ0 hf hM i
