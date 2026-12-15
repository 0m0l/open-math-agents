import OMAStatements.S_mo_382474

open scoped SchwartzMap Topology ContDiff
open MeasureTheory Set Filter LineDeriv

namespace OMA.P_mo_382474

open OMA.S_mo_382474

abbrev E2 := ℝ × ℝ
abbrev E3 := ℝ × E2

noncomputable abbrev dE2 (v : E2) : 𝓢(E2, ℝ) →L[ℝ] 𝓢(E2, ℝ) :=
  lineDerivOpCLM ℝ 𝓢(E2, ℝ) v

noncomputable abbrev dE3 (v : E3) : 𝓢(E3, ℝ) →L[ℝ] 𝓢(E3, ℝ) :=
  lineDerivOpCLM ℝ 𝓢(E3, ℝ) v

noncomputable def bump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

noncomputable def chi : 𝓢(ℝ, ℝ) :=
  (bump.hasCompactSupport_normed (μ := volume)).toSchwartzMap (bump.contDiff_normed (μ := volume))

lemma integral_chi : ∫ t : ℝ, chi t = 1 :=
  bump.integral_normed (μ := volume)

/-! ### Generic Schwartz slice and continuous-linear-map seminorm helpers -/

lemma clm_seminorm_bound {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : 𝓢(D, ℝ) →L[ℝ] 𝓢(E, ℝ)) (s : Finset (ℕ × ℕ)) :
    ∃ (s' : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ φ : 𝓢(D, ℝ),
        (s.sup (schwartzSeminormFamily ℝ E ℝ) : Seminorm ℝ 𝓢(E, ℝ)) (L φ) ≤
          C * (s'.sup (schwartzSeminormFamily ℝ D ℝ) : Seminorm ℝ 𝓢(D, ℝ)) φ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨∅, 0, le_rfl, fun φ => by simp⟩
  | @insert m s _ ih =>
    let q : Seminorm ℝ 𝓢(D, ℝ) := (schwartzSeminormFamily ℝ E ℝ m).comp L.toLinearMap
    have hq : Continuous q := ((schwartz_withSeminorms ℝ E ℝ).continuous_seminorm m).comp L.continuous
    obtain ⟨sm, Cm, _, hCm⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ D ℝ) q hq
    obtain ⟨ss, Cs, hCs, hCss⟩ := ih
    refine ⟨sm ∪ ss, (Cm : ℝ) + Cs, add_nonneg Cm.coe_nonneg hCs, fun φ => ?_⟩
    rw [Finset.sup_insert, Seminorm.sup_apply]
    have h1 : schwartzSeminormFamily ℝ E ℝ m (L φ) ≤
        (Cm : ℝ) * (sm ∪ ss).sup (schwartzSeminormFamily ℝ D ℝ) φ := by
      have hm := hCm φ
      have hsub : sm.sup (schwartzSeminormFamily ℝ D ℝ) φ ≤
          (sm ∪ ss).sup (schwartzSeminormFamily ℝ D ℝ) φ :=
        Seminorm.le_def.1 (Finset.sup_mono Finset.subset_union_left) φ
      calc
        schwartzSeminormFamily ℝ E ℝ m (L φ) = q φ := rfl
        _ ≤ (Cm : ℝ) * sm.sup (schwartzSeminormFamily ℝ D ℝ) φ := hm
        _ ≤ (Cm : ℝ) * (sm ∪ ss).sup (schwartzSeminormFamily ℝ D ℝ) φ := by gcongr
    have h2 : s.sup (schwartzSeminormFamily ℝ E ℝ) (L φ) ≤
        Cs * (sm ∪ ss).sup (schwartzSeminormFamily ℝ D ℝ) φ := by
      have hsub : ss.sup (schwartzSeminormFamily ℝ D ℝ) φ ≤
          (sm ∪ ss).sup (schwartzSeminormFamily ℝ D ℝ) φ :=
        Seminorm.le_def.1 (Finset.sup_mono Finset.subset_union_right) φ
      calc
        s.sup (schwartzSeminormFamily ℝ E ℝ) (L φ) ≤
            Cs * ss.sup (schwartzSeminormFamily ℝ D ℝ) φ := hCss φ
        _ ≤ Cs * (sm ∪ ss).sup (schwartzSeminormFamily ℝ D ℝ) φ := by gcongr
    rw [add_mul]
    exact max_le
      (le_add_of_le_of_nonneg h1 (mul_nonneg hCs (apply_nonneg _ _)))
      (le_add_of_nonneg_of_le (mul_nonneg Cm.coe_nonneg (apply_nonneg _ _)) h2)

lemma schwartz_slice_bound (φ : 𝓢(E3, ℝ)) (k : ℕ) (t : ℝ) (y : E2) :
    ‖(t, y)‖ ^ k * ‖φ (t, y)‖ ≤
      (1 + t ^ 2)⁻¹ * (2 ^ (k + 2) * (Finset.Iic (k + 2, 0)).sup (schwartzSeminormFamily ℝ E3 ℝ) φ) := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  have h1 : 1 + t ^ 2 ≤ (1 + ‖(t, y)‖) ^ 2 := by
    have ht : |t| ≤ ‖(t, y)‖ := by simp [Real.norm_eq_abs]
    nlinarith [abs_nonneg t, sq_abs t, norm_nonneg (t, y)]
  have h2 : ‖(t, y)‖ ^ k ≤ (1 + ‖(t, y)‖) ^ k :=
    pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) k
  have h3 : (1 + ‖(t, y)‖) ^ (k + 2) * ‖φ (t, y)‖ ≤
      2 ^ (k + 2) * (Finset.Iic (k + 2, 0)).sup (schwartzSeminormFamily ℝ E3 ℝ) φ := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k + 2, 0))
      (k := k + 2) (n := 0) le_rfl le_rfl φ (t, y)
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  calc
    ‖(t, y)‖ ^ k * ‖φ (t, y)‖ * (1 + t ^ 2)
      ≤ (1 + ‖(t, y)‖) ^ k * ‖φ (t, y)‖ * (1 + ‖(t, y)‖) ^ 2 := by gcongr
    _ = (1 + ‖(t, y)‖) ^ (k + 2) * ‖φ (t, y)‖ := by ring
    _ ≤ 2 ^ (k + 2) * (Finset.Iic (k + 2, 0)).sup (schwartzSeminormFamily ℝ E3 ℝ) φ := h3

lemma integrable_norm_pow_slice (φ : 𝓢(E3, ℝ)) (k : ℕ) (y : E2) :
    Integrable (fun t : ℝ => ‖(t, y)‖ ^ k * ‖φ (t, y)‖) := by
  let C : ℝ := 2 ^ (k + 2) * (Finset.Iic (k + 2, 0)).sup (schwartzSeminormFamily ℝ E3 ℝ) φ
  refine (integrable_inv_one_add_sq.mul_const C).mono' ?_ ?_
  · exact ((Continuous.pow (Continuous.norm (continuous_id.prodMk continuous_const)) k).mul
      (φ.continuous.comp (continuous_id.prodMk continuous_const)).norm).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_of_nonneg (by positivity)]
    exact schwartz_slice_bound φ k t y

lemma integrable_slice (φ : 𝓢(E3, ℝ)) (y : E2) : Integrable (fun t : ℝ => φ (t, y)) := by
  have hcont : Continuous (fun t : ℝ => φ (t, y)) :=
    φ.continuous.comp (continuous_id.prodMk continuous_const)
  refine (integrable_inv_one_add_sq.const_mul
    (2 ^ 2 * (Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℝ E3 ℝ) φ)).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards with t
  simpa [mul_comm] using schwartz_slice_bound φ 0 t y

lemma integrable_fderiv_slice (φ : 𝓢(E3, ℝ)) (y : E2) :
    Integrable (fun t : ℝ => fderiv ℝ φ (t, y)) := by
  let ψ : 𝓢(E3, E3 →L[ℝ] ℝ) := SchwartzMap.fderivCLM ℝ E3 ℝ φ
  have hcont : Continuous (fun t : ℝ => ψ (t, y)) :=
    ψ.continuous.comp (continuous_id.prodMk continuous_const)
  have hbd : ∀ t : ℝ, ‖fderiv ℝ φ (t, y)‖ ≤
      (1 + t ^ 2)⁻¹ * (2 ^ 2 * (Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℝ E3 (E3 →L[ℝ] ℝ)) ψ) := by
    intro t
    have hpos : 0 < 1 + t ^ 2 := by positivity
    rw [inv_mul_eq_div, le_div_iff₀ hpos]
    have h1 : 1 + t ^ 2 ≤ (1 + ‖(t, y)‖) ^ 2 := by
      have ht : |t| ≤ ‖(t, y)‖ := by simp [Real.norm_eq_abs]
      nlinarith [abs_nonneg t, sq_abs t, norm_nonneg (t, y)]
    have h3 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2, 0))
      (k := 2) (n := 0) le_rfl le_rfl ψ (t, y)
    rw [norm_iteratedFDeriv_zero] at h3
    change (1 + ‖(t, y)‖) ^ 2 * ‖fderiv ℝ φ (t, y)‖ ≤
      2 ^ 2 * (Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℝ E3 (E3 →L[ℝ] ℝ)) ψ at h3
    calc
      ‖fderiv ℝ φ (t, y)‖ * (1 + t ^ 2) ≤ ‖fderiv ℝ φ (t, y)‖ * (1 + ‖(t, y)‖) ^ 2 := by gcongr
      _ = (1 + ‖(t, y)‖) ^ 2 * ‖fderiv ℝ φ (t, y)‖ := by ring
      _ ≤ 2 ^ 2 * (Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℝ E3 (E3 →L[ℝ] ℝ)) ψ := h3
  refine (integrable_inv_one_add_sq.const_mul
    (2 ^ 2 * (Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℝ E3 (E3 →L[ℝ] ℝ)) ψ)).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards with t
  simpa [mul_comm] using hbd t

lemma slice_tendsto_atTop_zero (ψ : 𝓢(E3, ℝ)) (y : E2) :
    Tendsto (fun t : ℝ => ψ (t, y)) atTop (𝓝 0) := by
  let C : ℝ := SchwartzMap.seminorm ℝ 1 0 ψ
  have hbd : ∀ t : ℝ, 1 ≤ |t| → ‖ψ (t, y)‖ ≤ |t|⁻¹ * C := by
    intro t ht
    have h := ψ.le_seminorm ℝ 1 0 (t, y)
    rw [norm_iteratedFDeriv_zero, pow_one] at h
    have ht' : |t| ≤ ‖(t, y)‖ := by simp [Real.norm_eq_abs]
    have hpos : 0 < |t| := by linarith
    rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
    exact (mul_le_mul_of_nonneg_right ht' (norm_nonneg _)).trans h
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 ((C + 1) / ε), fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_left 1 ((C + 1) / ε)) ht
  have ht0 : 0 ≤ t := by linarith
  have h1 : 1 ≤ |t| := by rwa [abs_of_nonneg ht0]
  have hpos : 0 < |t| := by linarith
  have hlt : (C + 1) / ε ≤ |t| := by
    rw [abs_of_nonneg ht0]; exact le_trans (le_max_right 1 ((C + 1) / ε)) ht
  rw [dist_zero_right]
  calc
    ‖ψ (t, y)‖ ≤ |t|⁻¹ * C := hbd t h1
    _ < |t|⁻¹ * (C + 1) := by gcongr; linarith
    _ ≤ ε := by rw [inv_mul_le_iff₀ hpos]; exact (div_le_iff₀ hε).mp hlt

lemma slice_tendsto_atBot_zero (ψ : 𝓢(E3, ℝ)) (y : E2) :
    Tendsto (fun t : ℝ => ψ (t, y)) atBot (𝓝 0) := by
  have hneg : Tendsto (fun t : ℝ => ψ (-t, y)) atTop (𝓝 0) := by
    let C : ℝ := SchwartzMap.seminorm ℝ 1 0 ψ
    have hbd : ∀ t : ℝ, 1 ≤ |t| → ‖ψ (-t, y)‖ ≤ |t|⁻¹ * C := by
      intro t ht
      have h := ψ.le_seminorm ℝ 1 0 (-t, y)
      rw [norm_iteratedFDeriv_zero, pow_one] at h
      have ht' : |t| ≤ ‖(-t, y)‖ := by simp [Real.norm_eq_abs]
      have hpos : 0 < |t| := by linarith
      rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
      exact (mul_le_mul_of_nonneg_right ht' (norm_nonneg _)).trans h
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 1 ((C + 1) / ε), fun t ht => ?_⟩
    have ht1 : 1 ≤ t := le_trans (le_max_left 1 ((C + 1) / ε)) ht
    have ht0 : 0 ≤ t := by linarith
    have h1 : 1 ≤ |t| := by rwa [abs_of_nonneg ht0]
    have hpos : 0 < |t| := by linarith
    have hlt : (C + 1) / ε ≤ |t| := by
      rw [abs_of_nonneg ht0]; exact le_trans (le_max_right 1 ((C + 1) / ε)) ht
    rw [dist_zero_right]
    calc
      ‖ψ (-t, y)‖ ≤ |t|⁻¹ * C := hbd t h1
      _ < |t|⁻¹ * (C + 1) := by gcongr; linarith
      _ ≤ ε := by rw [inv_mul_le_iff₀ hpos]; exact (div_le_iff₀ hε).mp hlt
  have hcomp := hneg.comp tendsto_neg_atBot_atTop
  simpa only [Function.comp_def, neg_neg] using hcomp

/-! ### Slice integral operator `I : 𝓢(E3, ℝ) →L[ℝ] 𝓢(E2, ℝ)` -/

lemma slice_integral_norm_le (φ : 𝓢(E3, ℝ)) (k : ℕ) (y : E2) :
    ‖y‖ ^ k * ‖∫ t : ℝ, φ (t, y)‖ ≤
      Real.pi * 2 ^ (k + 2) * (Finset.Iic (k + 2, 0)).sup (schwartzSeminormFamily ℝ E3 ℝ) φ := by
  have hint : Integrable (fun t : ℝ => φ (t, y)) := integrable_slice φ y
  have hy : ∀ t : ℝ, ‖y‖ ^ k ≤ ‖(t, y)‖ ^ k :=
    fun t => pow_le_pow_left₀ (norm_nonneg y) (le_max_right ‖t‖ ‖y‖) k
  have h1 : ‖y‖ ^ k * ‖∫ t : ℝ, φ (t, y)‖ ≤ ∫ t : ℝ, ‖(t, y)‖ ^ k * ‖φ (t, y)‖ := by
    calc
      ‖y‖ ^ k * ‖∫ t : ℝ, φ (t, y)‖
        ≤ ‖y‖ ^ k * ∫ t : ℝ, ‖φ (t, y)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ = ∫ t : ℝ, ‖y‖ ^ k * ‖φ (t, y)‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ t : ℝ, ‖(t, y)‖ ^ k * ‖φ (t, y)‖ := by
          apply integral_mono (hint.norm.const_mul _) (integrable_norm_pow_slice φ k y)
          intro t; exact mul_le_mul_of_nonneg_right (hy t) (norm_nonneg _)
  have h2 : ∫ t : ℝ, ‖(t, y)‖ ^ k * ‖φ (t, y)‖ ≤
      Real.pi * 2 ^ (k + 2) * (Finset.Iic (k + 2, 0)).sup (schwartzSeminormFamily ℝ E3 ℝ) φ := by
    let C : ℝ := 2 ^ (k + 2) * (Finset.Iic (k + 2, 0)).sup (schwartzSeminormFamily ℝ E3 ℝ) φ
    have hC : ∫ t : ℝ, (1 + t ^ 2)⁻¹ * C = Real.pi * C := by
      rw [integral_mul_const, integral_univ_inv_one_add_sq]
    rw [← show Real.pi * C = Real.pi * 2 ^ (k + 2) * _ by dsimp [C]; ring, ← hC]
    exact integral_mono (integrable_norm_pow_slice φ k y) (integrable_inv_one_add_sq.mul_const C)
      fun t => schwartz_slice_bound φ k t y
  exact h1.trans h2

lemma hasFDerivAt_sliceIntegral (φ : 𝓢(E3, ℝ)) (y₀ : E2) :
    HasFDerivAt (fun y : E2 => ∫ t : ℝ, φ (t, y))
      (∫ t : ℝ, (fderiv ℝ φ (t, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E2)) y₀ := by
  let F : E2 → ℝ → ℝ := fun y t => φ (t, y)
  let F' : E2 → ℝ → (E2 →L[ℝ] ℝ) :=
    fun y t => (fderiv ℝ φ (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E2)
  let ψ : 𝓢(E3, E3 →L[ℝ] ℝ) := SchwartzMap.fderivCLM ℝ E3 ℝ φ
  let M : ℝ := 2 ^ 2 * (Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℝ E3 (E3 →L[ℝ] ℝ)) ψ
  let bound : ℝ → ℝ := fun t => (1 + t ^ 2)⁻¹ * M
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F') (bound := bound)
    (s := univ) Filter.univ_mem ?_ (integrable_slice φ y₀) ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun y =>
      (φ.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · exact (((ContinuousLinearMap.compL ℝ E2 E3 ℝ).flip (ContinuousLinearMap.inr ℝ ℝ E2)).continuous.comp
      (ψ.continuous.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t y _ => ?_
    have hnorm : ‖F' y t‖ ≤ ‖fderiv ℝ φ (t, y)‖ * ‖ContinuousLinearMap.inr ℝ ℝ E2‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have hinr : ‖ContinuousLinearMap.inr ℝ ℝ E2‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      simp [Prod.norm_def]
    have hbd : ‖fderiv ℝ φ (t, y)‖ ≤ bound t := by
      have hpos : 0 < 1 + t ^ 2 := by positivity
      dsimp [bound, M]
      rw [inv_mul_eq_div, le_div_iff₀ hpos]
      have h1 : 1 + t ^ 2 ≤ (1 + ‖(t, y)‖) ^ 2 := by
        have ht : |t| ≤ ‖(t, y)‖ := by simp [Real.norm_eq_abs]
        nlinarith [abs_nonneg t, sq_abs t, norm_nonneg (t, y)]
      have h3 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2, 0))
        (k := 2) (n := 0) le_rfl le_rfl ψ (t, y)
      rw [norm_iteratedFDeriv_zero] at h3
      change (1 + ‖(t, y)‖) ^ 2 * ‖fderiv ℝ φ (t, y)‖ ≤
        2 ^ 2 * (Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℝ E3 (E3 →L[ℝ] ℝ)) ψ at h3
      calc
        ‖fderiv ℝ φ (t, y)‖ * (1 + t ^ 2) ≤ ‖fderiv ℝ φ (t, y)‖ * (1 + ‖(t, y)‖) ^ 2 := by gcongr
        _ = (1 + ‖(t, y)‖) ^ 2 * ‖fderiv ℝ φ (t, y)‖ := by ring
        _ ≤ _ := h3
    calc
      ‖F' y t‖ ≤ ‖fderiv ℝ φ (t, y)‖ * ‖ContinuousLinearMap.inr ℝ ℝ E2‖ := hnorm
      _ ≤ ‖fderiv ℝ φ (t, y)‖ * 1 := by gcongr
      _ = ‖fderiv ℝ φ (t, y)‖ := mul_one _
      _ ≤ bound t := hbd
  · exact integrable_inv_one_add_sq.mul_const M
  · refine Filter.Eventually.of_forall fun t y _ => ?_
    have h1 : HasFDerivAt (fun z : E2 => (t, z)) (ContinuousLinearMap.inr ℝ ℝ E2) y :=
      (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
    exact (φ.differentiableAt.hasFDerivAt).comp y h1

lemma fderiv_sliceIntegral_apply (φ : 𝓢(E3, ℝ)) (y : E2) (v : E2) :
    fderiv ℝ (fun z : E2 => ∫ t : ℝ, φ (t, z)) y v =
      ∫ t : ℝ, (dE3 (0, v) φ) (t, y) := by
  rw [(hasFDerivAt_sliceIntegral φ y).fderiv]
  let compCLM : (E3 →L[ℝ] ℝ) →L[ℝ] (E2 →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E2 E3 ℝ).flip (ContinuousLinearMap.inr ℝ ℝ E2)
  have hint : Integrable (fun t : ℝ => compCLM (fderiv ℝ φ (t, y))) :=
    compCLM.integrable_comp (integrable_fderiv_slice φ y)
  change (∫ t : ℝ, compCLM (fderiv ℝ φ (t, y))) v = _
  rw [ContinuousLinearMap.integral_apply hint v]
  rfl

noncomputable def e2Basis : Fin 2 → E2 := ![(1, 0), (0, 1)]
noncomputable def e2Dual : Fin 2 → (E2 →L[ℝ] ℝ) :=
  ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ]
noncomputable def e2SmulCLM (j : Fin 2) : ℝ →L[ℝ] (E2 →L[ℝ] ℝ) :=
  (1 : ℝ →L[ℝ] ℝ).smulRight (e2Dual j)

lemma e2_fderiv_decomp {g : E2 → ℝ} (hg : Differentiable ℝ g) :
    fderiv ℝ g = fun y => e2SmulCLM 0 (fderiv ℝ g y (e2Basis 0)) +
      e2SmulCLM 1 (fderiv ℝ g y (e2Basis 1)) := by
  funext y
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.add_apply, e2SmulCLM, e2Dual, e2Basis,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hv : v = v.1 • (1, (0 : ℝ)) + v.2 • (0, (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv, (fderiv ℝ g y).map_add, (fderiv ℝ g y).map_smul, (fderiv ℝ g y).map_smul]
  simp [smul_eq_mul, mul_comm]

lemma sliceIntegral_contDiff : ∀ (n : ℕ) (φ : 𝓢(E3, ℝ)),
    ContDiff ℝ n (fun y : E2 => ∫ t : ℝ, φ (t, y)) := by
  intro n
  induction n with
  | zero =>
    intro φ
    simp only [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun y => (hasFDerivAt_sliceIntegral φ y).continuousAt
  | succ n ih =>
    intro φ
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun y => (hasFDerivAt_sliceIntegral φ y).differentiableAt, fun h => by simp at h, fun v => ?_⟩
    have hfun : (fun y : E2 => fderiv ℝ (fun z : E2 => ∫ t : ℝ, φ (t, z)) y v) =
        fun y : E2 => ∫ t : ℝ, (dE3 (0, v) φ) (t, y) := by
      ext y; exact fderiv_sliceIntegral_apply φ y v
    rw [hfun]
    exact ih (dE3 (0, v) φ)

lemma sliceIntegral_bound : ∀ (n k : ℕ), ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
    ∀ (φ : 𝓢(E3, ℝ)) (y : E2),
      ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun z : E2 => ∫ t : ℝ, φ (t, z)) y‖ ≤
        C * s.sup (schwartzSeminormFamily ℝ E3 ℝ) φ := by
  intro n
  induction n with
  | zero =>
    intro k
    refine ⟨Finset.Iic (k + 2, 0), Real.pi * 2 ^ (k + 2), by positivity, fun φ y => ?_⟩
    simpa [norm_iteratedFDeriv_zero] using slice_integral_norm_le φ k y
  | succ n ih =>
    intro k
    obtain ⟨s0, C0, hC0, hbd0⟩ := ih k
    obtain ⟨s1, C1, hC1, hL1⟩ := clm_seminorm_bound (dE3 (0, e2Basis 0)) s0
    obtain ⟨s2, C2, hC2, hL2⟩ := clm_seminorm_bound (dE3 (0, e2Basis 1)) s0
    let M : ℝ := ‖e2SmulCLM 0‖ * (C0 * C1) + ‖e2SmulCLM 1‖ * (C0 * C2)
    refine ⟨s1 ∪ s2, M, by positivity, fun φ y => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    rw [e2_fderiv_decomp (fun z => (hasFDerivAt_sliceIntegral φ z).differentiableAt)]
    let h0 : E2 → ℝ := fun y => ∫ t : ℝ, (dE3 (0, e2Basis 0) φ) (t, y)
    let h1 : E2 → ℝ := fun y => ∫ t : ℝ, (dE3 (0, e2Basis 1) φ) (t, y)
    have hh0 : ContDiff ℝ n h0 := sliceIntegral_contDiff n _
    have hh1 : ContDiff ℝ n h1 := sliceIntegral_contDiff n _
    have heq : (fun y : E2 => e2SmulCLM 0 (fderiv ℝ (fun z => ∫ t : ℝ, φ (t, z)) y (e2Basis 0)) +
          e2SmulCLM 1 (fderiv ℝ (fun z => ∫ t : ℝ, φ (t, z)) y (e2Basis 1))) =
        (fun y : E2 => e2SmulCLM 0 (h0 y)) + (fun y : E2 => e2SmulCLM 1 (h1 y)) := by
      funext y; apply ContinuousLinearMap.ext; intro v
      simp [h0, h1, fderiv_sliceIntegral_apply]
    rw [heq, iteratedFDeriv_add (f := fun y : E2 => e2SmulCLM 0 (h0 y))
      (g := fun y : E2 => e2SmulCLM 1 (h1 y))
      ((e2SmulCLM 0).contDiff.comp hh0) ((e2SmulCLM 1).contDiff.comp hh1)]
    have hterm0 : ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => e2SmulCLM 0 (h0 y)) y‖ ≤
        ‖e2SmulCLM 0‖ * (C0 * C1) * (s1 ∪ s2).sup (schwartzSeminormFamily ℝ E3 ℝ) φ := by
      have hc : iteratedFDeriv ℝ n (fun y => e2SmulCLM 0 (h0 y)) y =
          (e2SmulCLM 0).compContinuousMultilinearMap (iteratedFDeriv ℝ n h0 y) :=
        (e2SmulCLM 0).iteratedFDeriv_comp_left hh0.contDiffAt le_rfl
      have hnorm : ‖iteratedFDeriv ℝ n (fun y => e2SmulCLM 0 (h0 y)) y‖ ≤
          ‖e2SmulCLM 0‖ * ‖iteratedFDeriv ℝ n h0 y‖ := by
        rw [hc]; exact (e2SmulCLM 0).norm_compContinuousMultilinearMap_le _
      have hb := hbd0 (dE3 (0, e2Basis 0) φ) y
      have hsup : s1.sup (schwartzSeminormFamily ℝ E3 ℝ) φ ≤ (s1 ∪ s2).sup (schwartzSeminormFamily ℝ E3 ℝ) φ :=
        Seminorm.le_def.1 (Finset.sup_mono Finset.subset_union_left) φ
      calc
        ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => e2SmulCLM 0 (h0 y)) y‖
          ≤ ‖e2SmulCLM 0‖ * (‖y‖ ^ k * ‖iteratedFDeriv ℝ n h0 y‖) := by
            rw [mul_left_comm]; gcongr
        _ ≤ ‖e2SmulCLM 0‖ * (C0 * s0.sup (schwartzSeminormFamily ℝ E3 ℝ) _) := by gcongr
        _ ≤ ‖e2SmulCLM 0‖ * (C0 * (C1 * s1.sup (schwartzSeminormFamily ℝ E3 ℝ) φ)) := by
            gcongr; exact hL1 φ
        _ ≤ ‖e2SmulCLM 0‖ * (C0 * (C1 * (s1 ∪ s2).sup (schwartzSeminormFamily ℝ E3 ℝ) φ)) := by gcongr
        _ = ‖e2SmulCLM 0‖ * (C0 * C1) * (s1 ∪ s2).sup (schwartzSeminormFamily ℝ E3 ℝ) φ := by ring
    have hterm1 : ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => e2SmulCLM 1 (h1 y)) y‖ ≤
        ‖e2SmulCLM 1‖ * (C0 * C2) * (s1 ∪ s2).sup (schwartzSeminormFamily ℝ E3 ℝ) φ := by
      have hc : iteratedFDeriv ℝ n (fun y => e2SmulCLM 1 (h1 y)) y =
          (e2SmulCLM 1).compContinuousMultilinearMap (iteratedFDeriv ℝ n h1 y) :=
        (e2SmulCLM 1).iteratedFDeriv_comp_left hh1.contDiffAt le_rfl
      have hnorm : ‖iteratedFDeriv ℝ n (fun y => e2SmulCLM 1 (h1 y)) y‖ ≤
          ‖e2SmulCLM 1‖ * ‖iteratedFDeriv ℝ n h1 y‖ := by
        rw [hc]; exact (e2SmulCLM 1).norm_compContinuousMultilinearMap_le _
      have hb := hbd0 (dE3 (0, e2Basis 1) φ) y
      have hsup : s2.sup (schwartzSeminormFamily ℝ E3 ℝ) φ ≤ (s1 ∪ s2).sup (schwartzSeminormFamily ℝ E3 ℝ) φ :=
        Seminorm.le_def.1 (Finset.sup_mono Finset.subset_union_right) φ
      calc
        ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => e2SmulCLM 1 (h1 y)) y‖
          ≤ ‖e2SmulCLM 1‖ * (‖y‖ ^ k * ‖iteratedFDeriv ℝ n h1 y‖) := by
            rw [mul_left_comm]; gcongr
        _ ≤ ‖e2SmulCLM 1‖ * (C0 * s0.sup (schwartzSeminormFamily ℝ E3 ℝ) _) := by gcongr
        _ ≤ ‖e2SmulCLM 1‖ * (C0 * (C2 * s2.sup (schwartzSeminormFamily ℝ E3 ℝ) φ)) := by
            gcongr; exact hL2 φ
        _ ≤ ‖e2SmulCLM 1‖ * (C0 * (C2 * (s1 ∪ s2).sup (schwartzSeminormFamily ℝ E3 ℝ) φ)) := by gcongr
        _ = ‖e2SmulCLM 1‖ * (C0 * C2) * (s1 ∪ s2).sup (schwartzSeminormFamily ℝ E3 ℝ) φ := by ring
    calc
      ‖y‖ ^ k * ‖(iteratedFDeriv ℝ n (fun y => e2SmulCLM 0 (h0 y)) +
            iteratedFDeriv ℝ n (fun y => e2SmulCLM 1 (h1 y))) y‖
        ≤ ‖y‖ ^ k * (‖iteratedFDeriv ℝ n (fun y => e2SmulCLM 0 (h0 y)) y‖ +
            ‖iteratedFDeriv ℝ n (fun y => e2SmulCLM 1 (h1 y)) y‖) := by
          gcongr; exact norm_add_le _ _
      _ = ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => e2SmulCLM 0 (h0 y)) y‖ +
            ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => e2SmulCLM 1 (h1 y)) y‖ := mul_add _ _ _
      _ ≤ M * (s1 ∪ s2).sup (schwartzSeminormFamily ℝ E3 ℝ) φ := by
          dsimp [M]; linarith [hterm0, hterm1]

noncomputable def sliceIntegralCLM : 𝓢(E3, ℝ) →L[ℝ] 𝓢(E2, ℝ) :=
  SchwartzMap.mkCLM (fun φ y => ∫ t : ℝ, φ (t, y))
    (fun φ ψ y => integral_add (integrable_slice φ y) (integrable_slice ψ y))
    (fun a φ y => integral_smul a (fun t => φ (t, y)))
    (fun φ => contDiff_infty.mpr fun n => sliceIntegral_contDiff n φ)
    (fun ⟨k, n⟩ => sliceIntegral_bound n k)

lemma sliceIntegralCLM_apply (φ : 𝓢(E3, ℝ)) (y : E2) :
    sliceIntegralCLM φ y = ∫ t : ℝ, φ (t, y) := rfl

/-! ### Tensor product with `chi` : `tensChiCLM : 𝓢(E2, ℝ) →L[ℝ] 𝓢(E3, ℝ)` -/

noncomputable def tensChiCLM : 𝓢(E2, ℝ) →L[ℝ] 𝓢(E3, ℝ) :=
  SchwartzMap.mkCLM (fun ψ (p : E3) => chi p.1 * ψ p.2)
    (fun ψ₁ ψ₂ p => by simp [mul_add])
    (fun a ψ p => by simp [smul_eq_mul]; ring)
    (fun ψ => ((chi.smooth ⊤).comp contDiff_fst).mul ((ψ.smooth ⊤).comp contDiff_snd))
    (fun ⟨k, n⟩ => by
      let C_chi : ℕ → ℕ → ℝ := fun a b => SchwartzMap.seminorm ℝ a b chi
      let K : ℝ := 2 ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (C_chi k i + C_chi 0 i)
      refine ⟨Finset.Iic (k, n), K, by positivity, fun ψ p => ?_⟩
      have hmul := norm_iteratedFDeriv_mul_le (chi.smooth'.comp contDiff_fst)
        (ψ.smooth'.comp contDiff_snd) p (n := n) (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
      have hfst : ∀ i : ℕ, ‖iteratedFDeriv ℝ i (fun q : E3 => chi q.1) p‖ ≤
          ‖iteratedFDeriv ℝ i chi p.1‖ := by
        intro i
        have hcomp : iteratedFDeriv ℝ i (⇑chi ∘ ⇑(ContinuousLinearMap.fst ℝ ℝ E2)) p =
            (iteratedFDeriv ℝ i (⇑chi) (ContinuousLinearMap.fst ℝ ℝ E2 p)).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.fst ℝ ℝ E2) :=
          (ContinuousLinearMap.fst ℝ ℝ E2).iteratedFDeriv_comp_right
            chi.smooth' p (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤))
        rw [show (fun q : E3 => chi q.1) = (chi ∘ ContinuousLinearMap.fst ℝ ℝ E2) from rfl, hcomp]
        have hnorm_fst : ‖ContinuousLinearMap.fst ℝ ℝ E2‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            rw [one_mul]; exact le_max_left ‖v.1‖ ‖v.2‖
        calc
          ‖(iteratedFDeriv ℝ i chi p.1).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.fst ℝ ℝ E2)‖
            ≤ ‖iteratedFDeriv ℝ i chi p.1‖ *
                ∏ _ : Fin i, ‖ContinuousLinearMap.fst ℝ ℝ E2‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ ‖iteratedFDeriv ℝ i chi p.1‖ * 1 := by
              gcongr; exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hnorm_fst
          _ = ‖iteratedFDeriv ℝ i chi p.1‖ := mul_one _
      have hsnd : ∀ m : ℕ, ‖iteratedFDeriv ℝ m (fun q : E3 => ψ q.2) p‖ ≤
          ‖iteratedFDeriv ℝ m ψ p.2‖ := by
        intro m
        have hcomp : iteratedFDeriv ℝ m (⇑ψ ∘ ⇑(ContinuousLinearMap.snd ℝ ℝ E2)) p =
            (iteratedFDeriv ℝ m (⇑ψ) (ContinuousLinearMap.snd ℝ ℝ E2 p)).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.snd ℝ ℝ E2) :=
          (ContinuousLinearMap.snd ℝ ℝ E2).iteratedFDeriv_comp_right
            ψ.smooth' p (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
        rw [show (fun q : E3 => ψ q.2) = (ψ ∘ ContinuousLinearMap.snd ℝ ℝ E2) from rfl, hcomp]
        have hnorm_snd : ‖ContinuousLinearMap.snd ℝ ℝ E2‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            rw [one_mul]; exact le_max_right ‖v.1‖ ‖v.2‖
        calc
          ‖(iteratedFDeriv ℝ m ψ p.2).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.snd ℝ ℝ E2)‖
            ≤ ‖iteratedFDeriv ℝ m ψ p.2‖ *
                ∏ _ : Fin m, ‖ContinuousLinearMap.snd ℝ ℝ E2‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ ‖iteratedFDeriv ℝ m ψ p.2‖ * 1 := by
              gcongr; exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hnorm_snd
          _ = ‖iteratedFDeriv ℝ m ψ p.2‖ := mul_one _
      have hp : ‖p‖ ^ k ≤ 2 ^ k * (‖p.1‖ ^ k + ‖p.2‖ ^ k) := by
        have h1 : ‖p‖ ^ k ≤ ‖p.1‖ ^ k + ‖p.2‖ ^ k := by
          rcases max_choice ‖p.1‖ ‖p.2‖ with h | h <;> rw [Prod.norm_def, h]
          · exact le_add_of_nonneg_right (by positivity)
          · exact le_add_of_nonneg_left (by positivity)
        calc
          ‖p‖ ^ k ≤ ‖p.1‖ ^ k + ‖p.2‖ ^ k := h1
          _ = 1 * (‖p.1‖ ^ k + ‖p.2‖ ^ k) := (one_mul _).symm
          _ ≤ 2 ^ k * (‖p.1‖ ^ k + ‖p.2‖ ^ k) := by
            gcongr; exact one_le_pow₀ (by norm_num)
      calc
        ‖p‖ ^ k * ‖iteratedFDeriv ℝ n (fun q : E3 => chi q.1 * ψ q.2) p‖
          ≤ 2 ^ k * (‖p.1‖ ^ k + ‖p.2‖ ^ k) * ∑ i ∈ Finset.range (n + 1),
              (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i chi p.1‖ * ‖iteratedFDeriv ℝ (n - i) ψ p.2‖ := by
            gcongr
            refine hmul.trans (Finset.sum_le_sum fun i _ => ?_)
            gcongr; exact hfst i; exact hsnd (n - i)
        _ = 2 ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
              ((‖p.1‖ ^ k * ‖iteratedFDeriv ℝ i chi p.1‖) * ‖iteratedFDeriv ℝ (n - i) ψ p.2‖ +
               ‖iteratedFDeriv ℝ i chi p.1‖ * (‖p.2‖ ^ k * ‖iteratedFDeriv ℝ (n - i) ψ p.2‖)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
        _ ≤ 2 ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
              (C_chi k i * (Finset.Iic (k, n)).sup (schwartzSeminormFamily ℝ E2 ℝ) ψ +
               C_chi 0 i * (Finset.Iic (k, n)).sup (schwartzSeminormFamily ℝ E2 ℝ) ψ) := by
            gcongr with i hi
            · exact chi.le_seminorm ℝ k i p.1
            · have hle := ψ.norm_iteratedFDeriv_le_seminorm ℝ (n - i) p.2
              have hm : (0, n - i) ∈ Finset.Iic (k, n) :=
                Finset.mem_Iic.2 ⟨Nat.zero_le k, Nat.sub_le n i⟩
              exact hle.trans (Seminorm.le_def.1 (Finset.le_sup (f := schwartzSeminormFamily ℝ E2 ℝ) hm) ψ)
            · exact chi.norm_iteratedFDeriv_le_seminorm ℝ i p.1
            · have hle := ψ.le_seminorm ℝ k (n - i) p.2
              have hm : (k, n - i) ∈ Finset.Iic (k, n) :=
                Finset.mem_Iic.2 ⟨le_rfl, Nat.sub_le n i⟩
              exact hle.trans (Seminorm.le_def.1 (Finset.le_sup (f := schwartzSeminormFamily ℝ E2 ℝ) hm) ψ)
        _ = K * (Finset.Iic (k, n)).sup (schwartzSeminormFamily ℝ E2 ℝ) ψ := by
            dsimp [K]
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring)

lemma tensChiCLM_apply (ψ : 𝓢(E2, ℝ)) (p : E3) : tensChiCLM ψ p = chi p.1 * ψ p.2 := rfl

noncomputable def projCLM : 𝓢(E3, ℝ) →L[ℝ] 𝓢(E3, ℝ) :=
  tensChiCLM.comp sliceIntegralCLM

noncomputable def QCLM : 𝓢(E3, ℝ) →L[ℝ] 𝓢(E3, ℝ) :=
  ContinuousLinearMap.id ℝ 𝓢(E3, ℝ) - projCLM

lemma sliceIntegral_projCLM (φ : 𝓢(E3, ℝ)) :
    sliceIntegralCLM (projCLM φ) = sliceIntegralCLM φ := by
  ext y
  change (∫ t : ℝ, chi t * sliceIntegralCLM φ y) = sliceIntegralCLM φ y
  rw [integral_mul_const, integral_chi, one_mul]

lemma sliceIntegral_QCLM (φ : 𝓢(E3, ℝ)) :
    sliceIntegralCLM (QCLM φ) = 0 := by
  simp [QCLM, map_sub, sliceIntegral_projCLM]

lemma integral_QCLM_eq_zero (φ : 𝓢(E3, ℝ)) (y : E2) :
    ∫ t : ℝ, QCLM φ (t, y) = 0 := by
  have h := congr_fun (congr_arg DFunLike.coe (sliceIntegral_QCLM φ)) y
  simpa [sliceIntegralCLM_apply] using h

/-! ### Antiderivative `P : 𝓢(E3, ℝ) →L[ℝ] 𝓢(E3, ℝ)` -/

lemma integral_Iic_eq_neg_Ici {g : ℝ → ℝ} (hg : Integrable g) (hz : ∫ t : ℝ, g t = 0) (s : ℝ) :
    ∫ t in Set.Iic s, g t = - ∫ t in Set.Ici s, g t := by
  have hcompl : (Set.Iic s)ᶜ = Set.Ioi s := by ext t; simp
  have h1 : (∫ t in Set.Iic s, g t) + (∫ t in Set.Ioi s, g t) = ∫ t : ℝ, g t := by
    rw [← hcompl]; exact integral_add_compl measurableSet_Iic hg
  have h2 : ∫ t in Set.Ioi s, g t = ∫ t in Set.Ici s, g t :=
    setIntegral_congr_set Ioi_ae_eq_Ici
  rw [h2, hz] at h1
  linarith

lemma antideriv_norm_le (φ : 𝓢(E3, ℝ)) (k : ℕ) (p : E3) :
    ‖p‖ ^ k * ‖∫ t in Set.Iic p.1, QCLM φ (t, p.2)‖ ≤
      Real.pi * 2 ^ (k + 2) * (Finset.Iic (k + 2, 0)).sup (schwartzSeminormFamily ℝ E3 ℝ) (QCLM φ) := by
  let ψ := QCLM φ
  let C : ℝ := 2 ^ (k + 2) * (Finset.Iic (k + 2, 0)).sup (schwartzSeminormFamily ℝ E3 ℝ) ψ
  have h3 : ∫ t : ℝ, ‖(t, p.2)‖ ^ k * ‖ψ (t, p.2)‖ ≤ Real.pi * 2 ^ (k + 2) *
      (Finset.Iic (k + 2, 0)).sup (schwartzSeminormFamily ℝ E3 ℝ) ψ := by
    have hC : ∫ t : ℝ, (1 + t ^ 2)⁻¹ * C = Real.pi * C := by
      rw [integral_mul_const, integral_univ_inv_one_add_sq]
    rw [← show Real.pi * C = Real.pi * 2 ^ (k + 2) * _ by dsimp [C]; ring, ← hC]
    exact integral_mono (integrable_norm_pow_slice ψ k p.2) (integrable_inv_one_add_sq.mul_const C)
      fun t => schwartz_slice_bound ψ k t p.2
  rcases le_or_gt p.1 0 with hle | hgt
  · have hbound : ∀ t ∈ Set.Iic p.1, ‖p‖ ^ k ≤ ‖(t, p.2)‖ ^ k := by
      intro t ht
      have hts : |p.1| ≤ |t| := by
        rw [abs_of_nonpos hle, abs_of_nonpos (ht.trans hle)]; linarith [Set.mem_Iic.mp ht]
      exact pow_le_pow_left₀ (norm_nonneg p)
        (max_le (hts.trans (le_max_left ‖t‖ ‖p.2‖)) (le_max_right ‖t‖ ‖p.2‖)) k
    have hint : Integrable (fun t : ℝ => ψ (t, p.2)) := integrable_slice ψ p.2
    have h1 : ‖p‖ ^ k * ‖∫ t in Set.Iic p.1, ψ (t, p.2)‖ ≤
        ∫ t in Set.Iic p.1, ‖(t, p.2)‖ ^ k * ‖ψ (t, p.2)‖ := by
      calc
        ‖p‖ ^ k * ‖∫ t in Set.Iic p.1, ψ (t, p.2)‖
          ≤ ‖p‖ ^ k * ∫ t in Set.Iic p.1, ‖ψ (t, p.2)‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
        _ = ∫ t in Set.Iic p.1, ‖p‖ ^ k * ‖ψ (t, p.2)‖ := (integral_const_mul _ _).symm
        _ ≤ ∫ t in Set.Iic p.1, ‖(t, p.2)‖ ^ k * ‖ψ (t, p.2)‖ := by
            apply setIntegral_mono_on (hint.integrableOn.norm.const_mul _)
              (integrable_norm_pow_slice ψ k p.2).integrableOn measurableSet_Iic
            intro t ht; exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
    have h2 : ∫ t in Set.Iic p.1, ‖(t, p.2)‖ ^ k * ‖ψ (t, p.2)‖ ≤
        ∫ t : ℝ, ‖(t, p.2)‖ ^ k * ‖ψ (t, p.2)‖ :=
      setIntegral_le_integral (integrable_norm_pow_slice ψ k p.2)
        (Filter.Eventually.of_forall fun t => by positivity)
    exact h1.trans (h2.trans h3)
  · rw [integral_Iic_eq_neg_Ici (integrable_slice ψ p.2) (integral_QCLM_eq_zero φ p.2) p.1, norm_neg]
    have hbound : ∀ t ∈ Set.Ici p.1, ‖p‖ ^ k ≤ ‖(t, p.2)‖ ^ k := by
      intro t ht
      have hts : |p.1| ≤ |t| := by
        rw [abs_of_pos hgt, abs_of_pos (lt_of_lt_of_le hgt ht)]; exact Set.mem_Ici.mp ht
      exact pow_le_pow_left₀ (norm_nonneg p)
        (max_le (hts.trans (le_max_left ‖t‖ ‖p.2‖)) (le_max_right ‖t‖ ‖p.2‖)) k
    have hint : Integrable (fun t : ℝ => ψ (t, p.2)) := integrable_slice ψ p.2
    have h1 : ‖p‖ ^ k * ‖∫ t in Set.Ici p.1, ψ (t, p.2)‖ ≤
        ∫ t in Set.Ici p.1, ‖(t, p.2)‖ ^ k * ‖ψ (t, p.2)‖ := by
      calc
        ‖p‖ ^ k * ‖∫ t in Set.Ici p.1, ψ (t, p.2)‖
          ≤ ‖p‖ ^ k * ∫ t in Set.Ici p.1, ‖ψ (t, p.2)‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
        _ = ∫ t in Set.Ici p.1, ‖p‖ ^ k * ‖ψ (t, p.2)‖ := (integral_const_mul _ _).symm
        _ ≤ ∫ t in Set.Ici p.1, ‖(t, p.2)‖ ^ k * ‖ψ (t, p.2)‖ := by
            apply setIntegral_mono_on (hint.integrableOn.norm.const_mul _)
              (integrable_norm_pow_slice ψ k p.2).integrableOn measurableSet_Ici
            intro t ht; exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
    have h2 : ∫ t in Set.Ici p.1, ‖(t, p.2)‖ ^ k * ‖ψ (t, p.2)‖ ≤
        ∫ t : ℝ, ‖(t, p.2)‖ ^ k * ‖ψ (t, p.2)‖ :=
      setIntegral_le_integral (integrable_norm_pow_slice ψ k p.2)
        (Filter.Eventually.of_forall fun t => by positivity)
    exact h1.trans (h2.trans h3)

lemma hasFDerivAt_Iic_param (φ : 𝓢(E3, ℝ)) (s : ℝ) (y₀ : E2) :
    HasFDerivAt (fun y : E2 => ∫ t in Set.Iic s, φ (t, y))
      (∫ t in Set.Iic s, (fderiv ℝ φ (t, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ E2)) y₀ := by
  let μ : Measure ℝ := volume.restrict (Set.Iic s)
  let F : E2 → ℝ → ℝ := fun y t => φ (t, y)
  let F' : E2 → ℝ → (E2 →L[ℝ] ℝ) :=
    fun y t => (fderiv ℝ φ (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E2)
  let ψ : 𝓢(E3, E3 →L[ℝ] ℝ) := SchwartzMap.fderivCLM ℝ E3 ℝ φ
  let M : ℝ := 2 ^ 2 * (Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℝ E3 (E3 →L[ℝ] ℝ)) ψ
  let bound : ℝ → ℝ := fun t => (1 + t ^ 2)⁻¹ * M
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (F := F) (F' := F') (bound := bound)
    (s := univ) Filter.univ_mem ?_ (integrable_slice φ y₀).integrableOn ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun y =>
      (φ.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · exact (((ContinuousLinearMap.compL ℝ E2 E3 ℝ).flip (ContinuousLinearMap.inr ℝ ℝ E2)).continuous.comp
      (ψ.continuous.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t y _ => ?_
    have hnorm : ‖F' y t‖ ≤ ‖fderiv ℝ φ (t, y)‖ * ‖ContinuousLinearMap.inr ℝ ℝ E2‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have hinr : ‖ContinuousLinearMap.inr ℝ ℝ E2‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      simp [Prod.norm_def]
    have hbd : ‖fderiv ℝ φ (t, y)‖ ≤ bound t := by
      have hpos : 0 < 1 + t ^ 2 := by positivity
      dsimp [bound, M]
      rw [inv_mul_eq_div, le_div_iff₀ hpos]
      have h1 : 1 + t ^ 2 ≤ (1 + ‖(t, y)‖) ^ 2 := by
        have ht : |t| ≤ ‖(t, y)‖ := by simp [Real.norm_eq_abs]
        nlinarith [abs_nonneg t, sq_abs t, norm_nonneg (t, y)]
      have h3 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2, 0))
        (k := 2) (n := 0) le_rfl le_rfl ψ (t, y)
      rw [norm_iteratedFDeriv_zero] at h3
      change (1 + ‖(t, y)‖) ^ 2 * ‖fderiv ℝ φ (t, y)‖ ≤
        2 ^ 2 * (Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℝ E3 (E3 →L[ℝ] ℝ)) ψ at h3
      calc
        ‖fderiv ℝ φ (t, y)‖ * (1 + t ^ 2) ≤ ‖fderiv ℝ φ (t, y)‖ * (1 + ‖(t, y)‖) ^ 2 := by gcongr
        _ = (1 + ‖(t, y)‖) ^ 2 * ‖fderiv ℝ φ (t, y)‖ := by ring
        _ ≤ _ := h3
    calc
      ‖F' y t‖ ≤ ‖fderiv ℝ φ (t, y)‖ * ‖ContinuousLinearMap.inr ℝ ℝ E2‖ := hnorm
      _ ≤ ‖fderiv ℝ φ (t, y)‖ * 1 := by gcongr
      _ = ‖fderiv ℝ φ (t, y)‖ := mul_one _
      _ ≤ bound t := hbd
  · exact (integrable_inv_one_add_sq.mul_const M).integrableOn
  · refine Filter.Eventually.of_forall fun t y _ => ?_
    have h1 : HasFDerivAt (fun z : E2 => (t, z)) (ContinuousLinearMap.inr ℝ ℝ E2) y :=
      (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
    exact (φ.differentiableAt.hasFDerivAt).comp y h1

lemma lineDeriv_comm_sliceIntegral (φ : 𝓢(E3, ℝ)) (v : E2) :
    sliceIntegralCLM (dE3 (0, v) φ) = dE2 v (sliceIntegralCLM φ) := by
  ext y
  change (∫ t : ℝ, dE3 (0, v) φ (t, y)) = (∂_{v} (sliceIntegralCLM φ)) y
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact (fderiv_sliceIntegral_apply φ y v).symm

lemma lineDeriv_comm_tensChi (ψ : 𝓢(E2, ℝ)) (v : E2) :
    tensChiCLM (dE2 v ψ) = dE3 (0, v) (tensChiCLM ψ) := by
  ext ⟨s, y⟩
  change tensChiCLM (∂_{v} ψ) (s, y) = (∂_{((0 : ℝ), v)} (tensChiCLM ψ)) (s, y)
  rw [tensChiCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h1 : HasFDerivAt (fun p : E3 => chi p.1)
      ((fderiv ℝ chi s).comp (ContinuousLinearMap.fst ℝ ℝ E2)) (s, y) :=
    (chi.differentiableAt.hasFDerivAt).comp (s, y)
      (ContinuousLinearMap.fst ℝ ℝ E2).hasFDerivAt
  have h2 : HasFDerivAt (fun p : E3 => ψ p.2)
      ((fderiv ℝ ψ y).comp (ContinuousLinearMap.snd ℝ ℝ E2)) (s, y) :=
    (ψ.differentiableAt.hasFDerivAt).comp (s, y)
      (ContinuousLinearMap.snd ℝ ℝ E2).hasFDerivAt
  have hd := h1.mul h2
  change chi s * fderiv ℝ ψ y v =
    fderiv ℝ ((fun p : E3 => chi p.1) * (fun p : E3 => ψ p.2)) (s, y) (0, v)
  rw [hd.fderiv]
  simp [smul_eq_mul]

lemma lineDeriv_comm_QCLM (φ : 𝓢(E3, ℝ)) (v : E2) :
    QCLM (dE3 (0, v) φ) = dE3 (0, v) (QCLM φ) := by
  simp only [QCLM, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, map_sub]
  congr 1
  simp only [projCLM, ContinuousLinearMap.comp_apply, lineDeriv_comm_sliceIntegral,
    lineDeriv_comm_tensChi]

lemma hasFDerivAt_antideriv (φ : 𝓢(E3, ℝ)) (p₀ : E3) :
    HasFDerivAt (fun p : E3 => ∫ t in Set.Iic p.1, QCLM φ (t, p.2))
      ((QCLM φ p₀) • ContinuousLinearMap.fst ℝ ℝ E2 +
        (∫ t in Set.Iic p₀.1, (fderiv ℝ (QCLM φ) (t, p₀.2)).comp
          (ContinuousLinearMap.inr ℝ ℝ E2)).comp (ContinuousLinearMap.snd ℝ ℝ E2)) p₀ := by
  let ψ := QCLM φ
  let F : E3 → ℝ := fun p => ∫ t in Set.Iic p.1, ψ (t, p.2)
  let L2 : E2 →L[ℝ] ℝ :=
    ∫ t in Set.Iic p₀.1, (fderiv ℝ ψ (t, p₀.2)).comp (ContinuousLinearMap.inr ℝ ℝ E2)
  let L : E3 →L[ℝ] ℝ := (ψ p₀) • ContinuousLinearMap.fst ℝ ℝ E2 + L2.comp (ContinuousLinearMap.snd ℝ ℝ E2)
  have hL2 : HasFDerivAt (fun y : E2 => ∫ t in Set.Iic p₀.1, ψ (t, y)) L2 p₀.2 :=
    hasFDerivAt_Iic_param ψ p₀.1 p₀.2
  change HasFDerivAt F L p₀
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hc2 : 0 < c / 2 := half_pos hc
  have hcont : ContinuousAt (fun p : E3 => ψ p) p₀ := ψ.continuous.continuousAt
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.continuousAt_iff.mp hcont (c / 2) hc2
  have hL2_o := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hL2) hc2
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.mem_nhds_iff.mp hL2_o
  refine Metric.mem_nhds_iff.mpr ⟨min δ1 δ2, lt_min hδ1_pos hδ2_pos, fun h hh => ?_⟩
  have hh2 : ‖h.2‖ < δ2 := lt_of_le_of_lt (le_max_right _ _)
    (lt_of_lt_of_le (mem_ball_zero_iff.mp hh) (min_le_right _ _))
  have hterm1 : ‖F (p₀ + h) - F (p₀.1, p₀.2 + h.2) - h.1 * ψ p₀‖ ≤ (c / 2) * ‖h.1‖ := by
    have hdiff : F (p₀ + h) - F (p₀.1, p₀.2 + h.2) =
        ∫ t in p₀.1..(p₀.1 + h.1), ψ (t, p₀.2 + h.2) :=
      intervalIntegral.integral_Iic_sub_Iic
        (integrable_slice ψ (p₀.2 + h.2)).integrableOn
        (integrable_slice ψ (p₀.2 + h.2)).integrableOn
    have hconst : h.1 * ψ p₀ = ∫ _ in p₀.1..(p₀.1 + h.1), ψ p₀ := by
      simp [intervalIntegral.integral_const, sub_add_cancel_left]
    rw [hdiff, hconst, ← intervalIntegral.integral_sub
      (integrable_slice ψ (p₀.2 + h.2)).intervalIntegrable
      (intervalIntegrable_const : IntervalIntegrable (fun _ => ψ p₀) volume p₀.1 (p₀.1 + h.1))]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := c / 2) ?_).trans_eq
      (by simp [Real.norm_eq_abs, add_sub_cancel_left])
    intro t ht
    have ht_dist : dist (t, p₀.2 + h.2) p₀ < δ1 := by
      rw [Prod.dist_eq]
      have ht1 : dist t p₀.1 ≤ |h.1| := by
        rw [Real.dist_eq, abs_le]
        rcases Set.mem_uIoc.mp ht with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;>
          exact ⟨by linarith [abs_nonneg h.1, le_abs_self h.1, neg_abs_le h.1],
                 by linarith [abs_nonneg h.1, le_abs_self h.1, neg_abs_le h.1]⟩
      have ht1' : dist t p₀.1 < δ1 :=
        lt_of_le_of_lt (ht1.trans (le_max_left ‖h.1‖ ‖h.2‖))
          (lt_of_lt_of_le (mem_ball_zero_iff.mp hh) (min_le_left _ _))
      have ht2 : dist (p₀.2 + h.2) p₀.2 < δ1 := by
        simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_right ‖h.1‖ ‖h.2‖)
          (lt_of_lt_of_le (mem_ball_zero_iff.mp hh) (min_le_left _ _))
      exact max_lt ht1' ht2
    exact (hδ1 ht_dist).le
  have hterm2 : ‖F (p₀.1, p₀.2 + h.2) - F p₀ - L2 h.2‖ ≤ (c / 2) * ‖h.2‖ := by
    by_cases hz : h.2 = 0
    · simp [F, hz]
    · have := hδ2 (mem_ball_zero_iff.mpr hh2)
      simpa [F] using this
  have hsplit : F (p₀ + h) - F p₀ - L h =
      (F (p₀ + h) - F (p₀.1, p₀.2 + h.2) - h.1 * ψ p₀) +
        (F (p₀.1, p₀.2 + h.2) - F p₀ - L2 h.2) := by
    dsimp [L]; simp [smul_eq_mul]; ring
  dsimp only
  change ‖F (p₀ + h) - F p₀ - L h‖ ≤ c * ‖h‖
  rw [hsplit]
  calc
    ‖(F (p₀ + h) - F (p₀.1, p₀.2 + h.2) - h.1 * ψ p₀) +
        (F (p₀.1, p₀.2 + h.2) - F p₀ - L2 h.2)‖
      ≤ ‖F (p₀ + h) - F (p₀.1, p₀.2 + h.2) - h.1 * ψ p₀‖ +
          ‖F (p₀.1, p₀.2 + h.2) - F p₀ - L2 h.2‖ := norm_add_le _ _
    _ ≤ (c / 2) * ‖h.1‖ + (c / 2) * ‖h.2‖ := add_le_add hterm1 hterm2
    _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := by
        gcongr; exact le_max_left _ _; exact le_max_right _ _
    _ = c * ‖h‖ := by ring

lemma fderiv_antideriv_apply (φ : 𝓢(E3, ℝ)) (p : E3) (w : E3) :
    fderiv ℝ (fun q : E3 => ∫ t in Set.Iic q.1, QCLM φ (t, q.2)) p w =
      w.1 * QCLM φ p +
        ∫ t in Set.Iic p.1, QCLM (dE3 (0, w.2) φ) (t, p.2) := by
  rw [(hasFDerivAt_antideriv φ p).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [mul_comm (QCLM φ p) w.1]
  congr 1
  let compCLM : (E3 →L[ℝ] ℝ) →L[ℝ] (E2 →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E2 E3 ℝ).flip (ContinuousLinearMap.inr ℝ ℝ E2)
  have hint : Integrable (fun t : ℝ => compCLM (fderiv ℝ (QCLM φ) (t, p.2)))
      (volume.restrict (Set.Iic p.1)) :=
    (compCLM.integrable_comp (integrable_fderiv_slice (QCLM φ) p.2)).integrableOn
  change (∫ t in Set.Iic p.1, compCLM (fderiv ℝ (QCLM φ) (t, p.2))) w.2 = _
  rw [ContinuousLinearMap.integral_apply hint w.2]
  congr 1; ext t
  change fderiv ℝ (QCLM φ) (t, p.2) (0, w.2) = QCLM (dE3 (0, w.2) φ) (t, p.2)
  rw [← SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact congr_fun (congr_arg DFunLike.coe (lineDeriv_comm_QCLM φ w.2).symm) (t, p.2)

noncomputable def e3Basis : Fin 3 → E3 := ![(1, (0, 0)), (0, (1, 0)), (0, (0, 1))]
noncomputable def e3Dual : Fin 3 → (E3 →L[ℝ] ℝ) :=
  ![ContinuousLinearMap.fst ℝ ℝ E2,
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ E2),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ E2)]
noncomputable def e3SmulCLM (j : Fin 3) : ℝ →L[ℝ] (E3 →L[ℝ] ℝ) :=
  (1 : ℝ →L[ℝ] ℝ).smulRight (e3Dual j)

lemma e3_fderiv_decomp {g : E3 → ℝ} (hg : Differentiable ℝ g) :
    fderiv ℝ g = fun p => e3SmulCLM 0 (fderiv ℝ g p (e3Basis 0)) +
      (e3SmulCLM 1 (fderiv ℝ g p (e3Basis 1)) + e3SmulCLM 2 (fderiv ℝ g p (e3Basis 2))) := by
  funext p
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.add_apply, e3SmulCLM, e3Dual, e3Basis,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hv : v = v.1 • (1, ((0 : ℝ), (0 : ℝ))) + v.2.1 • (0, ((1 : ℝ), (0 : ℝ))) +
      v.2.2 • (0, ((0 : ℝ), (1 : ℝ))) := by ext <;> simp
  conv_lhs => rw [hv, (fderiv ℝ g p).map_add, (fderiv ℝ g p).map_add,
    (fderiv ℝ g p).map_smul, (fderiv ℝ g p).map_smul, (fderiv ℝ g p).map_smul]
  simp [smul_eq_mul, mul_comm, add_assoc]

lemma antideriv_contDiff : ∀ (n : ℕ) (φ : 𝓢(E3, ℝ)),
    ContDiff ℝ n (fun p : E3 => ∫ t in Set.Iic p.1, QCLM φ (t, p.2)) := by
  intro n
  induction n with
  | zero =>
    intro φ
    simp only [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun p => (hasFDerivAt_antideriv φ p).continuousAt
  | succ n ih =>
    intro φ
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun p => (hasFDerivAt_antideriv φ p).differentiableAt, fun h => by simp at h, fun w => ?_⟩
    have hfun : (fun p : E3 => fderiv ℝ (fun q : E3 => ∫ t in Set.Iic q.1, QCLM φ (t, q.2)) p w) =
        fun p : E3 => w.1 * QCLM φ p +
          ∫ t in Set.Iic p.1, QCLM (dE3 (0, w.2) φ) (t, p.2) := by
      ext p; exact fderiv_antideriv_apply φ p w
    rw [hfun]
    exact (contDiff_const.mul ((QCLM φ).smooth (n : ℕ))).add (ih (dE3 (0, w.2) φ))

lemma antideriv_bound : ∀ (n k : ℕ), ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
    ∀ (φ : 𝓢(E3, ℝ)) (p : E3),
      ‖p‖ ^ k * ‖iteratedFDeriv ℝ n (fun q : E3 => ∫ t in Set.Iic q.1, QCLM φ (t, q.2)) p‖ ≤
        C * s.sup (schwartzSeminormFamily ℝ E3 ℝ) φ := by
  intro n
  induction n with
  | zero =>
    intro k
    obtain ⟨sQ, CQ, hCQ, hQ⟩ := clm_seminorm_bound QCLM (Finset.Iic (k + 2, 0))
    refine ⟨sQ, Real.pi * 2 ^ (k + 2) * CQ, by positivity, fun φ p => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    calc
      ‖p‖ ^ k * ‖∫ t in Set.Iic p.1, QCLM φ (t, p.2)‖
        ≤ Real.pi * 2 ^ (k + 2) * (Finset.Iic (k + 2, 0)).sup (schwartzSeminormFamily ℝ E3 ℝ) (QCLM φ) :=
          antideriv_norm_le φ k p
      _ ≤ Real.pi * 2 ^ (k + 2) * (CQ * sQ.sup (schwartzSeminormFamily ℝ E3 ℝ) φ) := by
          gcongr; exact hQ φ
      _ = Real.pi * 2 ^ (k + 2) * CQ * sQ.sup (schwartzSeminormFamily ℝ E3 ℝ) φ := by ring
  | succ n ih =>
    intro k
    obtain ⟨sB, CB, hCB, hbd⟩ := ih k
    obtain ⟨sQ, CQ, hCQ, hQ⟩ := clm_seminorm_bound QCLM (Finset.Iic (k, n))
    obtain ⟨s1, C1, hC1, hL1⟩ := clm_seminorm_bound (dE3 (0, (1, 0))) sB
    obtain ⟨s2, C2, hC2, hL2⟩ := clm_seminorm_bound (dE3 (0, (0, 1))) sB
    let M : ℝ := ‖e3SmulCLM 0‖ * CQ + ‖e3SmulCLM 1‖ * (CB * C1) + ‖e3SmulCLM 2‖ * (CB * C2)
    refine ⟨sQ ∪ (s1 ∪ s2), M, by positivity, fun φ p => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    rw [e3_fderiv_decomp (fun q => (hasFDerivAt_antideriv φ q).differentiableAt)]
    let g0 : E3 → ℝ := fun q => QCLM φ q
    let g1 : E3 → ℝ := fun q => ∫ t in Set.Iic q.1, QCLM (dE3 (0, (1, 0)) φ) (t, q.2)
    let g2 : E3 → ℝ := fun q => ∫ t in Set.Iic q.1, QCLM (dE3 (0, (0, 1)) φ) (t, q.2)
    have hg0 : ContDiff ℝ n g0 := (QCLM φ).smooth (n : ℕ)
    have hg1 : ContDiff ℝ n g1 := antideriv_contDiff n _
    have hg2 : ContDiff ℝ n g2 := antideriv_contDiff n _
    have heq : (fun p : E3 => e3SmulCLM 0 (fderiv ℝ (fun q => ∫ t in Set.Iic q.1, QCLM φ (t, q.2)) p (e3Basis 0)) +
          (e3SmulCLM 1 (fderiv ℝ (fun q => ∫ t in Set.Iic q.1, QCLM φ (t, q.2)) p (e3Basis 1)) +
           e3SmulCLM 2 (fderiv ℝ (fun q => ∫ t in Set.Iic q.1, QCLM φ (t, q.2)) p (e3Basis 2)))) =
        (fun p : E3 => e3SmulCLM 0 (g0 p)) +
          ((fun p : E3 => e3SmulCLM 1 (g1 p)) + (fun p : E3 => e3SmulCLM 2 (g2 p))) := by
      funext p; apply ContinuousLinearMap.ext; intro v
      have h0 : fderiv ℝ (fun q : E3 => ∫ t in Set.Iic q.1, QCLM φ (t, q.2)) p (e3Basis 0) = g0 p := by
        rw [fderiv_antideriv_apply]; simp only [e3Basis, g0, Matrix.cons_val_zero, one_mul]
        have hd0 : dE3 ((0 : ℝ), (0 : E2)) = 0 := by
          rw [← Prod.zero_eq_mk]
          ext ψ q
          simp [dE3, SchwartzMap.lineDerivOpCLM_eq]
        have h0_arg : ((0 : ℝ), ((0 : ℝ), (0 : ℝ))) = ((0 : ℝ), (0 : E2)) := rfl
        rw [h0_arg, hd0]
        simp
      have h1 : fderiv ℝ (fun q : E3 => ∫ t in Set.Iic q.1, QCLM φ (t, q.2)) p (e3Basis 1) = g1 p := by
        rw [fderiv_antideriv_apply]; simp [e3Basis, g1]
      have h2 : fderiv ℝ (fun q : E3 => ∫ t in Set.Iic q.1, QCLM φ (t, q.2)) p (e3Basis 2) = g2 p := by
        rw [fderiv_antideriv_apply]; simp [e3Basis, g2]
      simp [h0, h1, h2]
    rw [heq,
      iteratedFDeriv_add (f := fun p : E3 => e3SmulCLM 0 (g0 p))
        (g := (fun p : E3 => e3SmulCLM 1 (g1 p)) + (fun p : E3 => e3SmulCLM 2 (g2 p)))
        ((e3SmulCLM 0).contDiff.comp hg0)
        (((e3SmulCLM 1).contDiff.comp hg1).add ((e3SmulCLM 2).contDiff.comp hg2)),
      iteratedFDeriv_add (f := fun p : E3 => e3SmulCLM 1 (g1 p))
        (g := fun p : E3 => e3SmulCLM 2 (g2 p))
        ((e3SmulCLM 1).contDiff.comp hg1) ((e3SmulCLM 2).contDiff.comp hg2)]
    let S := (sQ ∪ (s1 ∪ s2)).sup (schwartzSeminormFamily ℝ E3 ℝ) φ
    have hterm0 : ‖p‖ ^ k * ‖iteratedFDeriv ℝ n (fun q => e3SmulCLM 0 (g0 q)) p‖ ≤
        ‖e3SmulCLM 0‖ * CQ * S := by
      have hc := (e3SmulCLM 0).iteratedFDeriv_comp_left (x := p) hg0.contDiffAt le_rfl
      have hnorm : ‖iteratedFDeriv ℝ n (fun q => e3SmulCLM 0 (g0 q)) p‖ ≤
          ‖e3SmulCLM 0‖ * ‖iteratedFDeriv ℝ n g0 p‖ := by
        rw [show (fun q => e3SmulCLM 0 (g0 q)) = e3SmulCLM 0 ∘ g0 from rfl, hc]
        exact (e3SmulCLM 0).norm_compContinuousMultilinearMap_le _
      have hb : ‖p‖ ^ k * ‖iteratedFDeriv ℝ n g0 p‖ ≤
          (Finset.Iic (k, n)).sup (schwartzSeminormFamily ℝ E3 ℝ) (QCLM φ) :=
        ((QCLM φ).le_seminorm ℝ k n p).trans
          (Seminorm.le_def.1 (Finset.le_sup (f := schwartzSeminormFamily ℝ E3 ℝ)
            (Finset.mem_Iic.2 (le_refl (k, n)))) (QCLM φ))
      have hsup : sQ.sup (schwartzSeminormFamily ℝ E3 ℝ) φ ≤ S :=
        Seminorm.le_def.1 (Finset.sup_mono Finset.subset_union_left) φ
      calc
        ‖p‖ ^ k * ‖iteratedFDeriv ℝ n (fun q => e3SmulCLM 0 (g0 q)) p‖
          ≤ ‖e3SmulCLM 0‖ * (‖p‖ ^ k * ‖iteratedFDeriv ℝ n g0 p‖) := by rw [mul_left_comm]; gcongr
        _ ≤ ‖e3SmulCLM 0‖ * (Finset.Iic (k, n)).sup (schwartzSeminormFamily ℝ E3 ℝ) (QCLM φ) := by gcongr
        _ ≤ ‖e3SmulCLM 0‖ * (CQ * sQ.sup (schwartzSeminormFamily ℝ E3 ℝ) φ) := by gcongr; exact hQ φ
        _ ≤ ‖e3SmulCLM 0‖ * (CQ * S) := by gcongr
        _ = ‖e3SmulCLM 0‖ * CQ * S := by ring
    have hterm1 : ‖p‖ ^ k * ‖iteratedFDeriv ℝ n (fun q => e3SmulCLM 1 (g1 q)) p‖ ≤
        ‖e3SmulCLM 1‖ * (CB * C1) * S := by
      have hc := (e3SmulCLM 1).iteratedFDeriv_comp_left (x := p) hg1.contDiffAt le_rfl
      have hnorm : ‖iteratedFDeriv ℝ n (fun q => e3SmulCLM 1 (g1 q)) p‖ ≤
          ‖e3SmulCLM 1‖ * ‖iteratedFDeriv ℝ n g1 p‖ := by
        rw [show (fun q => e3SmulCLM 1 (g1 q)) = e3SmulCLM 1 ∘ g1 from rfl, hc]
        exact (e3SmulCLM 1).norm_compContinuousMultilinearMap_le _
      have hb := hbd (dE3 (0, (1, 0)) φ) p
      have hsup : s1.sup (schwartzSeminormFamily ℝ E3 ℝ) φ ≤ S :=
        Seminorm.le_def.1 (Finset.sup_mono (Finset.subset_union_left.trans Finset.subset_union_right)) φ
      calc
        ‖p‖ ^ k * ‖iteratedFDeriv ℝ n (fun q => e3SmulCLM 1 (g1 q)) p‖
          ≤ ‖e3SmulCLM 1‖ * (‖p‖ ^ k * ‖iteratedFDeriv ℝ n g1 p‖) := by rw [mul_left_comm]; gcongr
        _ ≤ ‖e3SmulCLM 1‖ * (CB * sB.sup (schwartzSeminormFamily ℝ E3 ℝ) _) := by gcongr
        _ ≤ ‖e3SmulCLM 1‖ * (CB * (C1 * s1.sup (schwartzSeminormFamily ℝ E3 ℝ) φ)) := by gcongr; exact hL1 φ
        _ ≤ ‖e3SmulCLM 1‖ * (CB * (C1 * S)) := by gcongr
        _ = ‖e3SmulCLM 1‖ * (CB * C1) * S := by ring
    have hterm2 : ‖p‖ ^ k * ‖iteratedFDeriv ℝ n (fun q => e3SmulCLM 2 (g2 q)) p‖ ≤
        ‖e3SmulCLM 2‖ * (CB * C2) * S := by
      have hc := (e3SmulCLM 2).iteratedFDeriv_comp_left (x := p) hg2.contDiffAt le_rfl
      have hnorm : ‖iteratedFDeriv ℝ n (fun q => e3SmulCLM 2 (g2 q)) p‖ ≤
          ‖e3SmulCLM 2‖ * ‖iteratedFDeriv ℝ n g2 p‖ := by
        rw [show (fun q => e3SmulCLM 2 (g2 q)) = e3SmulCLM 2 ∘ g2 from rfl, hc]
        exact (e3SmulCLM 2).norm_compContinuousMultilinearMap_le _
      have hb := hbd (dE3 (0, (0, 1)) φ) p
      have hsup : s2.sup (schwartzSeminormFamily ℝ E3 ℝ) φ ≤ S :=
        Seminorm.le_def.1 (Finset.sup_mono (Finset.subset_union_right.trans Finset.subset_union_right)) φ
      calc
        ‖p‖ ^ k * ‖iteratedFDeriv ℝ n (fun q => e3SmulCLM 2 (g2 q)) p‖
          ≤ ‖e3SmulCLM 2‖ * (‖p‖ ^ k * ‖iteratedFDeriv ℝ n g2 p‖) := by rw [mul_left_comm]; gcongr
        _ ≤ ‖e3SmulCLM 2‖ * (CB * sB.sup (schwartzSeminormFamily ℝ E3 ℝ) _) := by gcongr
        _ ≤ ‖e3SmulCLM 2‖ * (CB * (C2 * s2.sup (schwartzSeminormFamily ℝ E3 ℝ) φ)) := by gcongr; exact hL2 φ
        _ ≤ ‖e3SmulCLM 2‖ * (CB * (C2 * S)) := by gcongr
        _ = ‖e3SmulCLM 2‖ * (CB * C2) * S := by ring
    calc
      ‖p‖ ^ k * ‖(iteratedFDeriv ℝ n (fun q => e3SmulCLM 0 (g0 q)) +
            (iteratedFDeriv ℝ n (fun q => e3SmulCLM 1 (g1 q)) +
             iteratedFDeriv ℝ n (fun q => e3SmulCLM 2 (g2 q)))) p‖
        ≤ ‖p‖ ^ k * (‖iteratedFDeriv ℝ n (fun q => e3SmulCLM 0 (g0 q)) p‖ +
            (‖iteratedFDeriv ℝ n (fun q => e3SmulCLM 1 (g1 q)) p‖ +
             ‖iteratedFDeriv ℝ n (fun q => e3SmulCLM 2 (g2 q)) p‖)) := by
          dsimp only [Pi.add_apply]
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
          gcongr
          exact norm_add_le _ _
      _ = ‖p‖ ^ k * ‖iteratedFDeriv ℝ n (fun q => e3SmulCLM 0 (g0 q)) p‖ +
            (‖p‖ ^ k * ‖iteratedFDeriv ℝ n (fun q => e3SmulCLM 1 (g1 q)) p‖ +
             ‖p‖ ^ k * ‖iteratedFDeriv ℝ n (fun q => e3SmulCLM 2 (g2 q)) p‖) := by ring
      _ ≤ M * S := by dsimp [M]; linarith [hterm0, hterm1, hterm2]

noncomputable def antiderivCLM : 𝓢(E3, ℝ) →L[ℝ] 𝓢(E3, ℝ) :=
  SchwartzMap.mkCLM (fun φ p => ∫ t in Set.Iic p.1, QCLM φ (t, p.2))
    (fun φ₁ φ₂ p => by
      simp only [map_add, SchwartzMap.add_apply]
      exact integral_add (integrable_slice (QCLM φ₁) p.2).integrableOn
        (integrable_slice (QCLM φ₂) p.2).integrableOn)
    (fun a φ p => by
      simp only [map_smul, SchwartzMap.smul_apply, smul_eq_mul]
      exact integral_smul a (fun t => QCLM φ (t, p.2)))
    (fun φ => contDiff_infty.mpr fun n => antideriv_contDiff n φ)
    (fun ⟨k, n⟩ => antideriv_bound n k)

lemma antiderivCLM_apply (φ : 𝓢(E3, ℝ)) (p : E3) :
    antiderivCLM φ p = ∫ t in Set.Iic p.1, QCLM φ (t, p.2) := rfl

/-! ### Identities for `projCLM` and `antiderivCLM` on `E3` -/

lemma deriv_slice_integral_eq_zero (ψ : 𝓢(E3, ℝ)) (y : E2) :
    ∫ t : ℝ, (dE3 (1, 0) ψ) (t, y) = 0 := by
  let g : ℝ → ℝ := fun t => ψ (t, y)
  have hderiv : ∀ t : ℝ, HasDerivAt g ((dE3 (1, 0) ψ) (t, y)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : E2)) t := by
      simpa using (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    have h2 := (ψ.differentiableAt.hasFDerivAt).comp_hasDerivAt t h1
    change HasDerivAt g (fderiv ℝ ψ (t, y) (1, 0)) t at h2
    rwa [← SchwartzMap.lineDerivOp_apply_eq_fderiv] at h2
  have hint := integrable_slice (dE3 (1, 0) ψ) y
  have := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint
    (slice_tendsto_atBot_zero ψ y) (slice_tendsto_atTop_zero ψ y)
  simpa using this

lemma projCLM_lineDeriv_e0 (ψ : 𝓢(E3, ℝ)) :
    projCLM (dE3 (1, 0) ψ) = 0 := by
  ext p
  simp only [projCLM, ContinuousLinearMap.comp_apply, tensChiCLM_apply, sliceIntegralCLM_apply,
    zero_apply]
  rw [deriv_slice_integral_eq_zero ψ p.2, mul_zero]

lemma lineDeriv_e0_antideriv (φ : 𝓢(E3, ℝ)) :
    dE3 (1, 0) (antiderivCLM φ) = φ - projCLM φ := by
  ext p
  change (∂_{((1 : ℝ), (0 : E2))} (antiderivCLM φ)) p = (φ - projCLM φ) p
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (fun q : E3 => ∫ t in Set.Iic q.1, QCLM φ (t, q.2)) p (1, 0) = (φ - projCLM φ) p
  rw [fderiv_antideriv_apply]
  change (1 : ℝ) * QCLM φ p + ∫ t in Set.Iic p.1, QCLM (dE3 (0 : E3) φ) (t, p.2) = (φ - projCLM φ) p
  have hd0 : dE3 (0 : E3) = 0 := by
    ext ψ q; simp [dE3, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [hd0]
  simp only [one_mul, ContinuousLinearMap.zero_apply, map_zero, zero_apply, integral_zero, add_zero]
  rfl

lemma antideriv_lineDeriv_e0 (ψ : 𝓢(E3, ℝ)) :
    antiderivCLM (dE3 (1, 0) ψ) = ψ := by
  ext p
  rw [antiderivCLM_apply]
  have hQ : QCLM (dE3 (1, 0) ψ) = dE3 (1, 0) ψ := by
    rw [QCLM, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      projCLM_lineDeriv_e0, sub_zero]
  rw [hQ]
  let g : ℝ → ℝ := fun t => ψ (t, p.2)
  have hderiv : ∀ t : ℝ, HasDerivAt g ((dE3 (1, 0) ψ) (t, p.2)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : E2)) t := by
      simpa using (hasDerivAt_id t).prodMk (hasDerivAt_const t p.2)
    have h2 := (ψ.differentiableAt.hasFDerivAt).comp_hasDerivAt t h1
    change HasDerivAt g (fderiv ℝ ψ (t, p.2) (1, 0)) t at h2
    rwa [← SchwartzMap.lineDerivOp_apply_eq_fderiv] at h2
  have hint : IntegrableOn (fun t : ℝ => (dE3 (1, 0) ψ) (t, p.2)) (Set.Iic p.1) volume :=
    (integrable_slice (dE3 (1, 0) ψ) p.2).integrableOn
  exact (MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' (a := p.1)
    (fun t _ => hderiv t) hint (slice_tendsto_atBot_zero ψ p.2)).trans (sub_zero _)

lemma lineDeriv_comm_proj (φ : 𝓢(E3, ℝ)) (v : E2) :
    projCLM (dE3 (0, v) φ) = dE3 (0, v) (projCLM φ) := by
  simp only [projCLM, ContinuousLinearMap.comp_apply, lineDeriv_comm_sliceIntegral,
    lineDeriv_comm_tensChi]

lemma lineDeriv_comm_antideriv (φ : 𝓢(E3, ℝ)) (v : E2) :
    antiderivCLM (dE3 (0, v) φ) = dE3 (0, v) (antiderivCLM φ) := by
  ext p
  rw [antiderivCLM_apply]
  change (∫ t in Set.Iic p.1, QCLM (dE3 (0, v) φ) (t, p.2)) =
    (∂_{((0 : ℝ), v)} (antiderivCLM φ)) p
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change (∫ t in Set.Iic p.1, QCLM (dE3 (0, v) φ) (t, p.2)) =
    fderiv ℝ (fun q : E3 => ∫ t in Set.Iic q.1, QCLM φ (t, q.2)) p (0, v)
  rw [fderiv_antideriv_apply]
  simp

/-! ### Transport to `Space = EuclideanSpace ℝ (Fin 3)` -/

noncomputable def permEquiv (i : Fin 3) : E3 ≃L[ℝ] (Fin 3 → ℝ) :=
  (match i with
  | 0 =>
    ({ toFun := fun p => ![p.1, p.2.1, p.2.2]
       invFun := fun v => (v 0, (v 1, v 2))
       left_inv := fun ⟨_, _, _⟩ => rfl
       right_inv := fun v => by ext k; fin_cases k <;> rfl
       map_add' := fun _ _ => by ext k; fin_cases k <;> rfl
       map_smul' := fun _ _ => by ext k; fin_cases k <;> rfl } : E3 ≃ₗ[ℝ] (Fin 3 → ℝ))
  | 1 =>
    ({ toFun := fun p => ![p.2.1, p.1, p.2.2]
       invFun := fun v => (v 1, (v 0, v 2))
       left_inv := fun ⟨_, _, _⟩ => rfl
       right_inv := fun v => by ext k; fin_cases k <;> rfl
       map_add' := fun _ _ => by ext k; fin_cases k <;> rfl
       map_smul' := fun _ _ => by ext k; fin_cases k <;> rfl } : E3 ≃ₗ[ℝ] (Fin 3 → ℝ))
  | 2 =>
    ({ toFun := fun p => ![p.2.1, p.2.2, p.1]
       invFun := fun v => (v 2, (v 0, v 1))
       left_inv := fun ⟨_, _, _⟩ => rfl
       right_inv := fun v => by ext k; fin_cases k <;> rfl
       map_add' := fun _ _ => by ext k; fin_cases k <;> rfl
       map_smul' := fun _ _ => by ext k; fin_cases k <;> rfl } : E3 ≃ₗ[ℝ] (Fin 3 → ℝ))).toContinuousLinearEquiv

noncomputable def swapE (i : Fin 3) : E3 ≃L[ℝ] Space :=
  (permEquiv i).trans (EuclideanSpace.equiv (Fin 3) ℝ).symm

lemma swapE_e0 (i : Fin 3) : swapE i (1, (0, 0)) = EuclideanSpace.single i 1 := by
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [swapE, permEquiv, EuclideanSpace.single, Pi.single]

lemma swapE_symm_single_fst {i j : Fin 3} (hij : i ≠ j) :
    ((swapE i).symm (EuclideanSpace.single j 1)).1 = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [swapE, permEquiv, EuclideanSpace.single, Pi.single]

noncomputable def D (i : Fin 3) : 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ) :=
  lineDerivOpCLM ℝ 𝓢(Space, ℝ) (EuclideanSpace.single i (1 : ℝ))

noncomputable def conjCLM (i : Fin 3) (L : 𝓢(E3, ℝ) →L[ℝ] 𝓢(E3, ℝ)) :
    𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i).symm).comp
    (L.comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i)))

noncomputable def PiOp (i : Fin 3) : 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ) :=
  conjCLM i projCLM

noncomputable def POp (i : Fin 3) : 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ) :=
  conjCLM i antiderivCLM

lemma compCLM_symm_comp (i : Fin 3) (φ : 𝓢(Space, ℝ)) :
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i).symm
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i) φ) = φ := by
  ext x; simp

lemma lineDeriv_conj_single (i j : Fin 3) (φ : 𝓢(Space, ℝ)) :
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i) (D j φ) =
      dE3 ((swapE i).symm (EuclideanSpace.single j (1 : ℝ)))
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i) φ) := by
  change SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i)
      (∂_{(EuclideanSpace.single j (1 : ℝ) : Space)} φ) =
    ∂_{((swapE i).symm (EuclideanSpace.single j (1 : ℝ)) : E3)}
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i) φ)
  have h := SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv (𝕜 := ℝ) (F := ℝ)
    ((swapE i).symm (EuclideanSpace.single j 1)) (swapE i) φ
  simpa using h.symm

lemma lineDeriv_conj_symm (i : Fin 3) (m : E3) (ψ : 𝓢(E3, ℝ)) :
    lineDerivOpCLM ℝ 𝓢(Space, ℝ) (swapE i m)
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i).symm ψ) =
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i).symm
      (dE3 m ψ) := by
  change ∂_{swapE i m} (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i).symm ψ) =
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i).symm (∂_{m} ψ)
  have h := SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv (𝕜 := ℝ) (F := ℝ)
    (swapE i m) (swapE i).symm ψ
  simpa using h

lemma D_POp_self (i : Fin 3) (φ : 𝓢(Space, ℝ)) :
    D i (POp i φ) = φ - PiOp i φ := by
  dsimp [D, POp, PiOp, conjCLM]
  change lineDerivOpCLM ℝ 𝓢(Space, ℝ) (EuclideanSpace.single i (1 : ℝ))
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i).symm
        (antiderivCLM (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i) φ))) =
    φ - SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i).symm
        (projCLM (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i) φ))
  rw [← swapE_e0 i, lineDeriv_conj_symm]
  change SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i).symm
      (dE3 (1, 0) (antiderivCLM (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i) φ))) = _
  rw [lineDeriv_e0_antideriv, map_sub, compCLM_symm_comp]

lemma POp_D_self (i : Fin 3) (ψ : 𝓢(Space, ℝ)) :
    POp i (D i ψ) = ψ := by
  change SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i).symm
      (antiderivCLM (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i) (D i ψ))) = ψ
  rw [lineDeriv_conj_single]
  have he0 : (swapE i).symm (EuclideanSpace.single i (1 : ℝ)) = ((1 : ℝ), (0 : E2)) := by
    apply (swapE i).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (swapE_e0 i).symm
  rw [he0, antideriv_lineDeriv_e0, compCLM_symm_comp]

lemma PiOp_D_self (i : Fin 3) (ψ : 𝓢(Space, ℝ)) :
    PiOp i (D i ψ) = 0 := by
  change SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i).symm
      (projCLM (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i) (D i ψ))) = 0
  rw [lineDeriv_conj_single]
  have he0 : (swapE i).symm (EuclideanSpace.single i (1 : ℝ)) = ((1 : ℝ), (0 : E2)) := by
    apply (swapE i).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (swapE_e0 i).symm
  rw [he0, projCLM_lineDeriv_e0, map_zero]

lemma PiOp_D_comm {i j : Fin 3} (hij : i ≠ j) (φ : 𝓢(Space, ℝ)) :
    PiOp i (D j φ) = D j (PiOp i φ) := by
  change SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i).symm
      (projCLM (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i) (D j φ))) =
    lineDerivOpCLM ℝ 𝓢(Space, ℝ) (EuclideanSpace.single j 1)
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i).symm
        (projCLM (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i) φ)))
  rw [lineDeriv_conj_single]
  let m := (swapE i).symm (EuclideanSpace.single j 1)
  have hm0 : m.1 = 0 := swapE_symm_single_fst hij
  have hm : m = (0, m.2) := Prod.ext hm0 rfl
  change SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i).symm
      (projCLM (dE3 m (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i) φ))) = _
  rw [hm, lineDeriv_comm_proj]
  have hback : swapE i (0, m.2) = EuclideanSpace.single j 1 := by
    rw [← hm]; simp [m]
  have h1 := lineDeriv_conj_symm i (0, m.2)
    (projCLM (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i) φ))
  rw [hback] at h1
  exact h1.symm

lemma POp_D_comm {i j : Fin 3} (hij : i ≠ j) (φ : 𝓢(Space, ℝ)) :
    POp i (D j φ) = D j (POp i φ) := by
  change SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i).symm
      (antiderivCLM (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i) (D j φ))) =
    lineDerivOpCLM ℝ 𝓢(Space, ℝ) (EuclideanSpace.single j 1)
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i).symm
        (antiderivCLM (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i) φ)))
  rw [lineDeriv_conj_single]
  let m := (swapE i).symm (EuclideanSpace.single j 1)
  have hm0 : m.1 = 0 := swapE_symm_single_fst hij
  have hm : m = (0, m.2) := Prod.ext hm0 rfl
  change SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i).symm
      (antiderivCLM (dE3 m (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i) φ))) = _
  rw [hm, lineDeriv_comm_antideriv]
  have hback : swapE i (0, m.2) = EuclideanSpace.single j 1 := by
    rw [← hm]; simp [m]
  have h1 := lineDeriv_conj_symm i (0, m.2)
    (antiderivCLM (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (swapE i) φ))
  rw [hback] at h1
  exact h1.symm

lemma partialDerivative_apply (i : Fin 3) (T : ScalarDistribution) (φ : 𝓢(Space, ℝ)) :
    partialDerivative i T φ = - T (D i φ) := by
  rw [partialDerivative, D, SchwartzMap.lineDerivOpCLM_eq]
  rfl

end OMA.P_mo_382474

theorem OMA.solution : type_of% @OMA.S_mo_382474.main := by
  intro f hcurl
  let u : OMA.S_mo_382474.ScalarDistribution :=
    - (f 0).comp (OMA.P_mo_382474.POp 0)
    - (f 1).comp ((OMA.P_mo_382474.POp 1).comp (OMA.P_mo_382474.PiOp 0))
    - (f 2).comp ((OMA.P_mo_382474.POp 2).comp ((OMA.P_mo_382474.PiOp 1).comp (OMA.P_mo_382474.PiOp 0)))
  refine ⟨u, ?_⟩
  have h01 : ∀ φ, f 0 (OMA.P_mo_382474.D 1 φ) = f 1 (OMA.P_mo_382474.D 0 φ) := by
    intro φ
    have hc : OMA.S_mo_382474.curl f 2 φ = 0 := by rw [hcurl]; rfl
    change (OMA.S_mo_382474.partialDerivative 0 (f 1) - OMA.S_mo_382474.partialDerivative 1 (f 0)) φ = 0 at hc
    rw [sub_apply, OMA.P_mo_382474.partialDerivative_apply, OMA.P_mo_382474.partialDerivative_apply] at hc
    linarith
  have h02 : ∀ φ, f 0 (OMA.P_mo_382474.D 2 φ) = f 2 (OMA.P_mo_382474.D 0 φ) := by
    intro φ
    have hc : OMA.S_mo_382474.curl f 1 φ = 0 := by rw [hcurl]; rfl
    change (OMA.S_mo_382474.partialDerivative 2 (f 0) - OMA.S_mo_382474.partialDerivative 0 (f 2)) φ = 0 at hc
    rw [sub_apply, OMA.P_mo_382474.partialDerivative_apply, OMA.P_mo_382474.partialDerivative_apply] at hc
    linarith
  have h12 : ∀ φ, f 1 (OMA.P_mo_382474.D 2 φ) = f 2 (OMA.P_mo_382474.D 1 φ) := by
    intro φ
    have hc : OMA.S_mo_382474.curl f 0 φ = 0 := by rw [hcurl]; rfl
    change (OMA.S_mo_382474.partialDerivative 1 (f 2) - OMA.S_mo_382474.partialDerivative 2 (f 1)) φ = 0 at hc
    rw [sub_apply, OMA.P_mo_382474.partialDerivative_apply, OMA.P_mo_382474.partialDerivative_apply] at hc
    linarith
  ext i φ
  fin_cases i
  · change OMA.S_mo_382474.gradient u 0 φ = f 0 φ
    rw [OMA.S_mo_382474.gradient, OMA.P_mo_382474.partialDerivative_apply]
    simp only [u, sub_apply, neg_apply, ContinuousLinearMap.comp_apply]
    rw [OMA.P_mo_382474.POp_D_self, OMA.P_mo_382474.PiOp_D_self]
    simp only [map_zero]
    ring
  · change OMA.S_mo_382474.gradient u 1 φ = f 1 φ
    rw [OMA.S_mo_382474.gradient, OMA.P_mo_382474.partialDerivative_apply]
    simp only [u, sub_apply, neg_apply, ContinuousLinearMap.comp_apply]
    rw [OMA.P_mo_382474.POp_D_comm (by decide : (0 : Fin 3) ≠ 1),
      OMA.P_mo_382474.PiOp_D_comm (by decide : (0 : Fin 3) ≠ 1)]
    rw [h01, OMA.P_mo_382474.D_POp_self, map_sub]
    rw [OMA.P_mo_382474.POp_D_self, OMA.P_mo_382474.PiOp_D_self]
    simp only [map_zero]
    ring
  · change OMA.S_mo_382474.gradient u 2 φ = f 2 φ
    rw [OMA.S_mo_382474.gradient, OMA.P_mo_382474.partialDerivative_apply]
    simp only [u, sub_apply, neg_apply, ContinuousLinearMap.comp_apply]
    rw [OMA.P_mo_382474.POp_D_comm (by decide : (0 : Fin 3) ≠ 2),
      OMA.P_mo_382474.PiOp_D_comm (by decide : (0 : Fin 3) ≠ 2),
      OMA.P_mo_382474.POp_D_comm (by decide : (1 : Fin 3) ≠ 2),
      OMA.P_mo_382474.PiOp_D_comm (by decide : (1 : Fin 3) ≠ 2)]
    rw [h02, OMA.P_mo_382474.D_POp_self, map_sub]
    rw [h12, OMA.P_mo_382474.D_POp_self, map_sub]
    rw [OMA.P_mo_382474.POp_D_self]
    ring
