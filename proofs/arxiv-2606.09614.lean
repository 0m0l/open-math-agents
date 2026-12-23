import OMAStatements.S_arxiv_2606_09614
import Mathlib

/-!
Proof of Lemma `lem:goodLambdaIntegration` from arxiv:2606.09614.

We apply Mathlib's layer-cake formula `MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul` to
`F`, `κ⁻¹ • MF`, and `γ⁻¹ • G`, integrate the pointwise distribution inequality
  `μ {β < F} ≤ C₀ * γ^2 * μ {κ * β < MF} + μ {γ * β < G}`,
choose `γ = min (γ₀ / 2) √(κ^q / (2 * (C₀ * A + 1)))` so the maximal-function coefficient is at
most `1 / 2`, cancel `(1 / 2) * ∫⁻ F^q` using finiteness, and take the `(1 / q)`-th power.
-/

open MeasureTheory Set

private lemma layercake_scaled
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_m : AEMeasurable f μ)
    {q c : ℝ} (hq : 0 < q) (hc : 0 < c) :
    ENNReal.ofReal q *
        ∫⁻ t in Ioi 0, μ {x | c * t < f x} * ENNReal.ofReal (t ^ (q - 1)) =
      ENNReal.ofReal (c ^ (-q)) * ∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ := by
  have h1 := lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (f := fun x => c⁻¹ * f x)
    (Filter.Eventually.of_forall fun x => mul_nonneg (inv_nonneg.mpr hc.le) (hf_nn x))
    (hf_m.const_mul c⁻¹) hq
  have hsets : ∀ t : ℝ, {x | t < c⁻¹ * f x} = {x | c * t < f x} := by
    intro t
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · intro ht
      have hmul := mul_lt_mul_of_pos_left ht hc
      rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
    · intro ht
      have hmul := mul_lt_mul_of_pos_left ht (inv_pos.mpr hc)
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul
  simp_rw [hsets] at h1
  rw [← h1]
  have hpow : ∀ x, ENNReal.ofReal ((c⁻¹ * f x) ^ q) =
      ENNReal.ofReal (c ^ (-q)) * ENNReal.ofReal (f x ^ q) := by
    intro x
    rw [Real.mul_rpow (inv_nonneg.mpr hc.le) (hf_nn x), Real.inv_rpow hc.le, ← Real.rpow_neg hc.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
  simp_rw [hpow]
  exact lintegral_const_mul'' (ENNReal.ofReal (c ^ (-q)))
    ((hf_m.pow_const q).ennreal_ofReal)

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_09614.main := by
  intro α _ μ q C₀ κ γ₀ A hq hC₀ hκ0 hκ1 hγ₀ hA
  have hq_pos : 0 < q := by linarith
  have hκq_pos : 0 < κ ^ q := Real.rpow_pos_of_pos hκ0 q
  have hden_pos : 0 < 2 * (C₀ * A + 1) := by positivity
  let r : ℝ := κ ^ q / (2 * (C₀ * A + 1))
  have hr_pos : 0 < r := div_pos hκq_pos hden_pos
  let γ : ℝ := min (γ₀ / 2) (Real.sqrt r)
  have hγ_pos : 0 < γ := lt_min (by linarith) (Real.sqrt_pos.mpr hr_pos)
  have hγ_lt : γ < γ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hγ_sq : γ ^ 2 ≤ r := by
    calc γ ^ 2 ≤ (Real.sqrt r) ^ 2 := by
          gcongr
          exact min_le_right _ _
      _ = r := Real.sq_sqrt hr_pos.le
  have hcoeff : C₀ * γ ^ 2 * κ ^ (-q) * A ≤ 1 / 2 := by
    have hκinv : κ ^ (-q) = (κ ^ q)⁻¹ := Real.rpow_neg hκ0.le q
    calc C₀ * γ ^ 2 * κ ^ (-q) * A
        = (C₀ * A) * (γ ^ 2 * (κ ^ q)⁻¹) := by rw [hκinv]; ring
      _ ≤ (C₀ * A) * (r * (κ ^ q)⁻¹) := by gcongr
      _ = (C₀ * A) / (2 * (C₀ * A + 1)) := by
          dsimp [r]
          field_simp [hκq_pos.ne', hden_pos.ne']
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
  let C : ℝ := (2 * γ ^ (-q)) ^ (1 / q)
  have hγneg_pos : 0 < γ ^ (-q) := Real.rpow_pos_of_pos hγ_pos (-q)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) (1 / q)
  refine ⟨C, hC_pos, ?_⟩
  intro F G MF hF_nn hG_nn hMF_nn hF_m hG_m hMF_m hM_bd hF_fin hgood
  set IF : ENNReal := ∫⁻ x, ENNReal.ofReal (F x ^ q) ∂μ
  set IG : ENNReal := ∫⁻ x, ENNReal.ofReal (G x ^ q) ∂μ
  set IM : ENNReal := ∫⁻ x, ENNReal.ofReal (MF x ^ q) ∂μ
  have hIF_eq : IF = ENNReal.ofReal q *
      ∫⁻ β in Ioi 0, μ {x | β < F x} * ENNReal.ofReal (β ^ (q - 1)) :=
    lintegral_rpow_eq_lintegral_meas_lt_mul μ (Filter.Eventually.of_forall hF_nn) hF_m hq_pos
  have hIM_eq := layercake_scaled μ hMF_nn hMF_m hq_pos hκ0
  have hIG_eq := layercake_scaled μ hG_nn hG_m hq_pos hγ_pos
  have hpt : ∀ β ∈ Ioi (0 : ℝ),
      μ {x | β < F x} * ENNReal.ofReal (β ^ (q - 1)) ≤
        ENNReal.ofReal (C₀ * γ ^ 2) * (μ {x | κ * β < MF x} * ENNReal.ofReal (β ^ (q - 1))) +
          μ {x | γ * β < G x} * ENNReal.ofReal (β ^ (q - 1)) := by
    intro β hβ
    have hβ_pos : 0 < β := mem_Ioi.mp hβ
    have hsub : {x | β < F x} ⊆ {x | β < F x ∧ G x ≤ γ * β} ∪ {x | γ * β < G x} := by
      intro x hx
      by_cases hgx : G x ≤ γ * β
      · exact Or.inl ⟨hx, hgx⟩
      · exact Or.inr (lt_of_not_ge hgx)
    have hmeas : μ {x | β < F x} ≤
        ENNReal.ofReal (C₀ * γ ^ 2) * μ {x | κ * β < MF x} + μ {x | γ * β < G x} := by
      calc μ {x | β < F x}
          ≤ μ ({x | β < F x ∧ G x ≤ γ * β} ∪ {x | γ * β < G x}) := measure_mono hsub
        _ ≤ μ {x | β < F x ∧ G x ≤ γ * β} + μ {x | γ * β < G x} := measure_union_le _ _
        _ ≤ ENNReal.ofReal (C₀ * γ ^ 2) * μ {x | κ * β < MF x} + μ {x | γ * β < G x} := by
            gcongr
            exact hgood β hβ_pos γ hγ_pos hγ_lt
    calc μ {x | β < F x} * ENNReal.ofReal (β ^ (q - 1))
        ≤ (ENNReal.ofReal (C₀ * γ ^ 2) * μ {x | κ * β < MF x} + μ {x | γ * β < G x}) *
            ENNReal.ofReal (β ^ (q - 1)) := by gcongr
      _ = ENNReal.ofReal (C₀ * γ ^ 2) * (μ {x | κ * β < MF x} * ENNReal.ofReal (β ^ (q - 1))) +
            μ {x | γ * β < G x} * ENNReal.ofReal (β ^ (q - 1)) := by
          rw [add_mul, mul_assoc]
  have hM_anti : Antitone (fun β : ℝ => μ {x | κ * β < MF x}) := by
    intro a b hab
    exact measure_mono fun x hx => lt_of_le_of_lt (mul_le_mul_of_nonneg_left hab hκ0.le) hx
  have hpow_m : Measurable (fun β : ℝ => ENNReal.ofReal (β ^ (q - 1))) :=
    (measurable_id.pow_const (q - 1)).ennreal_ofReal
  have hterm1_m : Measurable (fun β : ℝ =>
      ENNReal.ofReal (C₀ * γ ^ 2) * (μ {x | κ * β < MF x} * ENNReal.ofReal (β ^ (q - 1)))) :=
    measurable_const.mul (hM_anti.measurable.mul hpow_m)
  have hmain_int : IF ≤
      ENNReal.ofReal (C₀ * γ ^ 2) * (ENNReal.ofReal (κ ^ (-q)) * IM) +
        ENNReal.ofReal (γ ^ (-q)) * IG := by
    rw [hIF_eq, ← hIM_eq, ← hIG_eq]
    have hstep1 :
        ∫⁻ β in Ioi 0, μ {x | β < F x} * ENNReal.ofReal (β ^ (q - 1)) ≤
          ∫⁻ β in Ioi 0,
            (ENNReal.ofReal (C₀ * γ ^ 2) * (μ {x | κ * β < MF x} * ENNReal.ofReal (β ^ (q - 1))) +
              μ {x | γ * β < G x} * ENNReal.ofReal (β ^ (q - 1))) :=
      setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall hpt)
    calc ENNReal.ofReal q *
            ∫⁻ β in Ioi 0, μ {x | β < F x} * ENNReal.ofReal (β ^ (q - 1))
        ≤ ENNReal.ofReal q *
            ∫⁻ β in Ioi 0,
              (ENNReal.ofReal (C₀ * γ ^ 2) * (μ {x | κ * β < MF x} * ENNReal.ofReal (β ^ (q - 1))) +
                μ {x | γ * β < G x} * ENNReal.ofReal (β ^ (q - 1))) :=
          mul_le_mul_of_nonneg_left hstep1 zero_le
      _ = ENNReal.ofReal q *
            ((∫⁻ β in Ioi 0,
                ENNReal.ofReal (C₀ * γ ^ 2) * (μ {x | κ * β < MF x} * ENNReal.ofReal (β ^ (q - 1)))) +
              ∫⁻ β in Ioi 0, μ {x | γ * β < G x} * ENNReal.ofReal (β ^ (q - 1))) := by
          rw [lintegral_add_left hterm1_m]
      _ = ENNReal.ofReal (C₀ * γ ^ 2) *
            (ENNReal.ofReal q *
              ∫⁻ β in Ioi 0, μ {x | κ * β < MF x} * ENNReal.ofReal (β ^ (q - 1))) +
            ENNReal.ofReal q *
              ∫⁻ β in Ioi 0, μ {x | γ * β < G x} * ENNReal.ofReal (β ^ (q - 1)) := by
          rw [lintegral_const_mul' (ENNReal.ofReal (C₀ * γ ^ 2)) _ ENNReal.ofReal_ne_top, mul_add]
          congr 1
          rw [← mul_assoc, ← mul_assoc, mul_comm (ENNReal.ofReal q)]
  have habs_step : IF ≤ ENNReal.ofReal (1 / 2) * IF + ENNReal.ofReal (γ ^ (-q)) * IG := by
    have hmerge :
        ENNReal.ofReal (C₀ * γ ^ 2) * (ENNReal.ofReal (κ ^ (-q)) * (ENNReal.ofReal A * IF)) =
          ENNReal.ofReal (C₀ * γ ^ 2 * κ ^ (-q) * A) * IF := by
      rw [← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ C₀ * γ ^ 2),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ C₀ * γ ^ 2 * κ ^ (-q))]
    calc IF
        ≤ ENNReal.ofReal (C₀ * γ ^ 2) * (ENNReal.ofReal (κ ^ (-q)) * IM) +
            ENNReal.ofReal (γ ^ (-q)) * IG := hmain_int
      _ ≤ ENNReal.ofReal (C₀ * γ ^ 2) * (ENNReal.ofReal (κ ^ (-q)) * (ENNReal.ofReal A * IF)) +
            ENNReal.ofReal (γ ^ (-q)) * IG := by gcongr
      _ = ENNReal.ofReal (C₀ * γ ^ 2 * κ ^ (-q) * A) * IF + ENNReal.ofReal (γ ^ (-q)) * IG := by
          rw [hmerge]
      _ ≤ ENNReal.ofReal (1 / 2) * IF + ENNReal.ofReal (γ ^ (-q)) * IG := by gcongr
  have h2IF : IF + IF ≤ IF + ENNReal.ofReal (2 * γ ^ (-q)) * IG := by
    have hmul := mul_le_mul_of_nonneg_left habs_step (zero_le : (0 : ENNReal) ≤ ENNReal.ofReal 2)
    rw [mul_add] at hmul
    have hlhs : ENNReal.ofReal 2 * IF = IF + IF := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, ENNReal.ofReal_add zero_le_one zero_le_one,
        ENNReal.ofReal_one, add_mul, one_mul]
    have hrhs1 : ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2) * IF) = IF := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hrhs2 : ENNReal.ofReal 2 * (ENNReal.ofReal (γ ^ (-q)) * IG) =
        ENNReal.ofReal (2 * γ ^ (-q)) * IG := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hlhs, hrhs1, hrhs2] at hmul
    exact hmul
  have hIF_le : IF ≤ ENNReal.ofReal (2 * γ ^ (-q)) * IG :=
    (ENNReal.add_le_add_iff_left hF_fin).mp h2IF
  calc IF ^ (1 / q)
      ≤ (ENNReal.ofReal (2 * γ ^ (-q)) * IG) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hIF_le (by positivity)
    _ = ENNReal.ofReal (2 * γ ^ (-q)) ^ (1 / q) * IG ^ (1 / q) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal C * IG ^ (1 / q) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * γ ^ (-q))
          (by positivity : (0 : ℝ) ≤ 1 / q)]
