import OMAStatements.S_mo_244891
import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA.H244891

variable {E : Type*} [MeasurableSpace E]

lemma cheb_part (ν : Measure E) [IsProbabilityMeasure ν] (Y : E → ℝ) (hY : Measurable Y)
    (R : ℝ) (h0 : ∀ x, 0 ≤ Y x) (hR : ∀ x, Y x ≤ R) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    (Measure.pi fun _ : Fin n ↦ ν).real
        {s | t / 2 ≤ |(∑ i, Y (s i)) / (n : ℝ) - ∫ x, Y x ∂ν|} ≤ R ^ 2 / ((n : ℝ) * t ^ 2) := by
  set μ := Measure.pi fun _ : Fin n ↦ ν with hμ
  set F : (Fin n → E) → ℝ := ∑ i : Fin n, fun s ↦ Y (s i) with hFdef
  have hF : ∀ s, F s = ∑ i, Y (s i) := fun s ↦ by simp [F, Finset.sum_apply]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hYm : ∀ i : Fin n, Measurable fun s : Fin n → E ↦ Y (s i) :=
    fun i ↦ hY.comp (measurable_pi_apply i)
  have hFm : Measurable F := by
    have : F = fun s ↦ ∑ i, Y (s i) := funext hF
    rw [this]; exact Finset.measurable_sum _ fun i _ ↦ hYm i
  have hYmem : MemLp Y 2 ν := MemLp.of_bound hY.aestronglyMeasurable R
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact hR x)
  have hFmem : MemLp F 2 μ := MemLp.of_bound hFm.aestronglyMeasurable (n * R)
    (ae_of_all _ fun s ↦ by
      rw [hF, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 _)]
      calc ∑ i, Y (s i) ≤ ∑ _i : Fin n, R := Finset.sum_le_sum fun i _ ↦ hR _
        _ = n * R := by simp)
  have hmean : μ[F] = n * ∫ x, Y x ∂ν := by
    rw [show F = fun s ↦ ∑ i, Y (s i) from funext hF, integral_finsetSum]
    · simp only [hμ]
      rw [Finset.sum_congr rfl fun i _ ↦
        integral_comp_eval (μ := fun _ : Fin n ↦ ν) (i := i) hY.aestronglyMeasurable]
      simp
    · intro i _
      exact integrable_comp_eval (μ := fun _ : Fin n ↦ ν) (hYmem.integrable one_le_two)
  have hvar : variance F μ = n * variance Y ν := by
    have := variance_sum_pi (μ := fun _ : Fin n ↦ ν) (X := fun _ ↦ Y) (fun _ ↦ hYmem)
    simp only [hμ, hFdef]
    rw [this]; simp
  have hvY : variance Y ν ≤ ((R - 0) / 2) ^ 2 :=
    variance_le_sq_of_bounded (ae_of_all _ fun x ↦ ⟨h0 x, hR x⟩) hY.aemeasurable
  have hc : 0 < (n : ℝ) * t / 2 := by positivity
  have hcheb := meas_ge_le_variance_div_sq hFmem hc
  have hset : {s : Fin n → E | t / 2 ≤ |(∑ i, Y (s i)) / (n : ℝ) - ∫ x, Y x ∂ν|} =
      {s | (n : ℝ) * t / 2 ≤ |F s - μ[F]|} := by
    ext s
    show t / 2 ≤ |(∑ i, Y (s i)) / (n : ℝ) - ∫ x, Y x ∂ν| ↔ _ ≤ |F s - μ[F]|
    rw [hmean, hF]
    have : (∑ i, Y (s i)) / (n : ℝ) - ∫ x, Y x ∂ν = ((∑ i, Y (s i)) - n * ∫ x, Y x ∂ν) / n := by
      field_simp
    rw [this, abs_div, abs_of_pos hnR, le_div_iff₀ hnR]
    constructor <;> intro h <;> linarith
  rw [hset, measureReal_def]
  have hrhs : variance F μ / ((n : ℝ) * t / 2) ^ 2 ≤ R ^ 2 / ((n : ℝ) * t ^ 2) := by
    rw [hvar, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (n : ℝ) * variance Y ν * ((n : ℝ) * t ^ 2) ≤
        (n : ℝ) * (((R - 0) / 2) ^ 2) * ((n : ℝ) * t ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hvY hnR.le
    calc (n : ℝ) * variance Y ν * ((n : ℝ) * t ^ 2) ≤
        (n : ℝ) * (((R - 0) / 2) ^ 2) * ((n : ℝ) * t ^ 2) := h1
      _ = R ^ 2 * ((n : ℝ) * t / 2) ^ 2 := by ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (hcheb.trans (ENNReal.ofReal_le_ofReal hrhs))

lemma markov_part (ν : Measure E) [IsProbabilityMeasure ν] (Z : E → ℝ) (hZ : Measurable Z)
    (h0 : ∀ x, 0 ≤ Z x) (hZi : Integrable Z ν) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    (Measure.pi fun _ : Fin n ↦ ν).real
        {s | t / 2 ≤ |(∑ i, Z (s i)) / (n : ℝ) - ∫ x, Z x ∂ν|} ≤
      4 * (∫ x, Z x ∂ν) / t := by
  set μ := Measure.pi fun _ : Fin n ↦ ν with hμ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set G : (Fin n → E) → ℝ := fun s ↦ (∑ i, Z (s i)) / (n : ℝ) + ∫ x, Z x ∂ν with hG
  have hEZ : 0 ≤ ∫ x, Z x ∂ν := integral_nonneg h0
  have hsub : {s : Fin n → E | t / 2 ≤ |(∑ i, Z (s i)) / (n : ℝ) - ∫ x, Z x ∂ν|} ⊆
      {s | t / 2 ≤ G s} := by
    intro s hs
    simp only [Set.mem_setOf_eq] at hs ⊢
    have hS : 0 ≤ (∑ i, Z (s i)) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i _ ↦ h0 _) hnR.le
    refine hs.trans ?_
    show _ ≤ (∑ i, Z (s i)) / (n : ℝ) + ∫ x, Z x ∂ν
    rw [abs_le]
    constructor <;> linarith
  have hGi : Integrable G μ := by
    simp only [hG]
    refine Integrable.add ?_ (integrable_const _)
    refine Integrable.div_const ?_ _
    refine integrable_finsetSum _ fun i _ ↦ ?_
    exact integrable_comp_eval (μ := fun _ : Fin n ↦ ν) (i := i) hZi
  have hGint : ∫ s, G s ∂μ = 2 * ∫ x, Z x ∂ν := by
    simp only [hG]
    rw [integral_add, integral_const, integral_div, integral_finsetSum]
    · simp only [hμ]
      rw [Finset.sum_congr rfl fun i _ ↦
        integral_comp_eval (μ := fun _ : Fin n ↦ ν) (i := i) hZ.aestronglyMeasurable]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        probReal_univ, smul_eq_mul, one_mul]
      field_simp
      ring
    · intro i _
      exact integrable_comp_eval (μ := fun _ : Fin n ↦ ν) (i := i) hZi
    · refine Integrable.div_const ?_ _
      refine integrable_finsetSum _ fun i _ ↦ ?_
      exact integrable_comp_eval (μ := fun _ : Fin n ↦ ν) (i := i) hZi
    · exact integrable_const _
  have hGnn : 0 ≤ᵐ[μ] G := ae_of_all _ fun s ↦ by
    simp only [hG, Pi.zero_apply]
    exact add_nonneg (div_nonneg (Finset.sum_nonneg fun i _ ↦ h0 _) hnR.le) hEZ
  have hmk := mul_meas_ge_le_integral_of_nonneg hGnn hGi (t / 2)
  rw [hGint] at hmk
  have h2 : μ.real {s | t / 2 ≤ G s} ≤ 4 * (∫ x, Z x ∂ν) / t := by
    rw [le_div_iff₀ ht]; nlinarith
  exact (measureReal_mono hsub).trans h2

lemma key (ν : Measure E) [IsProbabilityMeasure ν] (w : E → ℝ) (hw : Measurable w)
    (hpos : ∀ x, 0 ≤ w x) (hint : Integrable w ν) (n : ℕ) (hn : 0 < n) (R t : ℝ) (hR : 0 < R)
    (ht : 0 < t) :
    (Measure.pi fun _ : Fin n ↦ ν).real {s | t ≤ |(∑ i, w (s i)) / (n : ℝ) - ∫ x, w x ∂ν|} ≤
      R ^ 2 / ((n : ℝ) * t ^ 2) + 4 * (∫ x, max (w x - R) 0 ∂ν) / t := by
  set Y : E → ℝ := fun x ↦ min (w x) R with hYd
  set Z : E → ℝ := fun x ↦ max (w x - R) 0 with hZd
  have hYm : Measurable Y := hw.min measurable_const
  have hZm : Measurable Z := (hw.sub measurable_const).max measurable_const
  have hYi : Integrable Y ν := (MemLp.of_bound hYm.aestronglyMeasurable R
    (ae_of_all _ fun x ↦ by
      simp only [Y, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_min (hpos x) hR.le)]; exact min_le_right _ _)).integrable le_rfl
  have hZi : Integrable Z ν := hint.mono hZm.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    simp only [Z, Real.norm_eq_abs]
    rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (hpos x)]
    exact max_le (by linarith) (hpos x))
  have hwYZ : ∀ x, w x = Y x + Z x := fun x ↦ by
    simp only [Y, Z]
    rcases le_total (w x) R with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  have hint_eq : ∫ x, w x ∂ν = (∫ x, Y x ∂ν) + ∫ x, Z x ∂ν := by
    rw [← integral_add hYi hZi]; exact integral_congr_ae (ae_of_all _ hwYZ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : {s : Fin n → E | t ≤ |(∑ i, w (s i)) / (n : ℝ) - ∫ x, w x ∂ν|} ⊆
      {s | t / 2 ≤ |(∑ i, Y (s i)) / (n : ℝ) - ∫ x, Y x ∂ν|} ∪
      {s | t / 2 ≤ |(∑ i, Z (s i)) / (n : ℝ) - ∫ x, Z x ∂ν|} := by
    intro s hs
    simp only [Set.mem_setOf_eq, Set.mem_union] at hs ⊢
    have hsplit : (∑ i, w (s i)) / (n : ℝ) - ∫ x, w x ∂ν =
        ((∑ i, Y (s i)) / (n : ℝ) - ∫ x, Y x ∂ν) + ((∑ i, Z (s i)) / (n : ℝ) - ∫ x, Z x ∂ν) := by
      rw [hint_eq, Finset.sum_congr rfl fun i _ ↦ hwYZ (s i), Finset.sum_add_distrib, add_div]
      ring
    rw [hsplit] at hs
    have := hs.trans (abs_add_le _ _)
    by_contra hcon
    push_neg at hcon
    linarith [hcon.1, hcon.2]
  have h1 := cheb_part ν Y hYm R (fun x ↦ le_min (hpos x) hR.le) (fun x ↦ min_le_right _ _) n hn t ht
  have h2 := markov_part ν Z hZm (fun x ↦ le_max_right _ _) hZi n hn t ht
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add h1 h2

end OMA.H244891

theorem OMA.solution : type_of% @OMA.S_mo_244891.main := by
  intro d n P Q hP hQ hn ν μ m hm R t hR ht
  have hmpos : 0 < m := div_pos (Real.sqrt_pos.2 hP.det_pos) (Real.sqrt_pos.2 hQ.det_pos)
  have hwm : Measurable (OMA.S_mo_244891.weight P Q) := by
    unfold OMA.S_mo_244891.weight
    fun_prop
  have hint : Integrable (OMA.S_mo_244891.weight P Q) ν := by
    by_contra h
    rw [integral_undef h] at hm
    exact hmpos.ne hm
  have := OMA.H244891.key ν (OMA.S_mo_244891.weight P Q) hwm
    (fun x ↦ (Real.exp_pos _).le) hint n hn R t hR ht
  rw [hm] at this
  exact this
