import OMAStatements.S_mo_214397

open MeasureTheory

namespace OMAHelper

lemma helperA {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A‖ ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_sq (norm_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h : (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A x) i = ∑ j, A i j * x j := rfl
  rw [h]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end OMAHelper

theorem OMA.solution : type_of% @OMA.S_mo_214397.main := by
  intro Ω _ μ _ n X hX t ht
  set M : Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ ω, X ω i j ∂μ with hM
  set Y : Ω → ℝ := fun ω => ∑ i, ∑ j, (X ω i j - M i j) ^ 2 with hY
  have hsub : {ω | t ≤ |‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (X ω)‖ -
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M‖|} ⊆ {ω | t ^ 2 ≤ Y ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have h1 := abs_norm_sub_norm_le (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (X ω))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M)
    rw [← map_sub] at h1
    have h2 := OMAHelper.helperA (X ω - M)
    have h3 : t ≤ Real.sqrt (Y ω) := by
      simp only [Matrix.sub_apply] at h2
      linarith
    have hY0 : 0 ≤ Y ω := by positivity
    calc t ^ 2 ≤ Real.sqrt (Y ω) ^ 2 := by gcongr
      _ = Y ω := Real.sq_sqrt hY0
  have hint : ∀ i j, Integrable (fun ω => (X ω i j - M i j) ^ 2) μ := by
    intro i j
    have : MemLp (fun ω => X ω i j - M i j) 2 μ := (hX i j).sub (memLp_const _)
    exact this.integrable_sq
  have hYint : Integrable Y μ := by
    simp only [hY]
    exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint i j))
  have hYE : ∫ ω, Y ω ∂μ = ∑ i, ∑ j, ProbabilityTheory.variance (fun ω => X ω i j) μ := by
    simp only [hY]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint i j))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finset_sum _ (fun j _ => hint i j)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ProbabilityTheory.variance_eq_integral (hX i j).aestronglyMeasurable.aemeasurable]
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall (fun ω => (by positivity : (0:ℝ) ≤ Y ω))) hYint (t ^ 2)
  have hmono : μ.real {ω | t ≤ |‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (X ω)‖ -
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) M‖|} ≤ μ.real {ω | t ^ 2 ≤ Y ω} :=
    measureReal_mono hsub
  rw [le_div_iff₀ (by positivity), ← hYE]
  nlinarith [hmk, hmono, sq_nonneg t]
