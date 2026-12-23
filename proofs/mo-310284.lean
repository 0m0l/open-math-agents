import OMAStatements.S_mo_310284
import Mathlib

theorem OMA.mo310284_integrable {D : Type} [TopologicalSpace D] [CompactSpace D]
    [MeasurableSpace D] [BorelSpace D] (μ : MeasureTheory.Measure D)
    [MeasureTheory.IsFiniteMeasure μ] (g : D → ℝ) (hg : Continuous g) :
    MeasureTheory.Integrable g μ :=
  (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩).integrable μ

theorem OMA.solution : type_of% @OMA.S_mo_310284.main := by
  intro D ι _ _ _ _ _ μ _ w hw u f hf
  classical
  set c : ι → ℝ := fun i => ∫ y, u i y * f y ∂μ with hc
  have hint : ∀ i, MeasureTheory.Integrable (fun y => u i y * f y) μ := fun i =>
    OMA.mo310284_integrable μ _ ((u i).continuous.mul f.continuous)
  have hfx : ∀ x, f x = -∑ i, w i * c i * u i x := by
    intro x
    have h := hf x
    have e : (∫ y, (∑ i, w i * u i x * u i y) * f y ∂μ) = ∑ i, w i * c i * u i x := by
      have : (fun y => (∑ i, w i * u i x * u i y) * f y) =
          fun y => ∑ i, (w i * u i x) * (u i y * f y) := by
        funext y; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, MeasureTheory.integral_finsetSum _ (fun i _ => (hint i).const_mul _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MeasureTheory.integral_const_mul]; simp only [hc]; ring
    linarith
  have hS : ∑ i, w i * c i * c i = -∫ y, f y * f y ∂μ := by
    have : (fun y => -(f y * f y)) = fun y => ∑ i, (w i * c i) * (u i y * f y) := by
      funext y
      have h1 : -f y = ∑ i, w i * c i * u i y := by rw [hfx y]; ring
      calc -(f y * f y) = (-f y) * f y := by ring
        _ = (∑ i, w i * c i * u i y) * f y := by rw [h1]
        _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [← MeasureTheory.integral_neg, this,
      MeasureTheory.integral_finsetSum _ (fun i _ => (hint i).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_const_mul]
  have hpos : 0 ≤ ∫ y, f y * f y ∂μ :=
    MeasureTheory.integral_nonneg fun y => mul_self_nonneg _
  have hterm : ∀ i ∈ Finset.univ, 0 ≤ w i * c i * c i := fun i _ => by
    rw [mul_assoc]; exact mul_nonneg (hw i) (mul_self_nonneg _)
  have hz : ∀ i, w i * c i = 0 := by
    intro i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1
      (le_antisymm (by linarith) (Finset.sum_nonneg hterm)) i (Finset.mem_univ _)
    rcases mul_eq_zero.1 h0 with h | h
    · exact h
    · rw [h, mul_zero]
  ext x
  rw [hfx x]; simp [hz]
