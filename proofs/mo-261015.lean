import OMAStatements.S_mo_261015
import Mathlib
-- Credit: @marcusbuffett (the asker noted in an answer that it fails even for deterministic
-- sequences)

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261015.main) := fun h => by
  have := h Unit _ (Measure.dirac ()) inferInstance ⊥ (fun _ _ => 1) (fun k _ => (1 / 2) ^ k / 4) (3 / 2)
    (fun _ => 2) (fun _ => measurable_const) (fun _ => measurable_const)
    (fun _ => integrable_const _) (fun _ _ => one_pos)
    (fun k _ => ⟨by positivity, by linarith [pow_le_one₀ (n := k) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]⟩)
    (fun n => by
      rw [condExp_const (Filtration.le ⊥ n)]
      refine Filter.Eventually.of_forall fun _ => ?_
      simp only [mul_one, ← Finset.sum_div]
      linarith [sum_geometric_two_le (n + 1)])
    (isStoppingTime_const _ 2) ⟨2, fun _ => le_rfl⟩
  simp [Finset.prod_range_succ] at this
  norm_num at this
