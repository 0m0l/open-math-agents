import OMAStatements.S_mo_383039
import Mathlib

-- Problem: mo-383039
-- Upstream: https://mathoverflow.net/questions/383039
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_383039

open MvPolynomial OMA.S_mo_383039 Topology

lemma rootBound {d : ℕ} (hd : 0 < d) (a : Fin d → ℂ) (z : ℂ)
    (he : z ^ d + ∑ k : Fin d, a k * z ^ k.val = 0) :
    ‖z‖ ≤ max 1 (∑ k, ‖a k‖) := by
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · exact le_max_of_le_left hz
  apply le_max_of_le_right
  apply le_of_mul_le_mul_right _ (show 0 < ‖z‖ ^ (d - 1) by positivity)
  calc
    ‖z‖ * ‖z‖ ^ (d - 1) = ‖z ^ d‖ := by
      rw [norm_pow, ← pow_succ', Nat.sub_add_cancel hd]
    _ = ‖∑ k : Fin d, a k * z ^ k.val‖ := by rw [eq_neg_of_add_eq_zero_left he, norm_neg]
    _ ≤ ∑ k : Fin d, ‖a k * z ^ k.val‖ := norm_sum_le _ _
    _ ≤ (∑ k, ‖a k‖) * ‖z‖ ^ (d - 1) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz.le (by omega)) (norm_nonneg _)

lemma bounded (n : ℕ) (V : Set (Fin n → ℂ)) (v : Fin n → ℂ)
    (g h : MvPolynomial (Fin n) ℂ) (hi : IsIntegralAt V v g h) :
    IsLocallyBoundedAt V v g h := by
  obtain ⟨d, p, q, hd, hq, he⟩ := hi
  let A (w : Fin n → ℂ) := ∑ k : Fin d, ‖eval w (p k) / eval w q‖
  have hc : ContinuousAt A v := by
    unfold A
    apply tendsto_finsetSum
    intro k _
    exact ((continuous_eval (p k)).continuousAt.div (continuous_eval q).continuousAt hq).norm
  have hn : ∀ᶠ w in 𝓝 v, eval w q ≠ 0 ∧ A w < A v + 1 :=
    ((continuous_eval q).continuousAt.eventually_ne hq).and
      (hc.eventually (gt_mem_nhds (by linarith : A v < A v + 1)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r, hr, max 1 (A v + 1), ?_⟩
  intro w hw hdist hh
  obtain ⟨hwq, hwA⟩ := hball (Metric.mem_ball.mpr hdist)
  exact (rootBound hd (fun k => eval w (p k) / eval w q) _ (he w hw hh hwq)).trans
    (max_le_max le_rfl hwA.le)

end OMA.Aux_mo_383039

theorem OMA.solution : type_of% @OMA.S_mo_383039.main := by
  exact ⟨OMA.Aux_mo_383039.bounded, fun n V v normal g h hi =>
    normal g h (OMA.Aux_mo_383039.bounded n V v g h hi)⟩
