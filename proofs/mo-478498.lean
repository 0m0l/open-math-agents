import OMAStatements.S_mo_478498
import Mathlib

-- Same counterexample as the merged proof: P = {xy < 1} and Q = {(1 - x)y < 1} are semialgebraic, P ∩ Q lies in
-- {y < 2}, and the points (1/2, M + 2) are within 1 of P and of Q but at distance ≥ M from P ∩ Q.
open MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478498.main) := fun h => by
  have hne : ({p | p 0 * p 1 < 1} ∩ {p | (1 - p 0) * p 1 < 1} : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨0, by simp⟩
  obtain ⟨C, hC, θ, hθ, hx⟩ := h 2 _ _ ⟨1, fun _ => [], fun _ => [1 - X 0 * X 1], by ext; simp⟩
    ⟨1, fun _ => [], fun _ => [1 - (1 - X 0) * X 1], by ext; simp⟩ hne
  set M := (C + 1) ^ θ⁻¹
  have hd (a : ℝ) : dist !₂[1 / 2, M + 2] !₂[a, M + 2] = |1 / 2 - a| := by
    rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs]
  have h3 : M ≤ Metric.infDist !₂[1 / 2, M + 2] (_ ∩ _) := (Metric.le_infDist hne).2 fun y hy => by
    have := (le_abs_self _).trans ((Real.dist_eq _ _).symm.le.trans
      (PiLp.dist_apply_le !₂[1 / 2, M + 2] y 1))
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hy
    simp at this
    nlinarith
  refine absurd ((hx !₂[1 / 2, M + 2]).trans (mul_le_of_le_one_right hC.le (max_le ?_ ?_))) ?_
  · exact (Metric.infDist_le_dist_of_mem (y := !₂[0, M + 2]) (by simp)).trans (by rw [hd]; norm_num)
  · exact (Metric.infDist_le_dist_of_mem (y := !₂[1, M + 2]) (by simp)).trans (by rw [hd]; norm_num)
  linarith [Real.rpow_inv_rpow (by linarith : 0 ≤ C + 1) hθ.ne',
    Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h3 hθ.le]
