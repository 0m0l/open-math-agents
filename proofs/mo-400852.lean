import OMAStatements.S_mo_400852
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_400852.main := by
  intro n k M K p h hK hp hh ε hε
  have hc : Continuous (fun z : Fin n → ℂ => ∑ i, ‖eval z (p i)‖) :=
    continuous_finsetSum _ fun i _ => (MvPolynomial.continuous_eval (p i)).norm
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  let δ := ε / (|B| + 1)
  have hd : 0 < δ := by unfold δ; positivity
  choose q _ hq using fun i => hh i δ hd
  refine ⟨∑ i, p i * q i, ?_, ?_⟩
  · intro z hz
    simp [map_sum, hp _ z hz]
  intro z hz
  have hb : (∑ i, ‖eval z (p i)‖) < |B| + 1 := by
    exact lt_of_le_of_lt ((le_abs_self _).trans ((hB z hz).trans (le_abs_self B)))
      (lt_add_one _)
  rw [map_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ i, ‖eval z (p i)‖ * δ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_mul, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (hq i z hz).le (norm_nonneg _)
    _ = (∑ i, ‖eval z (p i)‖) * δ := (Finset.sum_mul ..).symm
    _ < (|B| + 1) * δ := mul_lt_mul_of_pos_right hb hd
    _ = ε := mul_div_cancel₀ _ (by positivity)
