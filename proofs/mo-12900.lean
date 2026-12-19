import OMAStatements.S_mo_12900
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_12900.main := by
  intro E _ _ _ f hf _ a b hab hfab y
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hD : ∀ t, HasDerivAt (fun t => ‖f t - y‖ ^ 2) (2 * inner ℝ (f t - y) (deriv f t)) t := by
    intro t
    have := ((hd t).hasDerivAt.sub_const y).norm_sq
    simpa using this
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_zero hab
    (fun t _ => (hD t).continuousAt.continuousWithinAt) (by simp [hfab]) (fun t _ => hD t)
  refine ⟨⟨(c, y - f c), ?_⟩, by simp⟩
  have : inner ℝ (f c - y) (deriv f c) = 0 := by linarith
  have h2 : y - f c = -(f c - y) := by abel
  simp only [h2, inner_neg_left, this, neg_zero]
