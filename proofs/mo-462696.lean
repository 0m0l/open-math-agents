import OMAStatements.S_mo_462696
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_462696.main := by
  intro X G I act J σ a x₀ i₀ _ h2 h3
  refine ⟨fun g x => ?_, fun h => ?_⟩
  · show (∑' i, a i (act g x)) = J g x * ∑' i, a i x
    simp_rw [h2]
    rw [tsum_mul_left, (σ g).tsum_eq (fun i => a i x)]
  · have h' : (∑' i, a i x₀) = 0 := h
    rw [h', zero_sub, norm_neg] at h3
    exact lt_irrefl _ h3
