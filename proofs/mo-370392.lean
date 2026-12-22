import OMAStatements.S_mo_370392
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_370392.main := by
  intro L hL
  have h : ∀ n : ℕ, OMA.S_mo_370392.moment L n = (1 - (-1 : ℝ)^(n+1)) * L^n / (2*((n:ℝ)+1)) := by
    intro n
    unfold OMA.S_mo_370392.moment
    rw [integral_pow, neg_pow L (n+1)]
    have : L ≠ 0 := hL.ne'
    field_simp
    ring
  have h1 := h 1
  have h2 := h 2
  have h4 := h 4
  norm_num at h1 h2 h4
  refine ⟨h, h1, ?_, ?_⟩
  · rw [h4, h2]; ring
  · rw [h4, h2]
    intro e
    have : 0 < L^4 := by positivity
    nlinarith
