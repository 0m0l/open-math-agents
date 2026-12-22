import OMAReductions.R_OeisA71532_conjecture2_R1
import Mathlib

theorem OMA.solution : OMA.R_OeisA71532_conjecture2_R1.H1 := by
  rintro ⟨N, h⟩
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h0, h1⟩ := h n hn
  have h0' : (0 : ℝ) < (OeisA71532.a n : ℝ) := by exact_mod_cast h0
  have h1' : (n : ℝ) < (OeisA71532.a n : ℝ) ^ 2 := by exact_mod_cast h1
  show Real.sqrt (n : ℝ) < (OeisA71532.a n : ℝ)
  rw [Real.sqrt_lt' h0']
  exact h1'
