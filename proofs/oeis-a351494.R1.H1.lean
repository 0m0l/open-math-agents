import OMAReductions.R_oeis_a351494_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a351494_R1.H1 := by
  intro n hn hsq x hx
  apply hsq
  have h : ((n + 1 : ℕ) : ℚ) = (n * x + 1) ^ 2 := by
    push_cast
    linear_combination (-(n:ℚ)) * hx
  have : IsSquare ((n + 1 : ℕ) : ℚ) := ⟨n * x + 1, by rw [h]; ring⟩
  exact (Rat.isSquare_natCast_iff).1 this
