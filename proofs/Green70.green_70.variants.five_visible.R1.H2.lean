import OMAReductions.R_Green70_green_70_variants_five_visible_R1
import Mathlib

/-! A single point of P is a collinear subset of size one. -/


theorem OMA.solution : OMA.R_Green70_green_70_variants_five_visible_R1.H2 := fun P hP =>
  let ⟨p, hp⟩ := Finset.card_pos.1 hP
  ⟨{p}, by simpa, by simp, by simpa using collinear_singleton ℝ p⟩
