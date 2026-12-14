import OMAReductions.R_OeisA109227_conjecture_R1
import Mathlib

/-! The first three terms are `a 0 = 0`, `a 1 = 1` and `a 2 = 11`, already computed in the
statement file (`OeisA109227.a_0`, `a_1`, `a_2`). -/

theorem OMA.solution : OMA.R_OeisA109227_conjecture_R1.H2 := by
  intro n hn
  interval_cases n
  · simp [OeisA109227.a_0]
  · simp [OeisA109227.a_1]
  · simp [OeisA109227.a_2]
