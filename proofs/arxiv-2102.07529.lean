import OMAStatements.S_arxiv_2102_07529
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_07529.main := by
  intro a b m₁ m₂ m₃ m₄ bottom left right top h1 h2 h3 h4
  cases a <;> cases b <;> cases m₁ <;> cases m₂ <;> cases m₃ <;> cases m₄ <;>
    simp [OMA.S_arxiv_2102_07529.surgery] at h1 h2 h3 h4 <;>
    first | decide | (exfalso; omega)
