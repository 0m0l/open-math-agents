import OMAStatements.S_arxiv_2503_04255
import Mathlib

open MeasureTheory OMA.S_arxiv_2503_04255

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_04255.main := by
  intro f g r u
  ext i j
  simp only [starPair, separable, Matrix.hadamard_apply]
  rw [Measure.volume_eq_prod, ← integral_prod_mul]
  congr 1
  ext z
  ring
