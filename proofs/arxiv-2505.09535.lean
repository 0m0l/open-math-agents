import OMAStatements.S_arxiv_2505_09535
import Mathlib

open OMA.S_arxiv_2505_09535 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_09535.main := by
  intro V _ _ B hB z
  apply Complex.ext <;>
    simp [hyperbolicPairing, tubeLift, conjugate, complexPairing, hB z.2 z.1] <;> ring
