import OMAStatements.S_arxiv_2105_08580
import Mathlib
open OMA.S_arxiv_2105_08580

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_08580.main := by
  have A : H 3 ![[2], [1], [1, 1]] ![0, 1, 2] = {-2, -1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3} := by
    simp only [H, Fin.sum_univ_three]
    decide
  have B : H 2 ![[3, 1], [2, 1, 1]] ![0, 2] = {-2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5} := by
    simp only [H, Fin.sum_univ_two]
    decide
  rw [A, B]
  refine ⟨rfl, by decide, by decide, by decide, ?_, rfl, by decide, by decide⟩
  intro e he
  have h (i : ℤ) (hi : 0 < i) (hi' : i ≤ 3) : ¬ e ∣ i := fun hd => by
    have := Int.le_of_dvd hi hd
    omega
  have h1 := h 1 (by decide) (by decide)
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  simp [Multiset.filter_cons, h1, h2, h3]
