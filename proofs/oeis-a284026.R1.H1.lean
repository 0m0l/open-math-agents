import OMAReductions.R_oeis_a284026_R1

open OMA.S_oeis_a284026
open OMA.R_oeis_a284026_R1
open OMA.R_oeis_a284026_R1.Rule782

private lemma axis_forces_offaxis (t : ℕ) (ht : 22 ≤ t)
    (hx : cell 782 t 1 0 = true) : cell 782 t 2 1 = true := by
  have hnext := (safeAxis (t + 1) (by omega)).2
  have hdark := (safeAxis t ht).2
  have hmid := (good safeAxis t ht).2
  have h3 : cell 782 t 3 0 = false := hmid 3 (by decide) (by omega)
  rw [cell_succ] at hnext
  norm_num only at hnext
  simp only [Int.reduceAdd, Int.reduceSub, hdark, h3, hx,
    show cell 782 t 2 (-1) = cell 782 t 2 1 from cell_neg_j t 2 1] at hnext
  cases hz : cell 782 t 2 1
  · rw [hz] at hnext
    contradiction
  · rfl

private lemma diagonal_next_of_axis (t : ℕ) (ht : 22 ≤ t)
    (hx : cell 782 t 1 0 = true) (hz : cell 782 t 2 1 = true) :
    cell 782 (t + 1) 1 1 = true := by
  rw [cell_succ]
  norm_num only
  simp only [Int.reduceAdd, Int.reduceSub, hx, hz,
    show cell 782 t 0 1 = cell 782 t 1 0 from cell_swap t 1 0,
    show cell 782 t 1 2 = cell 782 t 2 1 from cell_swap t 2 1,
    show cell 782 t 1 (-1) = cell 782 t 1 1 from cell_neg_j t 1 1]
  cases cell 782 t 1 1 <;> rfl

private lemma axis_two_of_axis (t : ℕ) (ht : 22 ≤ t)
    (hx : cell 782 t 1 0 = true) : cell 782 (t + 2) 1 0 = false := by
  have hz := axis_forces_offaxis t ht hx
  have hy := diagonal_next_of_axis t ht hx hz
  have hsafe := safeAxis (t + 1) (by omega)
  rw [show t + 2 = (t + 1) + 1 by omega, cell_succ]
  norm_num only
  simp only [Int.reduceAdd, Int.reduceSub, hsafe.1, hsafe.2, hy,
    show cell 782 (t + 1) 0 1 = cell 782 (t + 1) 1 0 from cell_swap (t + 1) 1 0,
    show cell 782 (t + 1) 1 (-1) = cell 782 (t + 1) 1 1 from cell_neg_j (t + 1) 1 1]
  cases cell 782 (t + 1) 1 0 <;> rfl

theorem OMA.solution : OMA.R_oeis_a284026_R1.H1 := by
  intro t ht hx
  exact axis_two_of_axis t ht hx
