import OMAReductions.R_oeis_a351327_R1

-- Credit: @longvvy

open OMA.S_oeis_a351327

private def closedOrbit : List ℕ :=
  [2, 3, 4, 6, 7, 8, 9, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24,
    36, 49, 64, 81, 256, 324, 576, 1296, 3600, 11664, 20736, 44100, 63504, 129600]

private theorem closed_step : ∀ n ∈ closedOrbit, f n ∈ closedOrbit := by
  have h : closedOrbit.all (fun n => decide (f n ∈ closedOrbit)) = true := by decide
  intro n hn
  exact of_decide_eq_true (List.all_eq_true.mp h n hn)

private theorem closed_iterate (n j : ℕ) (hn : n ∈ closedOrbit) :
    f^[j] n ∈ closedOrbit := by
  induction j with
  | zero => exact hn
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact closed_step _ ih

theorem OMA.solution : OMA.R_oeis_a351327_R1.H1 := by
  intro k hk hterm
  obtain ⟨hpos, j, hj⟩ := hterm
  have small : ∀ n : Fin 26, 0 < n.val → f^[3] n.val = 1 ∨ n.val ∈ closedOrbit := by
    decide
  rcases small ⟨k, by omega⟩ hpos with h | h
  · exact h
  · have hm := closed_iterate k j h
    rw [hj] at hm
    exact False.elim ((by decide : 1 ∉ closedOrbit) hm)
