import OMAReductions.R_oeis_a056636_R1

open OMA.S_oeis_a056636

private theorem table_even :
    ∀ i : Fin terms.length, terms.getD i.val 0 % 2 = 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a056636_R1.H1 := by
  intro i hi
  exact Nat.even_iff.mpr (table_even ⟨i, hi⟩)
