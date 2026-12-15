import OMAReductions.R_oeis_a278834_R1

open OMA.S_oeis_a278834

theorem OMA.solution : OMA.R_oeis_a278834_R1.H1 := by
  intro n hn
  exact (by decide +kernel : ∀ i : Fin 26, v i.val ≤ 92) ⟨n, by omega⟩
