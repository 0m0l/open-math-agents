import OMAReductions.R_oeis_a282175_R1

theorem OMA.solution : OMA.R_oeis_a282175_R1.H2 := by
  intro c x h sx co
  have sc := (show Squarefree (30:ℕ) by decide +kernel).squarefree_of_dvd h
  have cx := Nat.Coprime.of_dvd_left h co.symm
  refine ⟨Nat.squarefree_mul_iff.mpr ⟨cx,sc,sx⟩,?_⟩
  rw [Nat.primeFactors_mul sc.ne_zero sx.ne_zero,
    Finset.card_union_of_disjoint ((Nat.disjoint_primeFactors sc.ne_zero sx.ne_zero).mpr cx)]
