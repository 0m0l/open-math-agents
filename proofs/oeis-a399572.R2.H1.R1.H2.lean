import OMAReductions.R_oeis_a399572_R2_H1_R1

-- The descent lemma of @icypeppers in oeis-a399572.R2 already forces b = 0
-- in this branch of @kimihiro64's split. The triangular condition is unnecessary.
theorem OMA.solution : OMA.R_oeis_a399572_R2_H1_R1.H2 := by
  intro a b c k _ hb _ hba _ _ h _
  exact False.elim ((Nat.ne_of_gt hb) (OMA.R_oeis_a399572_R2.boundary h hba).2.1)
