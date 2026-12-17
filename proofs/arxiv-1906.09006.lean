import OMAStatements.S_arxiv_1906_09006

open OMA.S_arxiv_1906_09006

private def trivialOperad : Operad where
  ops n := PLift (n = 1)
  unit := ⟨rfl⟩
  comp {k} {j} c d := ⟨by
    rcases c with ⟨rfl⟩
    simp [(d 0).down]⟩
  relabel {m n} e c := ⟨by
    rcases c with ⟨rfl⟩
    have h := Fintype.card_congr e
    simp only [Fintype.card_fin] at h
    exact h.symm⟩
  relabel_refl _ := Subsingleton.elim _ _
  relabel_trans _ _ _ := Subsingleton.elim _ _
  comp_relabel _ _ _ _ _ _ := Subsingleton.elim _ _
  unit_comp _ := Subsingleton.elim _ _
  comp_unit _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_09006.main) := by
  intro h
  let e : EndOp trivialOperad 2 :=
    { app := fun _ x => x 0
      naturality := fun _ _ _ _ => rfl }
  rcases (h trivialOperad 2).2 e with ⟨c, _⟩
  exact absurd c.down (by decide)
