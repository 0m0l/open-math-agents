import OMAStatements.S_arxiv_1906_09006

private def trivialOperad : OMA.S_arxiv_1906_09006.Operad where
  ops n := PLift (n = 1)
  unit := ⟨rfl⟩
  comp {_ _} c d := ⟨by
    rcases c with ⟨rfl⟩
    simp [Fin.sum_univ_one]
    exact (d 0).down⟩
  relabel {m n} e c := ⟨by
    have hmn : m = n := by simpa using Fintype.card_congr e
    exact hmn ▸ c.down⟩
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  comp_relabel _ _ _ _ _ _ := rfl
  unit_comp _ := rfl
  comp_unit _ := rfl
  assoc _ _ _ := rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_09006.main) := by
  intro h
  have hsurj := (h trivialOperad 2).2
  obtain ⟨c, _⟩ := hsurj ⟨fun _ x => x 0, fun _ _ _ _ => rfl⟩
  exact absurd c.down (by decide)
