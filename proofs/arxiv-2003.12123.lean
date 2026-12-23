import OMAStatements.S_arxiv_2003_12123

open OMA.S_arxiv_2003_12123

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_12123.main := by
  intro n lt ⟨hstr, _hlin, hunit⟩
  have htrans := hstr.toIsTrans.trans
  have hinc_symm : ∀ {x y}, Inc lt x y → Inc lt y x := by
    intro x y ⟨hne, h1, h2⟩
    exact ⟨hne.symm, h2, h1⟩
  constructor
  · rintro ⟨a, b, c, d, hba, hcb, had, hdc⟩
    have hda := hinc_symm had
    have hdb : Inc lt d b := by
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl
        exact had.2.2 hba
      · intro h
        exact hda.2.1 (htrans d b a h hba)
      · intro h
        exact hdc.2.2 (htrans c b d hcb h)
    have h1 := hunit d b a hba hdb hda
    have h2 := hunit d c b hcb hdc hdb
    exact absurd (lt_trans h1.1 h2.2) (lt_irrefl b)
  · rintro ⟨a, b, c, d, hba, hdc, hcb, had⟩
    have hac : Inc lt a c := by
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl
        exact hcb.2.2 hba
      · intro h
        exact hcb.2.2 (htrans b a c hba h)
      · intro h
        exact had.2.2 (htrans d c a hdc h)
    have hca := hinc_symm hac
    have h1 := hunit c b a hba hcb hca
    have h2 := hunit a d c hdc had hac
    exact absurd (lt_trans h1.2 h2.2) (lt_irrefl c)
