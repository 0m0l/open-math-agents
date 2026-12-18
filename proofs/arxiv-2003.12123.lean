import OMAStatements.S_arxiv_2003_12123
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_12123.main := by
  intro n lt h
  obtain ⟨hso, hlin, hax⟩ := h
  haveI := hso
  have tr : ∀ a b c : Fin n, lt a b → lt b c → lt a c := fun a b c h1 h2 => trans_of lt h1 h2
  constructor
  · rintro ⟨a, b, c, d, hba, hcb, had, hdc⟩
    have hca : lt c a := tr _ _ _ hcb hba
    obtain ⟨had1, had2, had3⟩ := had
    obtain ⟨hdc1, hdc2, hdc3⟩ := hdc
    have hda : OMA.S_arxiv_2003_12123.Inc lt d a := ⟨fun e => had1 e.symm, had3, had2⟩
    have hdc' : OMA.S_arxiv_2003_12123.Inc lt d c := ⟨hdc1, hdc2, hdc3⟩
    have hdb : OMA.S_arxiv_2003_12123.Inc lt d b := by
      refine ⟨?_, ?_, ?_⟩
      · intro e
        rw [e] at hdc3
        exact hdc3 hcb
      · intro hdb
        exact had3 (tr _ _ _ hdb hba)
      · intro hbd
        exact hdc3 (tr _ _ _ hcb hbd)
    have h1 := hax d c b hcb hdc' hdb
    have h2 := hax d b a hba hdb hda
    exact lt_asymm h1.2 h2.1
  · rintro ⟨a, b, c, d, hba, hdc, hcb, had⟩
    obtain ⟨had1, had2, had3⟩ := had
    obtain ⟨hcb1, hcb2, hcb3⟩ := hcb
    have hac : OMA.S_arxiv_2003_12123.Inc lt a c := by
      refine ⟨?_, ?_, ?_⟩
      · intro e
        rw [e] at hba
        exact hcb3 hba
      · intro hac
        exact hcb3 (tr _ _ _ hba hac)
      · intro hca
        exact had3 (tr _ _ _ hdc hca)
    obtain ⟨hac1, hac2, hac3⟩ := hac
    have h1 := hax a d c hdc ⟨had1, had2, had3⟩ ⟨hac1, hac2, hac3⟩
    have h2 := hax c b a hba ⟨hcb1, hcb2, hcb3⟩ ⟨fun e => hac1 e.symm, hac3, hac2⟩
    exact lt_asymm h1.2 h2.2
