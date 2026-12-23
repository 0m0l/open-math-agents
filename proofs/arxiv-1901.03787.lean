import OMAStatements.S_arxiv_1901_03787

open OMA.S_arxiv_1901_03787

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03787.main := by
  intro p w hw
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [Finsupp.mapRange_apply]
    exact min_le_left _ _
  · refine ⟨(w.1 + w.2).mapRange (min (p - 1)) (Nat.min_zero _) - w.1, ?_, ?_, ?_⟩
    · intro i
      have h1 := hw i
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.mapRange_apply, Finsupp.coe_add,
        Pi.add_apply]
      rcases min_cases (p - 1) (w.1 i + w.2 i) with h | h <;> omega
    · ext i
      have h1 := hw i
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.mapRange_apply, Finsupp.coe_add,
        Pi.add_apply]
      rcases min_cases (p - 1) (w.1 i + w.2 i) with h | h <;> omega
    · ext i
      have h1 := hw i
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.mapRange_apply, Finsupp.coe_add,
        Pi.add_apply]
      rcases min_cases (p - 1) (w.1 i + w.2 i) with h | h <;> omega
  · rintro x hx ⟨m, hm, h1, h2⟩
    refine ⟨(w.1 + w.2).mapRange (min (p - 1)) (Nat.min_zero _) - x.1, ?_, ?_, ?_⟩
    · intro i
      have a := hw i
      have b := hx i
      have c1 := hm i
      have d1 := congrArg (fun f => f i) h1
      have d2 := congrArg (fun f => f i) h2
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.mapRange_apply, Finsupp.coe_add,
        Pi.add_apply] at d1 d2 ⊢
      rcases min_cases (p - 1) (w.1 i + w.2 i) with h | h <;> omega
    · ext i
      have a := hw i
      have b := hx i
      have c1 := hm i
      have d1 := congrArg (fun f => f i) h1
      have d2 := congrArg (fun f => f i) h2
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.mapRange_apply, Finsupp.coe_add,
        Pi.add_apply] at d1 d2 ⊢
      rcases min_cases (p - 1) (w.1 i + w.2 i) with h | h <;> omega
    · ext i
      have a := hw i
      have b := hx i
      have c1 := hm i
      have d1 := congrArg (fun f => f i) h1
      have d2 := congrArg (fun f => f i) h2
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.mapRange_apply, Finsupp.coe_add,
        Pi.add_apply] at d1 d2 ⊢
      rcases min_cases (p - 1) (w.1 i + w.2 i) with h | h <;> omega
