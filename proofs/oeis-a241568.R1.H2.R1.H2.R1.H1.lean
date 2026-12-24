import OMAReductions.R_oeis_a241568_R1_H2_R1_H2_R1

private theorem possible : ∀ i : Fin 501, (i.val % 24 = 1 ∨ i.val % 24 = 23) →
    (i.val % 5 = 1 ∨ i.val % 5 = 4) → i.val % 13 ∈ ([4,9] : List ℕ) →
    i.val = 121 ∨ i.val = 191 := by decide +kernel

private theorem nonsquare : ¬ IsSquare (21 : ZMod 191) := by
  unfold IsSquare
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a241568_R1_H2_R1_H2_R1.H1 := by
  intro p hp _ h h24 h5 h13
  have e : p = 121 ∨ p = 191 := possible ⟨p,by omega⟩ h24 h5 h13
  rcases e with rfl | rfl
  · norm_num at hp
  · exact ⟨21, by decide, by decide, ⟨8, by decide⟩, nonsquare⟩
