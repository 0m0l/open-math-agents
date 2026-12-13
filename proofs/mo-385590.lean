import OMAStatements.S_mo_385590
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_385590.main := by
  intro X Y _ _ _ _ Φ ψ hbot u
  apply le_antisymm
  · apply iSup_le
    intro f
    by_cases hf : ψ (Φ f) = ⊤
    · rw [hf]
      simp
    · refine le_iSup_of_le (⟨Φ f, ⟨f, rfl⟩, hf⟩ : {g : Y // g ∈ Set.range Φ ∧ ψ g ≠ ⊤}) ?_
      apply EReal.sub_le_sub _ le_rfl
      exact le_iSup_of_le (⟨f, rfl⟩ : {f' : X // Φ f' = Φ f}) le_rfl
  · apply iSup_le
    rintro ⟨g, hg, htop⟩
    dsimp only
    rw [EReal.sub_le_iff_le_add (Or.inl (hbot g)) (Or.inl htop)]
    apply iSup_le
    rintro ⟨f, hf⟩
    dsimp only
    rw [← EReal.sub_le_iff_le_add (Or.inl (hbot g)) (Or.inl htop)]
    rw [← hf]
    exact le_iSup (fun f : X => ((u f : ℝ) : EReal) - ψ (Φ f)) f
