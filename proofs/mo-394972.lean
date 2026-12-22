import OMAStatements.S_mo_394972

open scoped Cardinal
open OMA.S_mo_394972

theorem OMA.solution : type_of% @OMA.S_mo_394972.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    refine ⟨id, fun X hX => ?_⟩
    simpa using hX
  · intro A B C ⟨F, hF⟩ ⟨G, hG⟩
    refine ⟨G ∘ F, fun X hX => ?_⟩
    rw [Set.image_comp]
    exact hG (F '' X) (hF X hX)
  · intro A B ⟨F, hF⟩ hA
    apply le_csInf (hA.image _)
    rintro _ ⟨X, hX, rfl⟩
    have hmem : #(F '' X) ∈ (fun Y : Set (ℕ → ℕ) => #Y) '' B :=
      ⟨F '' X, hF X hX, rfl⟩
    exact (csInf_le (OrderBot.bddBelow _) hmem).trans Cardinal.mk_image_le
