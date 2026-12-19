import OMAStatements.S_arxiv_1801_04636
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_04636.main := by
  intro M _ _ K hK hinv f hf t
  constructor
  · rintro _ ⟨x, ⟨hxK, hx⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    obtain ⟨m, hm⟩ := (hK.image hf).bddBelow
    have hlow : ∀ n : ℕ, m ≤ f (OMA.S_arxiv_1801_04636.orbit (n : ℤ) x) := fun n =>
      hm (Set.mem_image_of_mem f (hinv x hxK (n : ℤ)))
    exact Filter.limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_le Filter.atTop hlow)
      (Filter.Eventually.of_forall (fun n : ℕ => hx (n : ℤ)))
  · rintro _ ⟨x, ⟨hxK, hx⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    exact ciSup_le (fun n => hx n)
