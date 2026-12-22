import OMAStatements.S_mo_451942
-- Backward direction: the unit at T is mono and epi, so coarseness gives a retraction, making it an iso.
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_451942.main := by
  intro Q S _ _ _ L R _ _ _ a s T
  refine ⟨fun ⟨Y, ⟨i⟩⟩ A B f _ _ => ?_, fun h => ?_⟩
  · have := a.isLeftAdjoint
    have : IsIso (L.map f) := isIso_of_mono_of_epi _
    exact ⟨fun _ _ => (cancel_epi f).1, fun g => ⟨a.homEquiv B Y (inv (L.map f) ≫ (a.homEquiv A Y).symm (g ≫ i.hom)) ≫ i.inv, by simp only [← Category.assoc, ← a.homEquiv_naturality_left]; simp⟩⟩
  · have : Epi (a.unit.app T) := ⟨fun g k e => by
      simpa [cancel_mono] using congrArg (a.unit.app _ ≫ R.map ·) (by simpa [cancel_epi] using congrArg L.map e : L.map g = L.map k)⟩
    obtain ⟨g, hg : _ ≫ _ = _⟩ := (h _ _ _ (s T) this).2 (𝟙 T)
    exact ⟨_, ⟨⟨_, g, hg, (cancel_epi (a.unit.app T)).1 (by simp [reassoc_of% hg])⟩⟩⟩
