import OMAStatements.S_mo_427230
import Mathlib

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_427230.main := by
  intro C _
  have key : ∀ [HasColimit (𝟭 C)], Nonempty (IsTerminal (colimit (𝟭 C))) := by
    intro _
    have hL : colimit.ι (𝟭 C) (colimit (𝟭 C)) = 𝟙 _ := by
      apply colimit.hom_ext
      intro X
      simpa using colimit.w (𝟭 C) (colimit.ι (𝟭 C) X)
    refine ⟨IsTerminal.ofUniqueHom (fun X => colimit.ι (𝟭 C) X) (fun X f => ?_)⟩
    have := colimit.w (𝟭 C) f
    simp only [Functor.id_map] at this
    rw [← this, hL, Category.comp_id]
  refine ⟨⟨fun h => ?_, fun h => inferInstance⟩, key⟩
  obtain ⟨t⟩ := key
  exact t.hasTerminal
