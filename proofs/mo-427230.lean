import OMAStatements.S_mo_427230
import Mathlib

/-!
Let the identity functor have a colimit `X` with legs `ι j : j ⟶ X`. Naturality gives
`f ≫ ι k = ι j` for every `f : j ⟶ k`. In particular `ι j ≫ ι X = ι j`, so `ι X` is the identity
by the uniqueness part of the colimit, and then every `m : j ⟶ X` equals `m ≫ ι X = ι j`: the
object `X` is terminal. Conversely a terminal object of the index category gives a colimit of any
diagram, here of the identity functor.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_427230.main := by
  intro C _
  have key : ∀ [HasColimit (𝟭 C)], Nonempty (IsTerminal (colimit (𝟭 C))) := by
    intro _
    have hw : ∀ {j k : C} (f : j ⟶ k), f ≫ colimit.ι (𝟭 C) k = colimit.ι (𝟭 C) j :=
      fun f => colimit.w (𝟭 C) f
    have hid : (colimit.ι (𝟭 C) (colimit (𝟭 C)) : colimit (𝟭 C) ⟶ colimit (𝟭 C)) =
        𝟙 (colimit (𝟭 C)) := by
      refine colimit.hom_ext fun j => ?_
      rw [Category.comp_id]
      exact hw (colimit.ι (𝟭 C) j)
    refine ⟨IsTerminal.ofUniqueHom (fun j => colimit.ι (𝟭 C) j) fun j m => ?_⟩
    have h := hw m
    rw [hid, Category.comp_id] at h
    exact h
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, key⟩
  · obtain ⟨t⟩ := @key h
    exact @hasTerminal_of_unique C _ (colimit (𝟭 C)) (fun Y => ⟨t.from Y⟩)
      (fun Y => ⟨fun a b => t.hom_ext a b⟩)
  · exact HasColimit.mk ⟨_, colimitOfDiagramTerminal terminalIsTerminal (𝟭 C)⟩
