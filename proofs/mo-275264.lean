import OMAStatements.S_mo_275264
open CategoryTheory
-- Term mode: components L.map of inverse paths from b; naturality from h on a loop; converse by cancelling the iso component.
theorem OMA.solution : type_of% @OMA.S_mo_275264.main := fun _ _ _ L hc => let p x := inv (hc x).some;
  ⟨fun h => ⟨NatIso.ofComponents (fun x => L.mapIso (asIso (p x))) fun {x y} f => by
    simpa using congrArg (L.map (p x) ≫ ·) (h (inv (p x) ≫ f ≫ p y))⟩,
  fun ⟨e⟩ _ => by simp [← cancel_mono_id (e.hom.app _)]⟩
