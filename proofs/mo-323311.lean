import OMAStatements.S_mo_323311
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_323311.main := by
  intro L _ C _ D _ r F G e
  refine ⟨fun {X Y} f => e.inv.app X ≫ F.map f ≫ e.hom.app Y, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
      <;> intros <;> try simp [Category.assoc]
    change e.inv.app _ ≫ (r.op ⋙ F).map _ ≫ e.hom.app _ = _
    rw [e.hom.naturality]
    simp
  · intro m hm
    funext X Y f
    simpa using congrArg (fun k => e.inv.app X ≫ k) (hm.2.2.2 X Y f)