import OMAStatements.S_mo_195572

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_195572.main := by
  intro V U V' U' i _ p pU j _ _
  refine ⟨PushoutCocone.mk (inv pU ≫ j) (𝟙 V') (by simp), ⟨?_⟩, ⟨Iso.refl V'⟩⟩
  refine PushoutCocone.IsColimit.mk _ (fun s => s.inr)
    (fun s => by
      rw [Category.assoc, ← s.condition, IsIso.inv_hom_id_assoc])
    (fun s => by simp)
    (fun s m _ hm => by simpa using hm)
