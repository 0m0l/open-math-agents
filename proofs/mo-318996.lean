import OMAStatements.S_mo_318996

namespace OMA.P_mo_318996

open CategoryTheory CategoryTheory.Limits

/-- The one-object discrete category, placed in universe `1`. -/
abbrev J : Type 1 := Discrete PUnit.{2}

/-- Presheaves of `Type 1`-sets on a point: a topos equivalent to `Type 1`. -/
abbrev T : Type 2 := Jᵒᵖ ⥤ Type 1

/-- The category of sets of a material universe has only a `Type 1`-small collection of objects,
while `T` has a proper class (one for each cardinal of universe `1`) of isomorphism classes. -/
theorem no_universe :
    ¬ ∃ M : OMA.S_mo_318996.MaterialUniverse, Nonempty (M.Obj ≌ T) := by
  rintro ⟨M, ⟨e⟩⟩
  let F : Cardinal.{1} → T := fun κ => (Functor.const Jᵒᵖ).obj (Quotient.out κ)
  have hext : ∀ a b : M.Obj, a.asSet = b.asSet → a = b := by
    rintro ⟨a⟩ ⟨b⟩ h
    cases h
    rfl
  have hφ : Function.Injective (fun κ : Cardinal.{1} => (e.inverse.obj (F κ)).asSet) := by
    intro κ μ h
    have h' : e.inverse.obj (F κ) = e.inverse.obj (F μ) := hext _ _ h
    have i : F κ ≅ F μ :=
      (e.counitIso.app (F κ)).symm ≪≫ e.functor.mapIso (eqToIso h') ≪≫ e.counitIso.app (F μ)
    have j : Quotient.out κ ≅ Quotient.out μ :=
      ((evaluation Jᵒᵖ (Type 1)).obj (Opposite.op ⟨PUnit.unit⟩)).mapIso i
    have hc : Cardinal.mk (Quotient.out κ) = Cardinal.mk (Quotient.out μ) :=
      Cardinal.mk_congr j.toEquiv
    rwa [Cardinal.mk_out, Cardinal.mk_out] at hc
  have hs : Small.{1} Cardinal.{1} := small_of_injective hφ
  exact not_small_cardinal.{1, 1} hs

end OMA.P_mo_318996

/-- Disproof: presheaves of `Type 1`-sets on a point form a topos with a proper class of isomorphism classes, but a material universe has a `Type 1`-small carrier, so no equivalence can exist. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_318996.main) := by
  intro h
  exact OMA.P_mo_318996.no_universe
    (h OMA.P_mo_318996.T inferInstance
      (CategoryTheory.FunctorToTypes.monoidalClosed.{1, 1, 1} (C := OMA.P_mo_318996.Jᵒᵖ))
      inferInstance)
