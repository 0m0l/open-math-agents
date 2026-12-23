import OMAStatements.S_mo_344571

open OMA.S_mo_344571

open CategoryTheory MonoidalCategory

namespace OMA.P_mo_344571

theorem fin_hom (V W : FGModuleCat (ZMod 2)) : Finite (V ⟶ W) :=
  Module.finite_of_finite (ZMod 2)

theorem id_ne_zero :
    (𝟙 (FGModuleCat.of (ZMod 2) (ZMod 2)) : _ ⟶ _) ≠ 0 := by
  intro h
  have := congrArg (fun (f : FGModuleCat.of (ZMod 2) (ZMod 2) ⟶ FGModuleCat.of (ZMod 2) (ZMod 2)) =>
    ((forget₂ (FGModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).map f).hom (1 : ZMod 2)) h
  simp at this
  exact one_ne_zero (α := ZMod 2) this

end OMA.P_mo_344571

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344571.main) := by
  intro h
  obtain ⟨B, _, _, _, e, _⟩ := @h (ZMod 2) _ (FGModuleCat (ZMod 2)) _ _ _ _ _ _
    BraidedCategory.rigidCategoryOfRightRigidCategory (forget₂ _ _) _ _ _
    (fun X => ⟨X.property, inferInstance⟩)
  have hfin : ∀ X Y : ModuleCat.{0} B, Finite (X ⟶ Y) := fun X Y =>
    have := OMA.P_mo_344571.fin_hom (e.inverse.obj X) (e.inverse.obj Y)
    Finite.of_equiv _ e.fullyFaithfulInverse.homEquiv.symm
  rcases subsingleton_or_nontrivial B with hB | hB
  · apply OMA.P_mo_344571.id_ne_zero
    apply e.functor.map_injective
    have : ∀ M : ModuleCat.{0} B, Subsingleton M := fun M => Module.subsingleton B M
    ext x
    exact Subsingleton.elim _ _
  · have := hfin (ModuleCat.of B B) (ModuleCat.of B (ℕ →₀ B))
    have hinj : Function.Injective (fun v : ℕ →₀ B =>
        (ModuleCat.ofHom (LinearMap.toSpanSingleton B _ v) :
          ModuleCat.of B B ⟶ ModuleCat.of B (ℕ →₀ B))) := by
      intro v w hvw
      have := congrArg (fun f => f.hom (1 : B)) hvw
      simpa using this
    exact (Infinite.of_injective _ hinj).not_finite this
