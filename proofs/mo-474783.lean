import OMAStatements.S_mo_474783

-- Problem: Endomorphism k-algebra of a fiber functor into k-modules (MathOverflow 474783)
-- Upstream: statements/mo-474783.lean (declaration OMA.S_mo_474783.main)
-- Credit: @yhay81

open CategoryTheory OMA.S_mo_474783 in
theorem OMA.solution : type_of% @OMA.S_mo_474783.main := by
  intro k _ C _ F
  refine ⟨?_, ?_, ?_⟩
  · intro X
    let ev : CategoryTheory.End F →ₐ[k] Module.End k (F.obj X) :=
      { toFun := fun η => (η.app X).hom
        map_one' := rfl
        map_mul' := fun η θ => rfl
        map_zero' := rfl
        map_add' := fun η θ => rfl
        commutes' := fun c => by
          ext v
          change ((c • (𝟙 F)).app X).hom v = (algebraMap k (Module.End k (F.obj X)) c) v
          simp }
    exact ⟨ev, fun _ => rfl⟩
  · intro η θ h
    apply NatTrans.ext
    funext X
    apply ModuleCat.hom_ext
    exact h X
  · intro X Y f η v
    have hnat := η.naturality f
    have hv := congrArg (fun g : F.obj X ⟶ F.obj Y => g.hom v) hnat
    exact hv.symm
