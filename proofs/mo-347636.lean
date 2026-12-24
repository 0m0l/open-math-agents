import OMAStatements.S_mo_347636

open CategoryTheory
open OMA.S_mo_347636

theorem OMA.solution : type_of% @OMA.S_mo_347636.main := by
  intro C _ F σ hwell hiso
  letI : ∀ X : C, IsIso (σ.app (F.obj X)) := hiso
  let e : F ≅ F ⋙ F :=
    NatIso.ofComponents (fun X => asIso (σ.app (F.obj X))) (by
      intro X Y f
      exact σ.naturality (F.map f))
  let M : Monad C :=
    { toFunctor := F
      η := σ
      μ := e.inv
      assoc := by
        intro X
        change F.map (inv (σ.app (F.obj X))) ≫ inv (σ.app (F.obj X)) =
          inv (σ.app (F.obj (F.obj X))) ≫ inv (σ.app (F.obj X))
        simp only [Functor.map_inv, ← hwell (F.obj X)]
      left_unit := by
        intro X
        change σ.app (F.obj X) ≫ inv (σ.app (F.obj X)) = 𝟙 _
        exact IsIso.hom_inv_id _
      right_unit := by
        intro X
        change F.map (σ.app X) ≫ inv (σ.app (F.obj X)) = 𝟙 _
        rw [← hwell X, IsIso.hom_inv_id] }
  exact ⟨M, rfl, rfl, e.isIso_inv⟩
