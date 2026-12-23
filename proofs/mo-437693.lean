import OMAStatements.S_mo_437693
import Mathlib
open CategoryTheory OMA.S_mo_437693
private def T : CategoryTheory.Monad (Type) where
  obj X := Bool → X
  map f := ↾(fun g b => f (g b))
  η := { app := fun X => ↾(fun x _ => x) }
  μ := { app := fun X => ↾(fun g b => g b b) }
private def h (b : Bool) : Kleisli T ⥤ Kleisli T where
  obj X := X
  map f := ⟨↾(fun x _ => f.of x b)⟩
  map_id := by intros; rfl
  map_comp := by intros; rfl
private abbrev F := Kleisli.Adjunction.toKleisli T
private def p (b : Bool) : Arrow T F where
  H := h b
  γ := Iso.refl _
theorem OMA.solution : type_of% @OMA.S_mo_437693.main := by
  refine ⟨Type, inferInstance, T, Kleisli T, inferInstance, F, _, Kleisli.Adjunction.adj T, ⟨?_⟩, p true, p false, ?_⟩
  · exact Iso.refl _
  · rintro ⟨i, hi⟩
    have hiB := hi Bool
    dsimp [p] at hiB
    have hx := congrArg (fun k : F.obj Bool ⟶ F.obj Bool => k.of true true) hiB
    change (i.hom.app (F.obj Bool)).of true true = true at hx
    let f : F.obj Bool ⟶ F.obj Bool := ⟨↾(fun _ b => b)⟩
    have eqn := i.hom.naturality f
    have bad := congrArg (fun k : F.obj Bool ⟶ F.obj Bool => k.of true true) eqn
    change (i.hom.app (F.obj Bool)).of true true = false at bad
    rw [hx] at bad
    contradiction
