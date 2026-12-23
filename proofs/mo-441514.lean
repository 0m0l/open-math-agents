import OMAStatements.S_mo_441514
import Mathlib

/-!
The Boolean reader monad admits a natural two-level tree that reads the environment twice.
On a singleton the reader has only one value, so a free presentation could have no
operation symbols. On Booleans the identity reader is not pure.
-/

open OMA.S_mo_441514 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441514.main) := by
  intro h
  let P : Signature := ⟨Unit, fun _ => Bool⟩
  let M : PolyMonad P := {
    pure := fun x => ⟨(), fun _ => x⟩
    bind := fun a f => ⟨(), fun i => (f (a.2 i)).2 i⟩
    pure_bind := by intros; rfl
    bind_pure := by intros; rfl
    bind_assoc := by intros; rfl
    bind_map := by intros; rfl }
  let beta (X : Type) (v : P.Obj X) : Term P X :=
    .node () fun i => .node () fun _ => .leaf (v.2 i)
  have hq : HasQuine M := by
    refine ⟨beta, ?_, ?_, ?_⟩
    · intros
      rfl
    · intros
      rfl
    · refine ⟨Unit, ⟨(), fun _ => ()⟩, ?_⟩
      intro he
      let nested : Term P Unit → Bool
        | .leaf _ => false
        | .node _ f => match f false with
          | .leaf _ => false
          | .node _ _ => true
      exact Bool.noConfusion (congrArg nested he)
  obtain ⟨Q, e, hp, _⟩ := h P M hq
  have emptyShape (s : Q.Shape) : False := by
    let t : Term Q Unit := .node s fun _ => .leaf ()
    obtain ⟨v, hv⟩ := (e Unit).surjective t
    have eqv : v = M.pure () := rfl
    rw [eqv, hp] at hv
    dsimp only [t] at hv
    cases hv
  let a : P.Obj Bool := ⟨(), id⟩
  cases ht : e Bool a with
  | leaf b =>
    have ha := (e Bool).injective (ht.trans (hp Bool b).symm)
    have h₀ := congrArg (fun v : P.Obj Bool => v.2 false) ha
    have h₁ := congrArg (fun v : P.Obj Bool => v.2 true) ha
    change false = b at h₀
    change true = b at h₁
    exact Bool.noConfusion (h₀.trans h₁.symm)
  | node s _ => exact emptyShape s
