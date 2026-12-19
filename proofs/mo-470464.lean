import OMAStatements.S_mo_470464
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_470464.main := by
  let B := Multiplicative (ZMod 2)
  let C := Multiplicative (ZMod 3)
  let φ : B → C := fun b =>
    if b = 1 then Multiplicative.ofAdd (1 : ZMod 3) else 1
  let x : B := Multiplicative.ofAdd (1 : ZMod 2)
  let f : B → C := fun b => φ (x * b)
  let g : B → C := fun b => φ x * φ b
  have hsq : ∀ c : C, (c = 1 ↔ c * c = 1) := by
    decide
  have step : ∀ {u v : Unit → C},
      OMA.S_mo_470464.cohomRel u v → (u () = 1 ↔ v () = 1) := by
    intro u v huv
    rcases huv with ⟨y, ψ, hu, hv⟩
    have hu' : u () = ψ () :=
      (hu ()).trans (congrArg ψ (Subsingleton.elim _ _))
    have hv' : v () = ψ () * ψ () := by
      calc
        v () = ψ y * ψ () := hv ()
        _ = ψ () * ψ () := by rw [congrArg ψ (Subsingleton.elim y ())]
    rw [hu', hv']
    exact hsq _
  have invariant : ∀ {u v : Unit → C},
      OMA.S_mo_470464.cohomEqv u v → (u () = 1 ↔ v () = 1) := by
    intro u v huv
    unfold OMA.S_mo_470464.cohomEqv at huv
    induction huv with
    | rel _ _ h => exact step h
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨Unit, B, C, inferInstance, inferInstance, inferInstance,
    f, g, fun _ => 1, ?_, ?_⟩
  · apply Relation.EqvGen.rel
    exact ⟨x, φ, fun _ => rfl, fun _ => rfl⟩
  · intro heq
    have hi := invariant heq
    change (f 1 = 1 ↔ g 1 = 1) at hi
    have hf : f 1 = 1 := by
      decide
    have hg : g 1 ≠ 1 := by
      decide
    exact hg (hi.mp hf)
