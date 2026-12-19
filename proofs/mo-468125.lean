import OMAStatements.S_mo_468125
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_468125.main := by
  intro C D _ _ F
  constructor
  · intro hF X _
    refine ⟨fun {G H} α β h => ?_⟩
    ext x
    apply F.map_injective
    have := congrArg (fun γ => NatTrans.app γ x) h
    simpa using this
  · intro h
    let inst : Category PUnit :=
      { Hom := (fun _ _ => PUnit)
        id := (fun _ => PUnit.unit)
        comp := (fun _ _ => PUnit.unit) }
    have h1 := @h PUnit inst
    refine ⟨fun {A B} f g hfg => ?_⟩
    have key := h1.map_injective (a₁ := (Functor.const PUnit).map f)
      (a₂ := (Functor.const PUnit).map g) (by ext; simp [hfg])
    have := congrArg (fun γ => NatTrans.app γ PUnit.unit) key
    simpa using this
