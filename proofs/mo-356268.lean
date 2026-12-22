import OMAStatements.S_mo_356268
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_356268.main := by
  intro _
  refine ⟨fun hc => ?_⟩
  let X : GrpCat.{0} := GrpCat.of (Multiplicative ℤ)
  have hU := uniqueHomsetOfZero (C := GrpCat.{0}) X X
  have h : (𝟙 X : X ⟶ X) = GrpCat.ofHom (1 : Multiplicative ℤ →* Multiplicative ℤ) :=
    (hU.uniq _).trans (hU.uniq _).symm
  have h1 := congrArg (fun f : X ⟶ X => f.hom (Multiplicative.ofAdd (1 : ℤ))) h
  change Multiplicative.ofAdd (1 : ℤ) = 1 at h1
  have h2 := congrArg Multiplicative.toAdd h1
  simp at h2
