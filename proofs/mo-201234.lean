import OMAStatements.S_mo_201234
import Mathlib

open AlgebraicGeometry CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201234.main) := by
  intro h
  have h1 : IsZariskiLocalAtSource (@Surjective : MorphismProperty Scheme.{0}) :=
    h _ (Or.inl rfl)
  let f : (∅ : Scheme.{0}) ⟶ Spec (CommRingCat.of ℚ) := Scheme.emptyTo _
  have h0 : MorphismProperty.ContainsIdentities (@Surjective : MorphismProperty Scheme.{0}) :=
    ⟨fun X => ⟨fun x => ⟨x, rfl⟩⟩⟩
  have h2 : Surjective f := IsZariskiLocalAtSource.of_isOpenImmersion (P := @Surjective) f
  obtain ⟨x, -⟩ := h2.surj (Classical.arbitrary _)
  exact isEmptyElim x
