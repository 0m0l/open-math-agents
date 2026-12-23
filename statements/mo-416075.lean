import Mathlib

/-!
# Indecomposability before and after chain homotopy

The first item of [MathOverflow 416075](https://mathoverflow.net/questions/416075)
asks whether passing from chain complexes to their homotopy category preserves
or reflects indecomposability. Both implications fail already for chain
complexes of integer modules.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_416075

abbrev Ch := ChainComplex (ModuleCat.{0} ℤ) ℤ
abbrev Ho := HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.down ℤ)
abbrev Q : Ch ⥤ Ho := HomotopyCategory.quotient _ _

instance homotopyBinaryBiproducts : HasBinaryBiproducts Ho where
  has_binary_biproduct := by
    intro X Y
    obtain ⟨A, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
    obtain ⟨B, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
    refine hasBinaryBiproduct_of_total (Q.mapBinaryBicone (BinaryBiproduct.bicone A B)) ?_
    have total : Q.map (biprod.fst : A ⊞ B ⟶ A) ≫ Q.map biprod.inl +
        Q.map (biprod.snd : A ⊞ B ⟶ B) ≫ Q.map biprod.inr = 𝟙 (Q.obj (A ⊞ B)) := by
      rw [← Q.map_comp, ← Q.map_comp, ← Q.map_add, biprod.total, Q.map_id]
    exact total

/-- Indecomposability is neither preserved nor reflected by the quotient functor. -/
theorem main :
    (∃ X : Ch, Indecomposable X ∧ ¬ Indecomposable (Q.obj X)) ∧
    (∃ X : Ch, ¬ Indecomposable X ∧ Indecomposable (Q.obj X)) := by
  sorry

end OMA.S_mo_416075
