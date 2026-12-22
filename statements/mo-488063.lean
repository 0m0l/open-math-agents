import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Computability.RE
import Mathlib.GroupTheory.PresentedGroup

/-!
# The word problem for finite colimits of finite groups

[MathOverflow question 488063](https://mathoverflow.net/questions/488063) by user68822.
Credit @deepqntm.

The indexing category has finitely many objects and finitely many arrows
between each pair of objects. Its diagram takes values in finite groups.
Number the elements of the disjoint union of those groups and use their
images as generators of the colimit. The relations impose the multiplication
tables of the input groups and their identifications along the arrows. Words
are lists of signed generator indices. The primary question asks for a
decision procedure for each fixed diagram. The arrows are arbitrary group
homomorphisms.
-/

namespace OMA.S_mo_488063

open CategoryTheory

/-- The colimit presentation has one generator for every element of each
vertex group. The first family of relators imposes each multiplication table.
The second family enforces the identifications under diagram arrows. -/
def diagramRelations {I : Type} [SmallCategory I] (F : I ⥤ GrpCat.{0}) :
    Set (FreeGroup (Σ i : I, F.obj i)) :=
  {w | (∃ (i : I) (x y : F.obj i),
      w = FreeGroup.of ⟨i, x⟩ * FreeGroup.of ⟨i, y⟩ * (FreeGroup.of ⟨i, x * y⟩)⁻¹) ∨
    (∃ (i j : I) (a : i ⟶ j) (x : F.obj i),
      w = FreeGroup.of ⟨i, x⟩ * (FreeGroup.of ⟨j, F.map a x⟩)⁻¹)}

/-- Evaluate a word from left to right with `true` denoting a positive letter. -/
def evalWord {k : ℕ} {G : Type*} [Group G] (generator : Fin k → G)
    (w : List (Fin k × Bool)) : G :=
  (w.map fun (i, positive) => if positive then generator i else (generator i)⁻¹).prod

/-- Does every such colimit have a computable word problem? -/
theorem main :
    ∀ (I : Type) [SmallCategory I] [Finite I]
      (_ : ∀ i j : I, Finite (i ⟶ j)) (F : I ⥤ GrpCat.{0})
      (_ : ∀ i : I, Finite (F.obj i)),
      ∃ (k : ℕ) (numbering : Fin k ≃ (Σ i : I, F.obj i)),
        ComputablePred (fun w : List (Fin k × Bool) =>
          evalWord (fun i => PresentedGroup.of (rels := diagramRelations F) (numbering i)) w =
            (1 : PresentedGroup (diagramRelations F))) := by
  sorry

end OMA.S_mo_488063
