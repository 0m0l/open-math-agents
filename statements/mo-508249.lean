import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Cup pairing on hypercohomology (MO 508249)

Work in the homotopy category of the derived category of abelian sheaves.
Use the standard tensor structures on complexes and on their localization,
the identification of the constant integer sheaf with the derived tensor
unit, and compatibility of tensor with translation. The lax monoidal
structure on localization supplies the comparison from the derived
tensor to the ordinary one (computed, for example, by tensoring two
K-flat replacement maps). These are structural inputs independent of the
cochain pairing. No resolution, injective or otherwise, is used to
represent individual cohomology classes.

We specify and ask for the unique integral linear pairing on the tensor
product inducing the indicated operation on representatives in the
derived category. Hypercohomology is represented by the constant integer
sheaf placed in degree zero. Degrees and complexes may be unbounded.
-/

noncomputable section
open CategoryTheory MonoidalCategory DerivedCategory

namespace OMA.S_mo_508249

variable {C : Type} [Category.{0} C] (J : GrothendieckTopology C)

abbrev AbX := Sheaf J AddCommGrpCat.{0}

variable [HasSheafify J AddCommGrpCat.{0}] [HasDerivedCategory.{1} (AbX J)]

abbrev K := CochainComplex (AbX J) ℤ
abbrev D := DerivedCategory (AbX J)

abbrev integerObject : D J :=
  (DerivedCategory.singleFunctor (AbX J) 0).obj
    ((constantSheaf J AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ)))

abbrev hyper (F : K J) (n : ℤ) :=
  integerObject J ⟶ (DerivedCategory.Q.obj F)⟦n⟧

variable [MonoidalCategory (K J)] [MonoidalCategory (D J)]
  [MonoidalPreadditive (D J)]
  [(DerivedCategory.Q (C := AbX J)).LaxMonoidal]

theorem main : ∀ (ι : integerObject J ≅ 𝟙_ (D J))
    (shiftTensor : ∀ (X Y : D J) (p q : ℤ), (X⟦p⟧ ⊗ Y⟦q⟧) ≅ (X ⊗ Y)⟦p + q⟧)
    (F G H : K J) (φ : F ⊗ G ⟶ H) (p q : ℤ),
    ∃! cup : TensorProduct ℤ (hyper J F p) (hyper J G q) →ₗ[ℤ] hyper J H (p + q),
      ∀ (α : hyper J F p) (β : hyper J G q),
        cup (TensorProduct.tmul ℤ α β) =
          ι.hom ≫ (λ_ (𝟙_ (D J))).inv ≫ (ι.inv ⊗ₘ ι.inv) ≫ (α ⊗ₘ β) ≫
            (shiftTensor (Q.obj F) (Q.obj G) p q).hom ≫
              (shiftFunctor (D J) (p + q)).map
                (Functor.LaxMonoidal.μ Q F G ≫ Q.map φ) := by
  sorry

end OMA.S_mo_508249
