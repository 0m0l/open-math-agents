import Mathlib

/-!
# MathOverflow 415362: In which generality we have K-flat resolutions?

Source: https://mathoverflow.net/questions/415362

Let `A` be a symmetric monoidal abelian category (an abelian tensor category in the sense of
Deligne and Milne). The question asks whether imposing `A` to be a Grothendieck abelian category
suffices for `A` to have K-flat resolutions (every cochain complex `X` admits a quasi-isomorphism
`P ⟶ X` from a K-flat cochain complex `P`, i.e., a complex `P` such that `P.tensorObj E` is
acyclic for every acyclic cochain complex `E`).

We include `MonoidalPreadditive A` (bi-additivity of `⊗`, part of Deligne–Milne's abelian tensor
category definition) and `MonoidalClosed A` (so `⊗` preserves all colimits and is right-exact in
both variables), which strictly strengthens a refutation.
-/

namespace OMA.S_mo_415362

open CategoryTheory CategoryTheory.Limits

/-- A cochain complex `P` in a closed symmetric monoidal Grothendieck abelian category `A` is
K-flat if tensoring `P` on the left with every acyclic cochain complex `E` yields an acyclic
cochain complex. -/
def IsKFlat {A : Type 1} [Category.{0} A] [Abelian A] [IsGrothendieckAbelian.{0} A]
    [MonoidalCategory A] [SymmetricCategory A] [MonoidalPreadditive A] [MonoidalClosed A]
    (P : CochainComplex A ℤ) : Prop :=
  ∀ E : CochainComplex A ℤ, E.Acyclic → (P.tensorObj E).Acyclic

/-- A closed symmetric monoidal Grothendieck abelian category `A` has K-flat resolutions if
every cochain complex `X` admits a quasi-isomorphism `P ⟶ X` from a K-flat cochain complex `P`. -/
def HasKFlatResolutions (A : Type 1) [Category.{0} A] [Abelian A] [IsGrothendieckAbelian.{0} A]
    [MonoidalCategory A] [SymmetricCategory A] [MonoidalPreadditive A] [MonoidalClosed A] :
    Prop :=
  ∀ X : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (f : P ⟶ X), IsKFlat P ∧ QuasiIso f

/-- Does imposing a symmetric monoidal abelian category to be a (closed) Grothendieck abelian
category suffice for it to have K-flat resolutions? -/
theorem main :
    ∀ (A : Type 1) [Category.{0} A] [Abelian A] [IsGrothendieckAbelian.{0} A]
      [MonoidalCategory A] [SymmetricCategory A] [MonoidalPreadditive A] [MonoidalClosed A],
      HasKFlatResolutions A := by
  sorry

end OMA.S_mo_415362
