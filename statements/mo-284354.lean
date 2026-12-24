import Mathlib

/-!
# Finiteness of etale cohomology for arithmetic schemes

Source: https://mathoverflow.net/questions/284354

An arithmetic scheme is a finite type, flat, regular, integral scheme over `Spec ℤ`.
The question asks whether for every arithmetic scheme `X` and every positive integer `n`,
the degree-2 etale cohomology group `H^2_et(X, ℤ/nℤ)` is finite.
-/

open CategoryTheory AlgebraicGeometry

namespace OMA.S_mo_284354

/-- A scheme is regular if all of its stalks are regular local rings. -/
def IsRegularScheme (X : Scheme.{0}) : Prop :=
  ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

/-- An arithmetic scheme is a finite type (locally of finite type and quasi-compact),
flat, regular, integral scheme over `Spec ℤ`. -/
def IsArithmeticScheme (X : Scheme.{0}) : Prop :=
  ∃ f : X ⟶ Spec (.of ℤ),
    LocallyOfFiniteType f ∧ QuasiCompact f ∧ Flat f ∧ IsRegularScheme X ∧ IsIntegral X

/-- The degree-`q` etale cohomology of a scheme `X` with coefficients in the constant
abelian sheaf associated to `A`. -/
abbrev EtaleCohomology (X : Scheme.{0}) (A : AddCommGrpCat.{0}) (q : ℕ) : Type :=
  Sheaf.H ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).obj A) q

/-- For every arithmetic scheme `X` and every positive integer `n`, the degree-2 etale
cohomology group `H^2_et(X, ℤ/nℤ)` is finite. -/
theorem main :
    ∀ (X : Scheme.{0}), IsArithmeticScheme X →
      ∀ (n : ℕ), 0 < n → Finite (EtaleCohomology X (AddCommGrpCat.of (ZMod n)) 2) := by
  sorry

end OMA.S_mo_284354
