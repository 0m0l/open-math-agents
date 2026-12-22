import Mathlib

/-!
# Closed fibers of a prime system need not give a scheme

Source: https://mathoverflow.net/questions/267294

This formalizes the explicit subquestion asking whether fiberwise closedness
suffices. The counterexample requires every fiber to be nonempty as well.

The points, basic opens and projection are those of Gillam, §2.2,
https://arxiv.org/abs/1103.2139. The conclusion rules out even an isomorphism
of underlying spaces with a scheme. This obstruction applies independently
of the structure sheaf of the localization.
-/

open AlgebraicGeometry Set TopologicalSpace
open scoped Polynomial

namespace OMA.S_mo_267294

noncomputable section

/-- A prime system on the stalks of a scheme. -/
def PrimeSystem (X : Scheme) :=
  (x : X) → Set (PrimeSpectrum (X.presheaf.stalk x))

/-- The underlying points in Gillam's localization, with the selected prime
in the stalk itself. -/
structure LocalizedPoint (X : Scheme) (M : PrimeSystem X) where
  base : X
  prime : PrimeSpectrum (X.presheaf.stalk base)
  selected : prime ∈ M base

/-- Gillam's basic open `U(U,s)`: the germ of `s` avoids the selected prime. -/
def basic (X : Scheme) (M : PrimeSystem X) (U : X.Opens) (s : Γ(X, U)) :
    Set (LocalizedPoint X M) :=
  {y | ∃ h : y.base ∈ U, X.presheaf.germ U y.base h s ∉ y.prime.asIdeal}

/-- The underlying topology of the localization in Gillam, §2.2. -/
instance (X : Scheme) (M : PrimeSystem X) : TopologicalSpace (LocalizedPoint X M) :=
  generateFrom {V | ∃ (U : X.Opens) (s : Γ(X, U)), V = basic X M U s}

theorem main :
    ∃ (X : Scheme.{0}) (M : PrimeSystem X),
      (∀ x, IsClosed (M x) ∧ (M x).Nonempty) ∧
      ∀ Y : Scheme.{0}, IsEmpty (LocalizedPoint X M ≃ₜ Y) := by
  sorry

end

end OMA.S_mo_267294
