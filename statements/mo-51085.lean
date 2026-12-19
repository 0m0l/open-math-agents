import Mathlib

/-!
# Subfields of `ℂ` isomorphic to `ℝ` that have the Baire property

Source: https://mathoverflow.net/questions/51085

The MathOverflow question asks whether `ZF + DC(ω₁)` proves that there is a unique subfield of `ℂ`
which is both isomorphic to `ℝ` (as a field) and has the Baire property (as a subset of `ℂ` with
its standard Euclidean topology).

Formalization notes:
* A subfield of `ℂ` is a term `K : Subfield ℂ`.
* Being isomorphic to `ℝ` as a field is `Nonempty (K ≃+* ℝ)`.
* Having the Baire property in `ℂ` is Mathlib's `BaireMeasurableSet (K : Set ℂ)` (equivalent to
  differing from an open set of `ℂ` by a meager set).
* `theorem main` states the object-level uniqueness claim in Lean's ambient foundation (`ZFC`):
  there is a unique subfield of `ℂ` isomorphic to `ℝ` with the Baire property.
* Note on `ZF + DC(ω₁)`: because `ZFC` extends `ZF + DC(ω₁)`, a disproof of `main` in Lean (`ZFC`)
  shows that uniqueness is false in `ZFC`, and hence cannot be proved in `ZF + DC(ω₁)` (assuming
  consistency of `ZF`).
-/

namespace OMA.S_mo_51085

/-- There is a unique subfield of `ℂ` that is isomorphic to `ℝ` and has the Baire property. -/
theorem main :
    ∃! K : Subfield ℂ, Nonempty (K ≃+* ℝ) ∧ BaireMeasurableSet (K : Set ℂ) := by
  sorry

end OMA.S_mo_51085
