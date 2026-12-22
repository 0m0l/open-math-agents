import Mathlib

/-!
# Self-composition of the noncrossing partition polynomials

Source: https://mathoverflow.net/questions/425283
Credit: @agi2029

Use the power series definition in the question under INV. The refined
Narayana polynomials are the coefficients of the compositional inverse of
X / h(X), divided by X, where h has constant coefficient one. We evaluate
these polynomials in a polynomial ring using the independent variables
as weights. The right side switches off odd block sizes and reindexes
an even block size 2k by the variable of index k.
-/

namespace OMA.S_mo_425283

open PowerSeries

noncomputable def reversionInput {R : Type} [CommRing R] (h : PowerSeries R) : PowerSeries R :=
  X * invOfUnit h 1

noncomputable def narayanaTransform {R : Type} [CommRing R] (h : PowerSeries R) :
    PowerSeries R :=
  let P := reversionInput h
  let Q := P.substInvOfIsUnit (by
    change IsUnit (coeff (0 + 1) (X * invOfUnit h 1))
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff, constantCoeff_invOfUnit]
    simp)
  PowerSeries.mk (fun n => coeff (n + 1) Q)

noncomputable def weightSeries {R : Type} [CommRing R] (a : ℕ → R) : PowerSeries R :=
  PowerSeries.mk (fun k => if k = 0 then 1 else a k)

/-- The noncrossing partition polynomial of index n evaluated at the block weights a. -/
noncomputable def narayana {R : Type} [CommRing R] (n : ℕ) (a : ℕ → R) : R :=
  coeff n (narayanaTransform (weightSeries a))

/-- The COMP identity for the actual polynomials, with independent block weights. -/
theorem main : ∀ n : ℕ,
    let c : ℕ → MvPolynomial ℕ ℤ := MvPolynomial.X
    narayana n (fun k => narayana k c) =
      narayana (2 * n) (fun k => if 2 ∣ k then c (k / 2) else 0) := by
  sorry

end OMA.S_mo_425283
