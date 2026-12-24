import Mathlib

/-!
Source: https://mathoverflow.net/questions/451573
Credit: @Kay0k1

Obstruction to the proposed full subcategory realization at a DVR: localization of modules at a nonzero nonunit kills the nonzero residue quotient, so generic restriction cannot even be faithful on the tensor unit category. Formalized via scalar extension of the quotient in the annihilator model, not a classification of categorical twists.
-/

open CategoryTheory

namespace OMA.S_mo_451573

theorem main : ∀ {R K : Type} [CommRing R] [Field K] (i : R →+* K) (t : R)
    (ht : ¬ IsUnit t) (hi : i t ≠ 0),
    (∃ x : R ⧸ Ideal.span ({t} : Set R), x ≠ 0) ∧
    ∀ (V : Type) [AddCommGroup V] [Module K V]
      (f : (R ⧸ Ideal.span ({t} : Set R)) →+ V),
      (∀ r x, f (Ideal.Quotient.mk _ r * x) = i r • f x) → ∀ x, f x = 0 := by
  sorry

end OMA.S_mo_451573
