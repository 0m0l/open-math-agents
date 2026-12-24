import Mathlib

/-!
Source: https://mathoverflow.net/questions/104666
Credit: @Kay0k1

Local flag incidence model: one varying linear condition tX=0 on projective surface parameters, on the chart where another coordinate is one. The coordinate algebra R[X]/(tX) has nonzero t-torsion for a nonzero nonunit t, obstructing flatness over a domain. No Hilbert stratum realization asserted.
-/

open CategoryTheory

namespace OMA.S_mo_104666

theorem main : ∀ {R : Type} [CommRing R] [IsDomain R] (t : R) (ht : t ≠ 0) (hu : ¬ IsUnit t),
    let I := Ideal.span ({Polynomial.C t * Polynomial.X} : Set (Polynomial R))
    ∃ x : Polynomial R ⧸ I, x ≠ 0 ∧ t ≠ 0 ∧ Ideal.Quotient.mk I (Polynomial.C t) * x = 0 := by
  sorry

end OMA.S_mo_104666
