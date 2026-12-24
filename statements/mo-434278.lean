import Mathlib

/-!
# Uniform boundedness of elliptic curve torsion by field degree

Source: https://mathoverflow.net/questions/434278 (edward cornfoot).
Credit: @deepqntm

For each positive degree `d`, the question asks for a bound on the number of
rational torsion points of every elliptic curve over every number field
of degree `d`.
-/

namespace OMA.S_mo_434278

universe u

open scoped Classical in
theorem main :
    ∀ d : ℕ, 0 < d → ∃ bound : ℕ,
      ∀ (K : Type u) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
        Module.finrank ℚ K = d →
        let torsion : Set E.toAffine.Point := {P | IsOfFinAddOrder P}
        torsion.Finite ∧ torsion.ncard ≤ bound := by
  sorry

end OMA.S_mo_434278
