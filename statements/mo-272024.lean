import Mathlib

/-!
Source: https://mathoverflow.net/questions/272024
Credit: @Kay0k1

Flat semi-flat tangent model for a two-torus fibration with reciprocal fibre scale. Explicit parallel constant quaternionic structures on the dual metric, including orthogonality and anticommutation. No global mirror identification or curved case.
-/

namespace OMA.S_mo_272024

theorem main :
  ∀ r : ℝ, r ≠ 0 →
    let I := fun p : (ℝ × ℝ) × (ℝ × ℝ) => ((-p.1.2,p.1.1),(-p.2.2,p.2.1))
    let J := fun p : (ℝ × ℝ) × (ℝ × ℝ) => ((-p.2.1/r,p.2.2/r),(r*p.1.1,-r*p.1.2))
    let Q := fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1^2+p.1.2^2+(p.2.1^2+p.2.2^2)/r^2
    ∀ p, I (I p) = -p ∧ J (J p) = -p ∧ I (J p) = -J (I p) ∧
      Q (I p) = Q p ∧ Q (J p) = Q p := by
  sorry

end OMA.S_mo_272024
