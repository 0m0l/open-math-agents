import Mathlib

open Polynomial

namespace OMA.S_mo_199752

/-- For the fixed homogeneous polynomial (X^2+Y^2), even the smaller coefficient
height in a rationally independent decomposition of either conjugate factor can
be arbitrarily large. The forms are written after setting (Y=1). -/
theorem main :
    let F : ℤ[X] := X ^ 2 + 1
    Irreducible (F.map (Int.castRingHom ℚ)) ∧
    F.map (Int.castRingHom ℂ) = (X + C Complex.I) * (X - C Complex.I) ∧
    ∀ H : ℕ, ∃ (a b c d : ℤ) (u v : ℂ),
      H < max a.natAbs b.natAbs ∧ H < max c.natAbs d.natAbs ∧
      (∀ r s : ℚ, (r : ℂ) * u + (s : ℂ) * v = 0 → r = 0 ∧ s = 0) ∧
      (X + C Complex.I : ℂ[X]) =
        C u * (C (a : ℂ) * X + C (b : ℂ)) +
        C v * (C (c : ℂ) * X + C (d : ℂ)) ∧
      (X - C Complex.I : ℂ[X]) =
        C (star u) * (C (a : ℂ) * X + C (b : ℂ)) +
        C (star v) * (C (c : ℂ) * X + C (d : ℂ)) := by
  sorry

end OMA.S_mo_199752
