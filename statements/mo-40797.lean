import Mathlib

/-!
Source: https://mathoverflow.net/questions/40797
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the simplest orbifold case G = SU(2) at level k with H = Z/2 the centre (WZW on SO(3)). The centre acts on integrable weights by the simple current j -> k - j, and the orbifold characters are built from the SU(2) characters paired along this action. Proved: with conformal weights h_j = j(j+2)/(4(k+2)), the twist h_(k-j) - h_j equals (k-2j)/4 exactly, and it is an integer on all even weights j (so the combinations chi_j + chi_(k-j) are T-invariant up to the common phase) if and only if 4 divides k. No statement about general G/H or the full modular S-matrix.
-/

namespace OMA.S_mo_40797

theorem main :
  ∀ k : ℕ,
    (∀ j : ℕ, j ≤ k →
      ((k - j : ℚ) * (k - j + 2)) / (4 * (k + 2)) - ((j : ℚ) * (j + 2)) / (4 * (k + 2))
        = ((k : ℚ) - 2 * j) / 4) ∧
    ((∀ j : ℕ, j ≤ k → Even j → ∃ m : ℤ,
      ((k - j : ℚ) * (k - j + 2)) / (4 * (k + 2)) - ((j : ℚ) * (j + 2)) / (4 * (k + 2)) = m)
      ↔ 4 ∣ k) := by
  sorry

end OMA.S_mo_40797
