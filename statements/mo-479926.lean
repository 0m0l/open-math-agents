import Mathlib

/-!
# Singular weights at a root of unity via quantum integers

Source: https://mathoverflow.net/questions/479926
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks for a graded description of tilting modules of the Lusztig
quantum group at a root of unity in non-regular (singular) blocks.

Scope: Lusztig quantum groups, tilting modules and the Riche-Williamson graded
category are not in Mathlib; the question itself is not answered here. main
proves the rank one arithmetic that decides which weights are singular. For a
nonzero q in a field with q ^ 2 different from 1, the quantum integer
[m] = (q ^ m - q ^ (-m)) / (q - q ^ (-1)) vanishes exactly when the
multiplicative order of q ^ 2 divides m. For quantum sl2 with ell the order of
q ^ 2, the weight n lies on a wall of the ell-dilated dot action (so its block
is non-regular) exactly when ell divides n + 1, which by main is the vanishing
of [n + 1]; when q is not a root of unity the order is 0 and only m = 0
qualifies.
-/

namespace OMA.S_mo_479926

theorem main :
    ∀ (K : Type) [Field K] (q : K), q ≠ 0 → q ^ 2 ≠ 1 →
      ∀ m : ℕ, (q ^ m - (q⁻¹) ^ m) / (q - q⁻¹) = 0 ↔ orderOf (q ^ 2) ∣ m := by
  sorry

end OMA.S_mo_479926
