import Mathlib

/-!
Source: https://mathoverflow.net/questions/451461
Credit: @Kay0k1

A proper height on the non-lattice cylinder R² / (0 × Z).
For any continuous surjective quotient presentation with these fibers,
the height descending from 1 + |x| has compact sublevels and changes by
at most |a| under translation by (a,b). This tracks escape but does not
assert an averaged contraction inequality or cover general Lie groups.
-/

namespace OMA.S_mo_451461

theorem main :
    ∀ (Q : Type) [TopologicalSpace Q] (p : ℝ × ℝ → Q)
      (H : Q → ℝ), Continuous p → Function.Surjective p →
      (∀ x y : ℝ, ∀ n : ℤ, p (x, y - n) = p (x, y)) →
      (∀ x y : ℝ, H (p (x,y)) = 1 + |x|) →
      (∀ r : ℝ, IsCompact {q : Q | H q ≤ r}) ∧
      (∀ x y a b : ℝ, |H (p (x+a,y+b)) - H (p (x,y))| ≤ |a|) ∧
      (∀ r : ℝ, ∃ q, r < H q) := by
  sorry

end OMA.S_mo_451461
