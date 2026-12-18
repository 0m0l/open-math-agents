import Mathlib

/-!
# The Bolzano-Weierstrass theorem for real sequences

The question notes three main ways of proving the basic theorems on continuity: Bolzano-Weierstrass,
continuous induction and bisection, and asks how they relate to the constructions of the reals.
Formalized here: the first of these, the Bolzano-Weierstrass theorem: every bounded real sequence
has a convergent subsequence.

Source: https://mathoverflow.net/questions/415194
-/

namespace OMA.S_mo_415194

theorem main : ∀ x : ℕ → ℝ, (∃ C : ℝ, ∀ n, |x n| ≤ C) →
    ∃ a : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds a) := by
  sorry

end OMA.S_mo_415194
