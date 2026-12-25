import Mathlib

/-!
# Northcott Finiteness on `ℚ`, Logarithmic Height Scaling, and Zero Height of Roots of Unity

Source: https://mathoverflow.net/questions/44287 (question body recalling
Northcott's theorem that only finitely many points have height below a given
bound, and mentioning the Bogomolov conjecture for torsion points).

This statement formalizes three exact foundational height theorems:
1. **Northcott finiteness theorem on `ℚ`:**
   for every bound `B : ℕ`, the set `{q : ℚ | max q.num.natAbs q.den ≤ B}` is
   finite (`Set.Finite`), with an explicit cardinality bound
   `Nat.card {q : ℚ | max q.num.natAbs q.den ≤ B} ≤ (2 * B + 1) * (B + 1)`.
2. **Multiplicative and logarithmic height scaling (`h(q^n) = n * h(q)`):**
   for every rational `q : ℚ` and every `n : ℕ`,
   `max (q ^ n).num.natAbs (q ^ n).den = (max q.num.natAbs q.den) ^ n`, hence
   `Real.log (max (q ^ n).num.natAbs (q ^ n).den : ℝ) = n * Real.log (max q.num.natAbs q.den : ℝ)`.
3. **Vanishing archimedean height at roots of unity (torsion points):**
   for every `ζ : ℂ` and `n : ℕ` with `1 ≤ n` and `ζ ^ n = 1`, we have
   `‖ζ‖ = 1` and `Real.log ‖ζ‖ = 0`.

What is not formalized: Arakelov Hermitian metrics on modular curves, Duke's
equidistribution of CM points, or the Bogomolov conjecture.

Credit: @yhay81
-/

namespace OMA.S_mo_44287

theorem main : (∀ B : ℕ, Set.Finite {q : ℚ | max q.num.natAbs q.den ≤ B} ∧ Nat.card {q : ℚ // max q.num.natAbs q.den ≤ B} ≤ (2 * B + 1) * (B + 1)) ∧ (∀ (q : ℚ) (n : ℕ), max (q ^ n).num.natAbs (q ^ n).den = (max q.num.natAbs q.den) ^ n ∧ Real.log (max (q ^ n).num.natAbs (q ^ n).den : ℝ) = (n : ℝ) * Real.log (max q.num.natAbs q.den : ℝ)) ∧ (∀ (ζ : ℂ) (n : ℕ), 1 ≤ n → ζ ^ n = 1 → ‖ζ‖ = 1 ∧ Real.log ‖ζ‖ = 0) := by sorry

end OMA.S_mo_44287
