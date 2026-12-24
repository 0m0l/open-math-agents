import Mathlib

/-!
# Ramanujan-Petersson Bound, Satake Parameter Temperedness, and `τ(p)`

Source: https://mathoverflow.net/questions/322067 (question body stating the
Ramanujan conjecture `|τ(p)| ≤ 2 p^{11/2}` for the weight-`12` cusp form `Δ`
and interpreting Ramanujan-Petersson as temperedness of local Satake
parameters / eigenvalues).

This statement formalizes four exact algebraic/analytic pillars directly from
the question:

1. **Temperedness of Satake parameters implies the Ramanujan-Petersson bound:**
   for any `w > 0` (modeling `w = p^{k-1}`), `a : ℝ`, and `α, β : ℂ` with
   `α + β = a` and `α * β = w`, if `‖α‖ = √w` and `‖β‖ = √w` (tempered!),
   then **`a ^ 2 ≤ 4 * w`** (i.e., **`|a| ≤ 2 * √w`**!).
2. **Converse (Ramanujan-Petersson implies tempered Satake parameters!):**
   for any `w > 0` and `a : ℝ` with `a ^ 2 ≤ 4 * w`, there exist `α, β : ℂ`
   such that `α + β = a`, `α * β = w`, and **`‖α‖ = √w ∧ ‖β‖ = √w`**!
   (Explicitly, `α = (a + i √(4w - a^2)) / 2` and `β = (a - i √(4w - a^2)) / 2`!)
3. **Failure of temperedness when `a ^ 2 > 4 * w`:**
   if `w > 0` and `4 * w < a ^ 2`, then NO `α, β : ℂ` with `α + β = a` and
   `α * β = w` can satisfy `‖α‖ = √w ∧ ‖β‖ = √w`.
4. **Weight-12 `Δ` specialization (`k = 12, w = p^{11}`):**
   for every `p : ℕ` and `a : ℝ`, `a ^ 2 ≤ 4 * (p : ℝ) ^ 11 ↔ |a| ≤ 2 * (p : ℝ) ^ 5 * Real.sqrt p`,
   and the exact values `τ(2) = -24, τ(3) = 252, τ(5) = 4830` satisfy the bound!

What is not formalized: Deligne's proof of the Ramanujan-Petersson conjecture,
Arinkin-Gaitsgory singular support, or temperedness in `D-mod(Bun_G)`.

Credit: @yhay81
-/

namespace OMA.S_mo_322067

theorem main :
    (∀ (w a : ℝ), 0 < w → ∀ (α β : ℂ),
      α + β = (a : ℂ) → α * β = (w : ℂ) →
      ‖α‖ = Real.sqrt w → ‖β‖ = Real.sqrt w →
      a ^ 2 ≤ 4 * w ∧ |a| ≤ 2 * Real.sqrt w) ∧
    (∀ (w a : ℝ), 0 < w → a ^ 2 ≤ 4 * w →
      ∃ α β : ℂ, α + β = (a : ℂ) ∧ α * β = (w : ℂ) ∧
        ‖α‖ = Real.sqrt w ∧ ‖β‖ = Real.sqrt w) ∧
    (∀ (w a : ℝ), 0 < w → 4 * w < a ^ 2 →
      ¬ ∃ α β : ℂ, α + β = (a : ℂ) ∧ α * β = (w : ℂ) ∧
        ‖α‖ = Real.sqrt w ∧ ‖β‖ = Real.sqrt w) ∧
    ((∀ (p : ℕ) (a : ℝ),
        a ^ 2 ≤ 4 * (p : ℝ) ^ 11 ↔ |a| ≤ 2 * (p : ℝ) ^ 5 * Real.sqrt (p : ℝ)) ∧
     ((-24 : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ 11) ∧
     ((252 : ℝ) ^ 2 ≤ 4 * (3 : ℝ) ^ 11) ∧
     ((4830 : ℝ) ^ 2 ≤ 4 * (5 : ℝ) ^ 11)) := by
  sorry

end OMA.S_mo_322067
