import Mathlib

/-!
# Euclidean embeddability of the abc-radical metric D_ε

Source: https://mathoverflow.net/questions/351847
Credit: @kent234535

Setup of the source. For positive natural numbers `a, b`, define the metrics
`d(a, b) = 1 - 2 gcd(a, b) / (a + b)` and `d_{ABC}(a, b) = 1 - 2 gcd(a, b)^3 / (a b (a + b))`.
For `ε > 0`, set `K_ε = 2^(-ε)` and
`D_ε(a, b) = 1 - 2 / (K_ε * rad(2 / (1 - d_{ABC}(a, b)))^(1 + ε))`.
Since `2 / (1 - d_{ABC}(a, b)) = a * b * (a + b) / gcd(a, b)^3` is a positive integer, its
radical `rad(...)` is the product of its distinct prime factors.

Question 2 of the source asks whether `D_ε` is embeddable in Euclidean space for every
`ε > 0`. Following the source's mention of testing the Schoenberg criterion on `{1, ..., n}`,
we state that for every `ε > 0` and every `n : ℕ`, the finite restriction of `D_ε` to
`{1, ..., n}` admits an isometric embedding into `EuclideanSpace ℝ (Fin d)` for some `d`.
(Note that this is weaker than requiring a single `d` for all positive natural numbers, and
equivalent to embeddability in Hilbert space.)
-/

namespace OMA.S_mo_351847

/-- The radical of a positive natural number: the product of its distinct prime factors. -/
def rad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- The constant `K_ε = 1 / 2^ε` chosen in the source. -/
noncomputable def K (ε : ℝ) : ℝ :=
  1 / (2 : ℝ) ^ ε

/-- The metric `D_ε(a, b)` of the source, with `2 / (1 - d_{ABC}(a, b))` written as the
exact integer quotient `a * b * (a + b) / gcd(a, b)^3`. -/
noncomputable def D (ε : ℝ) (a b : ℕ) : ℝ :=
  1 - 2 / (K ε * (rad (a * b * (a + b) / Nat.gcd a b ^ 3) : ℝ) ^ (1 + ε))

/-- Question 2 of the source: for every `ε > 0`, `D_ε` embeds isometrically into Euclidean
space (stated for every finite initial segment `{1, ..., n}`). -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ∃ (d : ℕ) (φ : {a : ℕ // 1 ≤ a ∧ a ≤ n} → EuclideanSpace ℝ (Fin d)),
      ∀ a b : {a : ℕ // 1 ≤ a ∧ a ≤ n}, dist (φ a) (φ b) = D ε a.1 b.1 := by
  sorry

end OMA.S_mo_351847
