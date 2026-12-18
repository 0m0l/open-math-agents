import FormalConjectures.ErdosProblems.«1191»

/-!
# Erdős Problem 1191 (ii): an integer core for the positive liminf

The target asks for an infinite Sidon set `A` and a real `c > 0` with
`liminf |A ∩ [1,x]| x^(-1/2) (log x)^c > 0` (an `ENNReal`-valued liminf of real expressions).
`H2` is the integer core with the binary logarithm: an infinite Sidon set `A` and integers `c, k, N`
with `x ≤ k^2 |A ∩ [1,x]|^2 ⌊log₂ x⌋^(2c)` for every `x ≥ N`. `H1` is the bridge:
`⌊log₂ x⌋ ≤ 2 log x` turns this into `√x ≤ k 2^c |A ∩ [1,x]| (log x)^c`, and with the real exponent
`c + 1` (using `log x ≥ 1` for `x ≥ 3`) the liminf is at least `1/(k 2^c) > 0`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1191_erdos_1191_parts_ii_R3

open Filter Real

/-- Bridge: the integer lower bound with `⌊log₂ x⌋^(2c)` gives a positive liminf. -/
def H1 : Prop :=
  (∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧ ∃ c k N : ℕ, ∀ x : ℕ, N ≤ x →
      x ≤ k ^ 2 * (A ∩ Set.Icc 1 x).ncard ^ 2 * Nat.log 2 x ^ (2 * c)) →
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
    ∃ c > (0 : ℝ), 0 < liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((A ∩ .Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) * log x ^ c)) atTop

/-- Integer core: an infinite Sidon set with `x ≤ k^2 |A ∩ [1,x]|^2 ⌊log₂ x⌋^(2c)` for all large `x`. -/
def H2 : Prop :=
  ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧ ∃ c k N : ℕ, ∀ x : ℕ, N ≤ x →
    x ≤ k ^ 2 * (A ∩ Set.Icc 1 x).ncard ^ 2 * Nat.log 2 x ^ (2 * c)

theorem main : H1 → H2 → type_of% @Erdos1191.erdos_1191.parts.ii := fun h1 h2 => h1 h2

end OMA.R_Erdos1191_erdos_1191_parts_ii_R3
