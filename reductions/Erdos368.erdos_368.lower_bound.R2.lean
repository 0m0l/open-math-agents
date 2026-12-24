import FormalConjectures.ErdosProblems.«368»

/-!
# Erdős Problem 368 (lower bound): an integer core with binary logarithms

The target asks for a real `c > 0` with `c (log n)² ≤ F(n)` for all `n ≥ 1`, with the natural
logarithm. `H2` is the integer core: a positive integer `C` with `(log₂ n)² ≤ C F(n)` for all
`n ≥ 1`, where `log₂ = Nat.log 2`. `H1` is the bridge: `n < 2^(log₂ n + 1)` gives
`log n < (log₂ n + 1) log 2 ≤ 2 log₂ n` for `n ≥ 2`, so `c = 1/(4C)` works (and `log 1 = 0`).
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos368_erdos_368_lower_bound_R2

open Filter

/-- Bridge: the integer binary-logarithm bound gives the real `(log n)²` lower bound. -/
def H1 : Prop :=
  (∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → Nat.log 2 n ^ 2 ≤ C * Erdos368.F n) →
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * Real.log n ^ 2 ≤ (Erdos368.F n : ℝ)

/-- Integer core: `(log₂ n)² ≤ C F(n)` for all `n ≥ 1`, for some positive integer `C`. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → Nat.log 2 n ^ 2 ≤ C * Erdos368.F n

theorem main : H1 → H2 → type_of% @Erdos368.erdos_368.lower_bound := fun h1 h2 => h1 h2

end OMA.R_Erdos368_erdos_368_lower_bound_R2
