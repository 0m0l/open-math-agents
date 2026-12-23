import FormalConjectures.Wikipedia.LittlewoodConjecture

/-!
# Littlewood conjecture: a frequent-bound core for `liminf n ‖nα‖ ‖nβ‖ = 0`

The target is a `liminf` of a nonnegative real sequence. `H2` is the core without limits: for
all `α, β`, every `m` and every threshold `N₀`, some `n ≥ N₀` has
`(m + 1) · n ‖nα‖ ‖nβ‖ ≤ 1`. `H1` is the bridge: the sequence is nonnegative (so bounded below
and cobounded), and it is frequently at most `1/(m+1)` for every `m`, which squeezes the
`liminf` to `0`.
-/

-- Credit: @dogaozden

namespace OMA.R_LittlewoodConjecture_littlewood_conjecture_R2

open Filter

/-- Bridge: frequent bounds `(m+1) n ‖nα‖ ‖nβ‖ ≤ 1` force the liminf to be `0`. -/
def H1 : Prop :=
  (∀ α β : ℝ, ∀ m N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
      ((m : ℝ) + 1) * ((n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) ≤ 1) →
    ∀ α β : ℝ, atTop.liminf
      (fun (n : ℕ) ↦ n * distToNearestInt (n * α) * distToNearestInt (n * β)) = 0

/-- Core: for every `m`, arbitrarily large `n` have `n ‖nα‖ ‖nβ‖ ≤ 1/(m+1)`. -/
def H2 : Prop :=
  ∀ α β : ℝ, ∀ m N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
    ((m : ℝ) + 1) * ((n : ℝ) * distToNearestInt (n * α) * distToNearestInt (n * β)) ≤ 1

theorem main : H1 → H2 → type_of% @LittlewoodConjecture.littlewood_conjecture := fun h1 h2 => h1 h2

end OMA.R_LittlewoodConjecture_littlewood_conjecture_R2
