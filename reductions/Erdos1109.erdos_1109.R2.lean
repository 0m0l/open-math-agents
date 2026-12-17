import FormalConjectures.ErdosProblems.«1109»

/-!
# Erdős Problem 1109: an integer core for `f(N) = O(N^ε)` for every `ε > 0`

The target quantifies over real `ε > 0` with real powers. `H2` is the integer core over the
exponents `1/k`: for every `k ≥ 1`, integers `C, N₀` with `f(N)^k ≤ C^k N` for `N ≥ N₀`.
`H1` is the bridge: `k`-th roots give `f(N) ≤ C N^(1/k)`, and for `ε > 0` we pick `k` with
`1/k ≤ ε`, so `N^(1/k) ≤ N^ε` for `N ≥ 1`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1109_erdos_1109_R2

open Filter Asymptotics
open scoped Pointwise

/-- Bridge: the integer bounds `f(N)^k ≤ C^k N` for every `k` give `f(N) ≪ N^ε` for every `ε > 0`. -/
def H1 : Prop :=
  (∀ k : ℕ, 0 < k → ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Erdos1109.f N ^ k ≤ C ^ k * N) →
    ∀ ε > (0 : ℝ),
      (fun N : ℕ => (Erdos1109.f N : ℝ)) ≪ fun N : ℕ => (N : ℝ) ^ ε

/-- Integer core: `f(N)^k ≤ C^k N` for large `N`, for every `k ≥ 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Erdos1109.f N ^ k ≤ C ^ k * N

theorem main : H1 → H2 → type_of% @Erdos1109.erdos_1109 := fun h1 h2 => h1 h2

end OMA.R_Erdos1109_erdos_1109_R2
