import FormalConjectures.GreensOpenProblems.«9»

/-!
# Green's problem 9 (ii): an integer core for `r₅(N) ≪ N (log N)^(-c)`

The target asks for a real `c > 0` with a real power of the natural logarithm. `H2` is the integer
core with `c = 1/k`: natural `k ≥ 1`, `C`, `N₀` with `r₅(N)^k log₂ N ≤ C^k N^k` for `N ≥ N₀`,
where `log₂ = Nat.log 2`. `H1` is the bridge: for `N ≥ 3`, `log N < (log₂ N + 1) log 2 ≤ 2 log₂ N`,
so `(r₅(N) (log N)^(1/k))^k ≤ 2 (C N)^k ≤ (2 C N)^k`, i.e. `r₅(N) ≤ 2C N (log N)^(-1/k)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green9_green_9_ii_R1

open Filter

/-- Bridge: the integer `k`-th power bound gives the real `(log N)^(-1/k)` bound. -/
def H1 : Prop :=
  (∃ k C N₀ : ℕ, 0 < k ∧ ∀ N : ℕ, N₀ ≤ N → Green9.r 5 N ^ k * Nat.log 2 N ≤ C ^ k * N ^ k) →
    ∃ c > (0 : ℝ), (fun (N : ℕ) ↦ (Green9.r 5 N : ℝ))
      ≪ fun (N : ℕ) ↦ (N : ℝ) * (Real.log N) ^ (-c)

/-- Integer core: `r₅(N)^k log₂ N ≤ C^k N^k` for large `N`, for some `k ≥ 1`. -/
def H2 : Prop :=
  ∃ k C N₀ : ℕ, 0 < k ∧ ∀ N : ℕ, N₀ ≤ N → Green9.r 5 N ^ k * Nat.log 2 N ≤ C ^ k * N ^ k

theorem main : H1 → H2 → type_of% @Green9.green_9_ii := fun h1 h2 => h1 h2

end OMA.R_Green9_green_9_ii_R1
