import FormalConjectures.ErdosProblems.«41»

/-!
# Erdős Problem 41: an integer core for `liminf |A ∩ [1,N]| / N^(1/3) = 0`

The target is a real liminf statement with the real power `N^(1/3)`. `H2` is the integer core:
for every such `A` and every integer `k`, there are arbitrarily large `N` with
`k^3 |A ∩ [1,N]|^3 < N`, i.e. `|A ∩ [1,N]| < N^(1/3)/k`, stated with cubes. `H1` is the bridge:
the ratio is nonnegative (so the liminf is `≥ 0` and bounded below), it is frequently at most
`1/(k+1)` for every `k` (cube roots are monotone and `(N^(1/3))^3 = N`), so the liminf is `≤ ε`
for every `ε > 0`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos41_erdos_41_R3

open Filter Set

/-- Bridge: frequent integer cube bounds for every `k` force the real liminf to be `0`. -/
def H1 : Prop :=
  (∀ A : Set ℕ, Erdos41.NtupleCondition A 3 → A.Infinite → ∀ k N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      k ^ 3 * (A ∩ Icc 1 N).ncard ^ 3 < N) →
    ∀ (A : Set ℕ) (_ : Erdos41.NtupleCondition A 3) (_ : A.Infinite),
      Filter.atTop.liminf (fun N => (A ∩ Icc 1 N).ncard / (N : ℝ)^(1/3 : ℝ)) = 0

/-- Integer core: for every `k`, arbitrarily large `N` have `k^3 |A ∩ [1,N]|^3 < N`. -/
def H2 : Prop :=
  ∀ A : Set ℕ, Erdos41.NtupleCondition A 3 → A.Infinite → ∀ k N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
    k ^ 3 * (A ∩ Icc 1 N).ncard ^ 3 < N

theorem main : H1 → H2 → type_of% @Erdos41.erdos_41 := fun h1 h2 => h1 h2

end OMA.R_Erdos41_erdos_41_R3
