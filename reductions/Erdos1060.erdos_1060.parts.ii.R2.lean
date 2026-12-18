import FormalConjectures.ErdosProblems.«1060»

/-!
# Erdős Problem 1060 (ii): an integer core with `Nat.log`

The target asks for a real `C` with `#{k ≤ n : k σ(k) = n} = O((log n)^C)`. `H2` is the integer core:
naturals `C`, `K` with `#{k ≤ n : k σ(k) = n} ≤ K (⌊log₂ n⌋ + 1)^C` for every `n`. `H1` is the bridge:
`⌊log₂ n⌋ ≤ log n / log 2`, so `⌊log₂ n⌋ + 1 ≤ 3 log n` for `n ≥ 2`, giving the bound with constant `K 3^C`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1060_erdos_1060_parts_ii_R2

open Filter Asymptotics Finset Real

open scoped ArithmeticFunction.sigma

/-- Bridge: the integer bound `K (⌊log₂ n⌋ + 1)^C` gives `O((log n)^C)` with a real exponent `C`. -/
def H1 : Prop :=
  (∃ C K : ℕ, ∀ n : ℕ, #{k ≤ n | k * σ 1 k = n} ≤ K * (Nat.log 2 n + 1) ^ C) →
    ∃ (C : ℝ), (fun n ↦ (#{k ≤ n | k * σ 1 k = n} : ℝ)) =O[atTop]
      (fun n ↦ log n ^ C)

/-- Integer core: naturals `C`, `K` with `#{k ≤ n : k σ(k) = n} ≤ K (⌊log₂ n⌋ + 1)^C` for every `n`. -/
def H2 : Prop :=
  ∃ C K : ℕ, ∀ n : ℕ, #{k ≤ n | k * σ 1 k = n} ≤ K * (Nat.log 2 n + 1) ^ C

theorem main : H1 → H2 → type_of% @Erdos1060.erdos_1060.parts.ii := fun h1 h2 => h1 h2

end OMA.R_Erdos1060_erdos_1060_parts_ii_R2
