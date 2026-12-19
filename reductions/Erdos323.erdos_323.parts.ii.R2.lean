import FormalConjectures.ErdosProblems.«323»

/-!
# Erdős Problem 323 (ii): an integer core for `x^(m/k) = O(f_{k,m}(x))`

The target is a real big-O statement with the real power `x^(m/k)`. `H2` is the integer core:
for `1 ≤ m < k`, integers `C, N` with `x^m ≤ C^k f_{k,m}(x)^k` for `x ≥ N` (natural powers only).
`H1` is the bridge: `(x^(m/k))^k = x^m` for real powers, and monotonicity of `k`-th roots gives
`x^(m/k) ≤ C f_{k,m}(x)`, which is the big-O bound with constant `C`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos323_erdos_323_parts_ii_R2

open Filter
open scoped Asymptotics

/-- Bridge: the integer `k`-th power bound gives the real big-O bound. -/
def H1 : Prop :=
  (∀ k m : ℕ, 1 ≤ m → m < k → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
      x ^ m ≤ C ^ k * Erdos323.f k m x ^ k) →
    ∀ k m : ℕ, 1 ≤ m → m < k →
      (fun (x : ℕ) ↦ (x : ℝ) ^ ((m : ℝ) / (k : ℝ))) =O[atTop] (fun (x : ℕ) ↦ (Erdos323.f k m x : ℝ))

/-- Integer core: `x^m ≤ C^k f_{k,m}(x)^k` for large `x`, for `1 ≤ m < k`. -/
def H2 : Prop :=
  ∀ k m : ℕ, 1 ≤ m → m < k → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
    x ^ m ≤ C ^ k * Erdos323.f k m x ^ k

theorem main : H1 → H2 → type_of% @Erdos323.erdos_323.parts.ii := fun h1 h2 => h1 h2

end OMA.R_Erdos323_erdos_323_parts_ii_R2
