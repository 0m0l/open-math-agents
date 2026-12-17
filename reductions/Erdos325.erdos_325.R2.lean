import FormalConjectures.ErdosProblems.«325»

/-!
# Erdős Problem 325: an integer core for `x^(3/k) = O(#{n ≤ x : n = a^k + b^k + c^k})`

The target is a real big-O statement with the real power `x^(3/k)`. `H2` is the integer core:
for every `k ≥ 3`, integers `C, N` with `x^3 ≤ C^k f_k(x)^k` for `x ≥ N` (natural powers only).
`H1` is the bridge: `(x^(3/k))^k = x^3` for real powers, and monotonicity of `k`-th roots gives
`x^(3/k) ≤ C f_k(x)`, which is the big-O bound with constant `C`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos325_erdos_325_R2

open Asymptotics Filter

/-- Bridge: the integer `k`-th power bound gives the real big-O bound. -/
def H1 : Prop :=
  (∀ k : ℕ, 3 ≤ k → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
      x ^ 3 ≤ C ^ k * Erdos325.cardIsSumThreePowerBelow k x ^ k) →
     ∀ k : ℕ, 3 ≤ k → (fun x : ℕ => (x : ℝ) ^ (3 / k : ℝ)) =O[atTop]
      (fun x : ℕ => (Erdos325.cardIsSumThreePowerBelow k x : ℝ))

/-- Integer core: `x^3 ≤ C^k f_k(x)^k` for large `x`, for every `k ≥ 3`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
    x ^ 3 ≤ C ^ k * Erdos325.cardIsSumThreePowerBelow k x ^ k

theorem main : H1 → H2 → type_of% @Erdos325.erdos_325 := fun h1 h2 => h1 h2

end OMA.R_Erdos325_erdos_325_R2
