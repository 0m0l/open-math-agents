import FormalConjectures.ErdosProblems.«423»

/-!
# Erdős Problem 423: an integer core for `a(n) - n = o(n)`

The target is a real little-o statement. `H2` is the integer core: for every Hofstadter sequence
`a` and every `k`, eventually `(k + 1) a(n) ≤ (k + 2) n` and `k n ≤ (k + 1) a(n)`, i.e.
`|a(n) - n| ≤ n / (k + 1)` with denominators cleared. `H1` is the bridge: for `c > 0` choose
`k + 1 > 1/c`, so `|a(n) - n| ≤ c n` eventually, which is the little-o bound.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos423_erdos_423_R2

open Finset BigOperators Filter Asymptotics

/-- Bridge: the two-sided integer bounds for every `k` give `a(n) - n = o(n)`. -/
def H1 : Prop :=
  (∀ a : ℕ → ℕ, Erdos423.IsHofstadterSeq a → ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (k + 1) * a n ≤ (k + 2) * n ∧ k * n ≤ (k + 1) * a n) →
    ∀ a : ℕ → ℕ, Erdos423.IsHofstadterSeq a →
    (fun n : ℕ => (a n : ℝ) - n) =o[atTop] (fun n : ℕ => (n : ℝ))

/-- Integer core: eventually `k n ≤ (k+1) a(n) ≤ (k+2) n`, for every `k`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Erdos423.IsHofstadterSeq a → ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (k + 1) * a n ≤ (k + 2) * n ∧ k * n ≤ (k + 1) * a n

theorem main : H1 → H2 → type_of% @Erdos423.erdos_423 := fun h1 h2 => h1 h2

end OMA.R_Erdos423_erdos_423_R2
