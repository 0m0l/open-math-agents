import FormalConjectures.ErdosProblems.«700»

/-!
# Erdős Problem 700 (iii): an integer core with integer exponents and binary logarithms

The target quantifies over real `A > 0` with the real power `(log n)^A`. `H2` is the integer core:
for every natural `k` there is an integer `C` with `f(n) (log₂ n)^k ≤ C n` for every composite
`n > 1`, where `log₂ = Nat.log 2`. `H1` is the bridge: take `k = ⌈A⌉`; for composite `n ≥ 4` we
have `1 ≤ log n` and `log n < (log₂ n + 1) log 2 ≤ 2 log₂ n`, so
`f(n) (log n)^A ≤ f(n) (log n)^k ≤ 2^k f(n) (log₂ n)^k ≤ 2^k C n`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos700_erdos_700_parts_iii_R2

open Finset

/-- Bridge: the integer bounds for every natural exponent give the real-exponent statement. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ C : ℕ, ∀ n : ℕ, ¬ n.Prime → 1 < n → Erdos700.f n * Nat.log 2 n ^ k ≤ C * n) →
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ¬ n.Prime → 1 < n →
      (Erdos700.f n : ℝ) ≤ C * (n : ℝ) / (Real.log n) ^ A)

/-- Integer core: for every `k`, `f(n) (log₂ n)^k ≤ C n` for all composite `n > 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ n : ℕ, ¬ n.Prime → 1 < n → Erdos700.f n * Nat.log 2 n ^ k ≤ C * n

theorem main : H1 → H2 → type_of% @Erdos700.erdos_700.parts.iii := fun h1 h2 => h1 h2

end OMA.R_Erdos700_erdos_700_parts_iii_R2
