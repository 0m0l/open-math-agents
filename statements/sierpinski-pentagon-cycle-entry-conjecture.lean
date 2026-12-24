import Mathlib

/-!
# Sierpiński pentagon Cycle-Entry Conjecture

Source: https://doi.org/10.5281/zenodo.25028717
Credit: @SkylerIreland

Write every positive integer `n` uniquely as `n = 5q + r` with `q` a nonnegative integer and `r` in
`0, …, 4`. Define `T(n) = a_r q + b_r` with `a = (1, 9, 3, 3, 1)` and `b = (0, 8, 7, 4, 9)`, indexed
from zero. Let `T⁰(n) = n` and `T^{k+1}(n) = T(T^k(n))`. Does every positive integer `n` have some
nonnegative integer `k` with `T^k(n) = 2`? Equivalently, does every positive orbit enter the cycle
`2 → 7 → 10 → 2`? (Conjecture 3 in Twelve Fractal-Inspired Collatz-Type Maps, 2026.)

`q = n / 5` and `r = n % 5`; the vectors are indexed by `r` read in `Fin 5`.
-/

namespace OMA.S_sierpinski_pentagon_cycle_entry_conjecture

/-- `a = (1, 9, 3, 3, 1)`. -/
def a : Fin 5 → ℕ := ![1, 9, 3, 3, 1]

/-- `b = (0, 8, 7, 4, 9)`. -/
def b : Fin 5 → ℕ := ![0, 8, 7, 4, 9]

/-- `T(5q + r) = a_r q + b_r`. -/
def T (n : ℕ) : ℕ :=
  a ⟨n % 5, Nat.mod_lt n (by norm_num)⟩ * (n / 5) + b ⟨n % 5, Nat.mod_lt n (by norm_num)⟩

theorem main : ∀ n : ℕ, 0 < n → ∃ k : ℕ, T^[k] n = 2 := by
  sorry

end OMA.S_sierpinski_pentagon_cycle_entry_conjecture
