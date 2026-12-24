import Mathlib

/-!
# Cantor Dust Collatz Cycle Conjecture

Source: https://sci-layer.vercel.app/articles/seven-fractal-inspired-collatz-maps
Credit: @SkylerIreland

For a positive integer `n` let `r` be the unique remainder in `0, 1, …, 3` when dividing `n` by
`4`. Define `T(n) = (a_r n + b_r) / 4` with `a = (1, 1, 5, 5)` and `b = (0, 7, 14, 17)`, indexed
starting at residue zero. Write `T⁰(n) = n` and `T^{k+1}(n) = T(T^k(n))` for nonnegative integers
`k`. Does every positive integer `n` admit a nonnegative integer `k` with `T^k(n) = 1`? Equivalently,
does every positive orbit enter the cycle `1 → 2 → 6 → 11 → 18 → 26 → 36 → 9 → 4 → 1`?

`r = n % 4`, read in `Fin 4`. The division by `4` is exact for every `n` (`a_r n + b_r` is
divisible by `4` for each residue `r`), so natural-number division computes `T(n)`.
-/

namespace OMA.S_cantor_dust_collatz_cycle_conjecture

/-- `a`, indexed by the residue. -/
def a : Fin 4 → ℕ := ![1, 1, 5, 5]

/-- `b`, indexed by the residue. -/
def b : Fin 4 → ℕ := ![0, 7, 14, 17]

/-- `T(n) = (a_r n + b_r) / 4` with `r = n % 4`. -/
def T (n : ℕ) : ℕ :=
  (a ⟨n % 4, Nat.mod_lt n (by norm_num)⟩ * n + b ⟨n % 4, Nat.mod_lt n (by norm_num)⟩) / 4

theorem main : ∀ n : ℕ, 0 < n → ∃ k : ℕ, T^[k] n = 1 := by
  sorry

end OMA.S_cantor_dust_collatz_cycle_conjecture
