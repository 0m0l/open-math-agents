import Mathlib

/-!
# Menger Sponge Six-Cycle Conjecture

Source: https://sci-layer.vercel.app/articles/three-fractal-inspired-collatz-maps
Credit: @SkylerIreland

Write every positive integer `n` uniquely as `n = 20q + r` with `q` a nonnegative integer and `r`
in `0, …, 19`. Define `T(n) = a_r q + b_r` with
`a = (1, 9, 31, 13, 32, 39, 6, 13, 7, 23, 1, 6, 16, 7, 39, 15, 3, 8, 7, 15)` and
`b = (0, 18, 14, 8, 26, 33, 54, 53, 43, 10, 52, 13, 6, 58, 8, 46, 48, 37, 25, 21)`, indexed from
residue zero. Let `T⁰(n) = n` and `T^{k+1}(n) = T(T^k(n))`. Does every positive integer `n` admit
an integer `k ≥ 0` with `T^k(n) = 46`? Equivalently, does every positive orbit enter the cycle
`46 → 66 → 72 → 54 → 86 → 78 → 46`?

`q = n / 20` and `r = n % 20`; the vectors are indexed by `r` read in `Fin 20`.
-/

namespace OMA.S_menger_sponge_six_cycle_conjecture

/-- `a`, indexed by the residue. -/
def a : Fin 20 → ℕ := ![1, 9, 31, 13, 32, 39, 6, 13, 7, 23, 1, 6, 16, 7, 39, 15, 3, 8, 7, 15]

/-- `b`, indexed by the residue. -/
def b : Fin 20 → ℕ := ![0, 18, 14, 8, 26, 33, 54, 53, 43, 10, 52, 13, 6, 58, 8, 46, 48, 37, 25, 21]

/-- `T(20q + r) = a_r q + b_r`. -/
def T (n : ℕ) : ℕ :=
  a ⟨n % 20, Nat.mod_lt n (by norm_num)⟩ * (n / 20) + b ⟨n % 20, Nat.mod_lt n (by norm_num)⟩

theorem main : ∀ n : ℕ, 0 < n → ∃ k : ℕ, T^[k] n = 46 := by
  sorry

end OMA.S_menger_sponge_six_cycle_conjecture
