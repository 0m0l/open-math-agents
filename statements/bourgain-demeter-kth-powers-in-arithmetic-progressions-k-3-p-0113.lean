import Mathlib

/-!
# Bourgain–Demeter: kth powers in arithmetic progressions, k ≥ 3

Source: https://arxiv.org/abs/1811.11919
Credit: @SkylerIreland

For integers `k ≥ 3`, `N ≥ 1`, `q ≥ 1` and `a ≥ 0`, let
`Q_k(N; q, a) = #{1 ≤ j ≤ N : ∃ t ∈ ℕ, t^k = a + j q}` and `Q_k(N) = sup_{q ≥ 1, a ≥ 0} Q_k(N; q, a)`.

Is it true that for every fixed integer `k ≥ 3` there are real constants `C > 0` and `c ≥ 0`,
depending only on `k`, and an integer `N₀ ≥ 3` such that for every `N ≥ N₀` the progression
`a + q, a + 2q, …, a + N q` contains at most `C N^(1/k) (log N)^c` terms that are `k`-th powers?
In other words, is `Q_k(N) ≲_k (log N)^(O(1)) N^(1/k)` for every fixed `k ≥ 3`?

The progressions are those in the definition of `Q_k`: `q ≥ 1` and `a ≥ 0` are natural numbers.
-/

namespace OMA.S_bourgain_demeter_kth_powers_in_arithmetic_progressions_k_3_p_0113

/-- `Q k N q a = #{1 ≤ j ≤ N : a + j q is a k-th power}`. -/
noncomputable def Q (k N q a : ℕ) : ℕ :=
  Set.ncard {j : ℕ | 1 ≤ j ∧ j ≤ N ∧ ∃ t : ℕ, t ^ k = a + j * q}

theorem main : ∀ k : ℕ, 3 ≤ k → ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ q a : ℕ, 1 ≤ q →
      (Q k N q a : ℝ) ≤ C * (N : ℝ) ^ ((1 : ℝ) / k) * Real.log N ^ c := by
  sorry

end OMA.S_bourgain_demeter_kth_powers_in_arithmetic_progressions_k_3_p_0113
