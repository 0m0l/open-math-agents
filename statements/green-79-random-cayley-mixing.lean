import Mathlib

/-!
# Mixing time with a fixed number of random generators of the alternating group

Source: https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=37
Credit: @SkylerIreland

For `n ≥ 5` let `A_n` be the alternating group, and let `g = (g_1, …, g_k)` with the `g_i`
independent and uniform in `A_n`. Consider the lazy random walk on `A_n` from the identity that
stays put with probability `1/2` and otherwise right-multiplies by `g_i^σ`, with `i` uniform on
`{1, …, k}` and `σ` uniform on `{-1, 1}`. Conditional on `g`, let `t_mix(g)` be the first time at
which the walk's total variation distance from the uniform distribution on `A_n` is at most `1/4`,
or infinity if no such time exists. Do there exist a fixed integer `k ≥ 2` and a constant `C > 0`
such that `Pr_g[t_mix(g) ≤ C n log n] → 1` as `n → ∞`?

`A_n = alternatingGroup (Fin n)`. The probability over `g` is the proportion of the
`|A_n|^k` tuples, and `t_mix(g) ≤ C n log n` says that some time `t ≤ C n log n` has total
variation distance at most `1/4`. The total variation distance is half the `ℓ¹` distance.
-/

namespace OMA.S_green_79_random_cayley_mixing

/-- The law of the lazy walk after `t` steps from the identity. -/
noncomputable def walk {G : Type} [Group G] [Fintype G] [DecidableEq G] {k : ℕ} (g : Fin k → G) :
    ℕ → G → ℝ
  | 0 => fun x => if x = 1 then 1 else 0
  | t + 1 => fun x =>
      walk g t x / 2 + ∑ i, (walk g t (x * (g i)⁻¹) + walk g t (x * g i)) / (4 * k)

/-- The total variation distance from the uniform distribution after `t` steps. -/
noncomputable def tv {G : Type} [Group G] [Fintype G] [DecidableEq G] {k : ℕ} (g : Fin k → G)
    (t : ℕ) : ℝ :=
  (∑ x, |walk g t x - 1 / (Fintype.card G : ℝ)|) / 2

theorem main : ∃ k : ℕ, 2 ≤ k ∧ ∃ C : ℝ, 0 < C ∧
    Filter.Tendsto (fun n : ℕ =>
      ({g : Fin k → alternatingGroup (Fin n) |
          ∃ t : ℕ, (t : ℝ) ≤ C * n * Real.log n ∧ tv g t ≤ 1 / 4}.ncard : ℝ) /
        (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_green_79_random_cayley_mixing
