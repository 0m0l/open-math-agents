import Mathlib

/-!
# Ripley statistic for lattice points on the sphere

Source: https://arxiv.org/abs/1204.0134
Credit: @SkylerIreland

For every positive integer `n` with `n` square-free and `n mod 8 ≠ 7`, put
`E_n = {x ∈ ℤ³ : x₁² + x₂² + x₃² = n}` and `N_n = |E_n|`, counting all signed, ordered triples,
including nonprimitive ones, and let `Ê_n = {x / √n : x ∈ E_n} ⊂ S²`. For `r ≥ 0`, let `K_r(Ê_n)`
be the number of ordered pairs `(x, y) ∈ E_n × E_n` with `x ≠ y` and `‖x - y‖₂ / √n < r` (the
inequality is strict in the chord distance).

Is it true that for every real `ε > 0` and every real `δ > 0` there is an integer `n₀` such that
every `n ≥ n₀` satisfying the two conditions above obeys `|K_r(Ê_n) / (N_n² r² / 4) - 1| < δ` for
every real `r` with `N_n^(-1+ε) ≤ r ≤ 2`?

Points are written in coordinates, `‖v‖₂ = √(v₁² + v₂² + v₃²)`.
-/

namespace OMA.S_ripley_statistic_for_lattice_points_on_the_sphere_p_0094

/-- `E n`: the integer points `x` with `x₁² + x₂² + x₃² = n`. -/
def E (n : ℕ) : Set (Fin 3 → ℤ) :=
  {x | ∑ i, x i ^ 2 = (n : ℤ)}

/-- `K n r`: ordered pairs of distinct points of `E n` at projected chord distance `< r`. -/
noncomputable def K (n : ℕ) (r : ℝ) : ℕ :=
  Set.ncard {xy : (Fin 3 → ℤ) × (Fin 3 → ℤ) | xy.1 ∈ E n ∧ xy.2 ∈ E n ∧ xy.1 ≠ xy.2 ∧
    Real.sqrt (∑ i, (((xy.1 i - xy.2 i : ℤ) : ℝ)) ^ 2) / Real.sqrt n < r}

theorem main : ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n → Squarefree n →
    n % 8 ≠ 7 → ∀ r : ℝ, ((E n).ncard : ℝ) ^ (-1 + ε) ≤ r → r ≤ 2 →
      |(K n r : ℝ) / (((E n).ncard : ℝ) ^ 2 * r ^ 2 / 4) - 1| < δ := by
  sorry

end OMA.S_ripley_statistic_for_lattice_points_on_the_sphere_p_0094
