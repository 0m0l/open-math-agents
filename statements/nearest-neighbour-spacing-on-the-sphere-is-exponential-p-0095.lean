import Mathlib

/-!
# Nearest-neighbour spacing on the sphere is exponential

Source: https://arxiv.org/abs/1204.0134
Credit: @SkylerIreland

For every positive integer `n` with `n` square-free and `n mod 8 ≠ 7`, put
`E_n = {x ∈ ℤ³ : x₁² + x₂² + x₃² = n}` and `N_n = |E_n|`, counting all signed, ordered triples,
including nonprimitive ones, and let `Ê_n = {x / √n : x ∈ E_n} ⊂ S²`. Define the rescaled
empirical spacing measure `μ_n = (1/N_n) ∑_{x ∈ E_n} δ_{(N_n/4) d_x²}` with
`d_x = min_{y ∈ E_n, y ≠ x} ‖x - y‖₂ / √n`.

Is it true that, as `n → ∞` through square-free integers with `n mod 8 ≠ 7`, the measures `μ_n`
converge weakly to the unit exponential law `e^(-t) dt` on `[0, ∞)`? Equivalently (the limiting
distribution function is continuous), for every real `t` and every real `δ > 0` there is an
integer `n₀` such that every eligible `n ≥ n₀` satisfies
`|#{x ∈ E_n : ∃ y ∈ E_n, y ≠ x, (N_n/4)(‖x - y‖₂/√n)² ≤ t} / N_n - F(t)| < δ`, where
`F(t) = 1 - e^(-t)` for `t ≥ 0` and `F(t) = 0` for `t < 0`.

The statement below is this distribution-function form. Points are written in coordinates,
`‖v‖₂ = √(v₁² + v₂² + v₃²)`.
-/

namespace OMA.S_nearest_neighbour_spacing_on_the_sphere_is_exponential_p_0095

/-- `E n`: the integer points `x` with `x₁² + x₂² + x₃² = n`. -/
def E (n : ℕ) : Set (Fin 3 → ℤ) :=
  {x | ∑ i, x i ^ 2 = (n : ℤ)}

/-- The points `x ∈ E n` with some `y ≠ x` in `E n` and `(N_n/4)(‖x - y‖₂/√n)² ≤ t`. -/
def Close (n : ℕ) (t : ℝ) : Set (Fin 3 → ℤ) :=
  {x | x ∈ E n ∧ ∃ y ∈ E n, y ≠ x ∧
    ((E n).ncard : ℝ) / 4 * (Real.sqrt (∑ i, (((x i - y i : ℤ) : ℝ)) ^ 2) / Real.sqrt n) ^ 2 ≤ t}

/-- The unit exponential distribution function. -/
noncomputable def F (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 - Real.exp (-t) else 0

theorem main : ∀ t δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n → Squarefree n →
    n % 8 ≠ 7 → |((Close n t).ncard : ℝ) / (E n).ncard - F t| < δ := by
  sorry

end OMA.S_nearest_neighbour_spacing_on_the_sphere_is_exponential_p_0095
