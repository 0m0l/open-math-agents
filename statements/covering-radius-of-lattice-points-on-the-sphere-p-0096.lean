import Mathlib

/-!
# Covering radius of lattice points on the sphere

Source: https://arxiv.org/abs/1204.0134
Credit: @SkylerIreland

For every positive integer `n` with `n mod 8 ∉ {0, 4, 7}`, put
`E_n = {x ∈ ℤ³ : x₁² + x₂² + x₃² = n}` and `N_n = |E_n|`, counting all signed, ordered triples,
including nonprimitive ones, and let `Ê_n = {x / √n : x ∈ E_n} ⊂ S²`. Let `M(Ê_n)` be the least
`r ≥ 0` such that every unit vector `y ∈ S²` has some `x ∈ Ê_n` with `‖y - x‖₂ ≤ r`.

Is it true that for every real `ε > 0` there is an integer `n₀` such that every `n ≥ n₀` with
`n mod 8 ∉ {0, 4, 7}` satisfies `N_n^(-1/2-ε) ≤ M(Ê_n) ≤ N_n^(-1/2+ε)`? Equivalently, is
`M(Ê_n) = N_n^(-1/2+o(1))` along those levels `n`?

Points of `ℝ³` are written in coordinates, `‖v‖₂ = √(v₁² + v₂² + v₃²)`, and `M n` is the infimum of
the admissible radii `r`.
-/

namespace OMA.S_covering_radius_of_lattice_points_on_the_sphere_p_0096

/-- `E n`: the integer points `x` with `x₁² + x₂² + x₃² = n`. -/
def E (n : ℕ) : Set (Fin 3 → ℤ) :=
  {x | ∑ i, x i ^ 2 = (n : ℤ)}

/-- The covering radius of the points `x / √n`, `x ∈ E n`, on the unit sphere. -/
noncomputable def M (n : ℕ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∀ y : Fin 3 → ℝ, ∑ i, y i ^ 2 = 1 →
    ∃ x ∈ E n, Real.sqrt (∑ i, (y i - (x i : ℝ) / Real.sqrt n) ^ 2) ≤ r}

theorem main : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n →
    n % 8 ≠ 0 → n % 8 ≠ 4 → n % 8 ≠ 7 →
      ((E n).ncard : ℝ) ^ (-(1 / 2 : ℝ) - ε) ≤ M n ∧ M n ≤ ((E n).ncard : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
  sorry

end OMA.S_covering_radius_of_lattice_points_on_the_sphere_p_0096
