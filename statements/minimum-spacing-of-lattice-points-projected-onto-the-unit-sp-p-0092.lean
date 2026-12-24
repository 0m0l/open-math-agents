import Mathlib

/-!
# Minimum spacing of lattice points projected onto the unit sphere

Source: https://arxiv.org/abs/1204.0134
Credit: @SkylerIreland

For every positive integer `n` with `n mod 8 ∉ {0, 4, 7}`, put
`E_n = {x ∈ ℤ³ : x₁² + x₂² + x₃² = n}` and `N_n = |E_n|`, counting all signed, ordered triples,
including nonprimitive ones. Define the minimum Euclidean chord distance after projection onto
the unit sphere by `m_n = min_{x, y ∈ E_n, x ≠ y} ‖x - y‖₂ / √n`. For every real `ε > 0`, is there
an integer `n₀` such that every such `n ≥ n₀` satisfies `N_n^(-1-ε) ≤ m_n ≤ N_n^(-1+ε)`?

Points are written in coordinates, `‖v‖₂ = √(v₁² + v₂² + v₃²)`; `m n` is the least of the finitely
many distances, as an infimum.
-/

namespace OMA.S_minimum_spacing_of_lattice_points_projected_onto_the_unit_sp_p_0092

/-- `E n`: the integer points `x` with `x₁² + x₂² + x₃² = n`. -/
def E (n : ℕ) : Set (Fin 3 → ℤ) :=
  {x | ∑ i, x i ^ 2 = (n : ℤ)}

/-- `m n = min_{x ≠ y in E n} ‖x - y‖₂ / √n`. -/
noncomputable def m (n : ℕ) : ℝ :=
  sInf {d : ℝ | ∃ x ∈ E n, ∃ y ∈ E n, x ≠ y ∧
    d = Real.sqrt (∑ i, (((x i - y i : ℤ) : ℝ)) ^ 2) / Real.sqrt n}

theorem main : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n →
    n % 8 ≠ 0 → n % 8 ≠ 4 → n % 8 ≠ 7 →
      ((E n).ncard : ℝ) ^ (-1 - ε) ≤ m n ∧ m n ≤ ((E n).ncard : ℝ) ^ (-1 + ε) := by
  sorry

end OMA.S_minimum_spacing_of_lattice_points_projected_onto_the_unit_sp_p_0092
