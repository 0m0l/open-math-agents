import Mathlib

/-!
# Does the Lennard-Jones potential give the triangular crystal in two dimensions?

Sources: https://arxiv.org/abs/1504.01153, https://arxiv.org/abs/2104.09795
Problem page: https://lefttosolve.com/chemistry/p/lennard-jones-plane-ground-state-triangular
Credit: @nlhoahiep

For `N ≥ 2` distinct points `x_1, …, x_N ∈ ℝ²` let `E_N(x) = ∑_{i<j} (|x_i - x_j|^(-12) - 2 |x_i - x_j|^(-6))`, let
`E_N^min` be its infimum and `e_∞ = lim E_N^min / N`. With `T` the triangular lattice spanned by `(1, 0)` and
`(1/2, √3/2)` and `ζ_T(s) = ∑_{p ∈ T ∖ {0}} |p|^(-s)`, the question is whether `e_∞ = -ζ_T(6)² / (2 ζ_T(12))`.

Formalisation: `e_∞ ≤ -ζ_T(6)²/(2 ζ_T(12))` is known (scaled triangular crystals). `E_N^min` is subadditive (put two
clusters far apart), so by Fekete's lemma `e_∞ = inf_N E_N^min / N`; hence the open lower bound `e_∞ ≥ c` says exactly
that `E_N(x) ≥ c N` for every `N ≥ 2` and all distinct `x_1, …, x_N`, which is `main`. A configuration with
`E_N(x) < c N` would be an arrangement of strictly lower energy per atom. The lattice sums converge since `s > 2`.
-/

namespace OMA.S_lennard_jones_plane_ground_state_triangular

/-- The plane. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The Lennard-Jones energy `∑_{i<j} (r^(-12) - 2 r^(-6))`, `r = |x_i - x_j|`. -/
noncomputable def energy {N : ℕ} (x : Fin N → E2) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, (((dist (x i) (x j)) ^ 12)⁻¹ - 2 * ((dist (x i) (x j)) ^ 6)⁻¹)

/-- The point `a (1, 0) + b (1/2, √3/2)` of the triangular lattice. -/
noncomputable def triangular (a b : ℤ) : E2 :=
  !₂[(a : ℝ) + (b : ℝ) / 2, (b : ℝ) * Real.sqrt 3 / 2]

/-- `ζ_T(s) = ∑_{p ∈ T ∖ {0}} |p|^(-s)`. -/
noncomputable def zeta (s : ℝ) : ℝ :=
  ∑' ab : ℤ × ℤ, if ab = 0 then 0 else ‖triangular ab.1 ab.2‖ ^ (-s)

/-- No configuration has energy per atom below the best triangular crystal. -/
theorem main : ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → E2, Function.Injective x →
    -(zeta 6 ^ 2 / (2 * zeta 12)) * N ≤ energy x := by
  sorry

end OMA.S_lennard_jones_plane_ground_state_triangular
