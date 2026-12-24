import Mathlib

/-!
# Are the crystallographically symmetric sites of every atomic structure spread everywhere?

Source: https://arxiv.org/abs/2011.00558 (N. Dolbilin; Dolbilin and Shtogrin, 2022)
Problem page: https://lefttosolve.com/chemistry/p/delone-set-crystalline-kernel-conjecture
Credit: @nlhoahiep

A set `X ⊆ ℝ³` is a Delone set with parameters `(r, R)` if every open ball of radius `r` contains at most one point of
`X` and every closed ball of radius `R` contains at least one; `R` is taken smallest (the covering radius). For `x ∈ X`
the cluster of radius `ρ` is `C_x(ρ) = {y ∈ X : |y - x| ≤ ρ}`. The local group `S_x` is the group of isometries of `ℝ³`
that fix `x` and map `C_x(2R)` onto itself. The crystalline kernel `K` is the set of `x ∈ X` such that every rotation
in `S_x` has order `1, 2, 3, 4` or `6`.

Dolbilin's conjecture: there is an absolute constant `k` such that, for every Delone set `X ⊆ ℝ³` with covering radius
`R`, every closed ball of radius `k R` contains a point of `K`.

An isometry of `ℝ³` fixing `x` is `y ↦ x + A (y - x)` with `A` a linear isometry; it is a rotation when `det A = 1`,
and its order is the order of `A` in the group of linear isometries.
-/

namespace OMA.S_delone_set_crystalline_kernel_conjecture

/-- Euclidean space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Every open ball of radius `r` contains at most one point of `X`. -/
def IsPackingRadius (X : Set E3) (r : ℝ) : Prop :=
  0 < r ∧ ∀ a : E3, (X ∩ Metric.ball a r).Subsingleton

/-- Every closed ball of radius `R` contains at least one point of `X`. -/
def IsCoveringRadius (X : Set E3) (R : ℝ) : Prop :=
  ∀ a : E3, (X ∩ Metric.closedBall a R).Nonempty

/-- The cluster `C_x(ρ)`. -/
def cluster (X : Set E3) (x : E3) (ρ : ℝ) : Set E3 :=
  X ∩ Metric.closedBall x ρ

/-- The isometry of `ℝ³` that fixes `x` and has linear part `A`. -/
noncomputable def about (x : E3) (A : E3 ≃ₗᵢ[ℝ] E3) (y : E3) : E3 :=
  x + A (y - x)

/-- The rotations of the local group `S_x`: linear parts of determinant one whose isometry about `x` maps the cluster
`C_x(2R)` onto itself. -/
def localRotations (X : Set E3) (R : ℝ) (x : E3) : Set (E3 ≃ₗᵢ[ℝ] E3) :=
  {A | LinearMap.det (A.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1 ∧
    about x A '' cluster X x (2 * R) = cluster X x (2 * R)}

/-- The crystalline kernel: points of `X` whose local rotations all have order `1, 2, 3, 4` or `6`. -/
def kernel (X : Set E3) (R : ℝ) : Set E3 :=
  {x ∈ X | ∀ A ∈ localRotations X R x, orderOf A ∈ ({1, 2, 3, 4, 6} : Set ℕ)}

/-- Dolbilin's crystalline kernel conjecture in `ℝ³`. -/
theorem main : ∃ k : ℝ, ∀ (X : Set E3) (r R : ℝ), IsPackingRadius X r → IsCoveringRadius X R →
    (∀ R', IsCoveringRadius X R' → R ≤ R') →
    ∀ a : E3, (kernel X R ∩ Metric.closedBall a (k * R)).Nonempty := by
  sorry

end OMA.S_delone_set_crystalline_kernel_conjecture
