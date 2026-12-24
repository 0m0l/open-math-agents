import Mathlib

/-!
# How far must atoms look alike before the whole structure is a perfect crystal?

Sources: https://arxiv.org/abs/1909.05805, https://arxiv.org/abs/2306.11127
Problem page: https://lefttosolve.com/chemistry/p/identical-atomic-surroundings-radius-below-ten-r
Credit: @nlhoahiep

Let `0 < r < R`. `X ⊆ ℝ³` is a Delone set with parameters `(r, R)` if every open ball of radius `r` contains at most one
point of `X` and every closed ball of radius `R` contains at least one. The `ρ`-cluster of `x ∈ X` is
`C_x(ρ) = {y ∈ X : |y - x| ≤ ρ}`; `C_x(ρ)` and `C_y(ρ)` are equivalent if an isometry `g` of `ℝ³` has `g x = y` and
`g (C_x(ρ)) = C_y(ρ)`. `X` is a regular system if for all `x, y ∈ X` some isometry `g` has `g x = y` and `g X = X`.
It is proved that equivalence of all `10R`-clusters makes `X` a regular system. Task: find `c < 10` such that for all
`r, R` and every Delone set with parameters `(r, R)`, equivalence of all `cR`-clusters implies that `X` is regular.

Formalisation: `main` asks for some real `c < 10` with this property. Any such `c` is at least the optimal constant,
which is known to be at least 6, so no small or negative `c` can satisfy it.
-/

namespace OMA.S_identical_atomic_surroundings_radius_below_ten_r

/-- `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- `X` is a Delone set with parameters `(r, R)`. -/
def IsDelone (X : Set E3) (r R : ℝ) : Prop :=
  (∀ a : E3, (X ∩ Metric.ball a r).Subsingleton) ∧ ∀ a : E3, (X ∩ Metric.closedBall a R).Nonempty

/-- The `ρ`-cluster `C_x(ρ)`. -/
def cluster (X : Set E3) (x : E3) (ρ : ℝ) : Set E3 :=
  X ∩ Metric.closedBall x ρ

/-- `C_x(ρ)` and `C_y(ρ)` are equivalent. -/
def ClustersEquivalent (X : Set E3) (x y : E3) (ρ : ℝ) : Prop :=
  ∃ g : E3 ≃ᵢ E3, g x = y ∧ g '' cluster X x ρ = cluster X y ρ

/-- `X` is a regular system. -/
def IsRegularSystem (X : Set E3) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∃ g : E3 ≃ᵢ E3, g x = y ∧ g '' X = X

/-- Some `c < 10` works in the local criterion for regular systems in `ℝ³`. -/
theorem main : ∃ c : ℝ, c < 10 ∧ ∀ (r R : ℝ) (X : Set E3), 0 < r → r < R → IsDelone X r R →
    (∀ x ∈ X, ∀ y ∈ X, ClustersEquivalent X x y (c * R)) → IsRegularSystem X := by
  sorry

end OMA.S_identical_atomic_surroundings_radius_below_ten_r
