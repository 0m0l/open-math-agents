import Mathlib

/-!
# Planar crystals with two points per cell and their pair distances

Source: H. Wang and S. Torquato, Can one hear the shape of a crystal?,
https://arxiv.org/abs/2502.02819 (conjecture n_min(2) = 3, abstract and Section IV)

A crystal with two points per cell is Λ ∪ (Λ + t), where Λ is a lattice in the plane and t is not
in Λ. Its pair distances, counted with multiplicity, are the same seen from every point of the
crystal: the norms of the vectors of Λ and of t + Λ (equation (5) of the paper, equivalently its
g₂). The conjecture
n_min(2) = 3 implies that two such crystals with the same density and the same pair distances are
isometric. Equal density already follows from equal counts, so the covolume hypothesis is
redundant.
-/

namespace OMA.S_isospectral_two_point_planar_crystals_are_congruent

abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The lattice of integer combinations of a basis of the plane. -/
def lattice (b : Module.Basis (Fin 2) ℝ Plane) : Set Plane :=
  (Submodule.span ℤ (Set.range b) : Set Plane)

/-- The area of a fundamental cell. -/
noncomputable def covolume (b : Module.Basis (Fin 2) ℝ Plane) : ℝ :=
  |(Matrix.of fun i j : Fin 2 => b j i).det|

/-- The crystal `Λ ∪ (Λ + t)`. -/
def crystal (b : Module.Basis (Fin 2) ℝ Plane) (t : Plane) : Set Plane :=
  lattice b ∪ (fun v => v + t) '' lattice b

/-- The number of points of the crystal at distance `r` from a given point of the crystal.
The term `v = 0` counts the point itself at `r = 0`. -/
noncomputable def multiplicity (b : Module.Basis (Fin 2) ℝ Plane) (t : Plane) (r : ℝ) : ℕ :=
  {v ∈ lattice b | ‖v‖ = r}.ncard + {v ∈ lattice b | ‖v + t‖ = r}.ncard

/-- Equal-density crystals with two points per cell and equal pair distances are isometric. -/
theorem main :
    ∀ (b₁ b₂ : Module.Basis (Fin 2) ℝ Plane) (t₁ t₂ : Plane),
      t₁ ∉ lattice b₁ → t₂ ∉ lattice b₂ → covolume b₁ = covolume b₂ →
      (∀ r : ℝ, multiplicity b₁ t₁ r = multiplicity b₂ t₂ r) →
      ∃ f : Plane ≃ᵢ Plane, f '' crystal b₁ t₁ = crystal b₂ t₂ := by
  sorry

end OMA.S_isospectral_two_point_planar_crystals_are_congruent
