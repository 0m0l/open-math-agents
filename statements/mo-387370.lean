import Mathlib

/-!
# Is each Lipschitz action of a finite group on the 3-sphere equivalent to a linear action?

Source: https://mathoverflow.net/questions/387370
Credit: @TannerHurst

Every action of a compact group on `S²` is equivalent (conjugate) to the linear action of a
subgroup of `O(3)`. On `S³` there are topological actions of finite groups that are not
equivalent to any linear action (for instance Bing's involution, whose fixed set is a wild
sphere), while every smooth action of a finite group on `S³` is equivalent to the linear action
of a subgroup of `O(4)`, by the work of Thurston and Perelman.

Question: is every Lipschitz action of a finite group on `S³` equivalent to the linear action
of a subgroup of `O(4)`, or are there topologically wild Lipschitz actions?

The statement below claims the first alternative.

Notes on the translation.

* `S³` is the unit sphere of `ℝ⁴ = EuclideanSpace ℝ (Fin 4)` with the induced (chordal)
  metric. Being Lipschitz for it is the same as being Lipschitz for the round metric.
* An action is a group homomorphism `ρ : G →* (S³ ≃ₜ S³)` (multiplication of homeomorphisms is
  composition). It is a Lipschitz action when every `ρ g` is Lipschitz. The action need not be
  faithful.
* `O(4)` is the group `ℝ⁴ ≃ₗᵢ[ℝ] ℝ⁴` of linear isometries of `ℝ⁴`. Equivalence to a linear
  action means conjugacy by a homeomorphism `h` of `S³`, that is `h ∘ ρ g = σ g ∘ h` on `S³`
  for a homomorphism `σ : G →* O(4)`.
-/

namespace OMA.S_mo_387370

/-- The unit sphere `S³` in `ℝ⁴`. -/
abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

theorem main : ∀ (G : Type) [Group G] [Finite G] (ρ : G →* (S3 ≃ₜ S3)),
    (∀ g : G, ∃ K, LipschitzWith K (ρ g)) →
    ∃ (h : S3 ≃ₜ S3)
      (σ : G →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))),
      ∀ (g : G) (x : S3), (h (ρ g x) : EuclideanSpace ℝ (Fin 4)) = σ g (h x) := by
  sorry

end OMA.S_mo_387370
