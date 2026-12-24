import Mathlib

/-!
# Green's function of the time-dependent Stokes equation

Source: https://mathoverflow.net/questions/319443

Let `Ω ⊂ ℝ^d` be a smooth bounded domain (`d ≥ 2`). The time-dependent Stokes Green
tensor `(G_{ij}(x, y, t), P_i(x, y, t))` solves:
* `∂_t G_{ij} - Δ_x G_{ij} + ∂_j P_i = 0` in `Ω × (0, ∞)`
* `∑_j ∂_j G_{ij} = 0` in `Ω × (0, ∞)`
* `G_{ij} = 0` on `∂Ω × (0, ∞)`
* `G_{ij}(x, y, 0) = δ_{ij} δ(x - y)` on `Ω` (tested against divergence-free `C_c^∞(Ω)` fields).

The question asks whether `G_{ij}` satisfies the pointwise Gaussian bound
`|G_{ij}(x, y, t)| ≤ C t^{-d/2} exp(-|x - y|^2 / t)`.

This is false: the nonlocal Leray projection prevents exponential spatial decay at small `t > 0`.
-/

namespace OMA.S_mo_319443

open MeasureTheory

/-- A smooth (`C^∞`) nonempty bounded open domain in `ℝ^d` defined by a nondegenerate
defining function `φ`. -/
def IsSmoothBoundedDomain {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
  ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ ∧ Ω = {x | φ x < 0} ∧
    ∀ x ∈ frontier Ω, fderiv ℝ φ x ≠ 0

/-- The defining properties of the time-dependent Stokes Green tensor `(G, P)` on `Ω`
for `t > 0`, with initial condition `G_{ij}(x, y, 0) = δ_{ij} δ(x - y)` on `C_{c,σ}^∞(Ω)`. -/
structure IsStokesGreenTensor {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (P : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop where
  continuous_closure : ∀ i j y t, y ∈ Ω → 0 < t →
    ContinuousOn (fun x => G i j x y t) (closure Ω)
  smooth_spatial : ∀ i j y t, y ∈ Ω → 0 < t →
    ContDiffOn ℝ 2 (fun x => G i j x y t) Ω ∧
    ContDiffOn ℝ 1 (fun x => P i x y t) Ω ∧
    (∃ M : ℝ, ∀ x ∈ Ω, ‖fderiv ℝ (fun z => G i j z y t) x‖ ≤ M)
  diff_time : ∀ i j y t, y ∈ Ω → 0 < t → ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s => G i j x y s) t
  momentum_eq : ∀ i j y t, y ∈ Ω → 0 < t → ∀ x ∈ Ω,
    deriv (fun s => G i j x y s) t -
      (∑ k : Fin d, fderiv ℝ (fun z => fderiv ℝ (fun w => G i j w y t) z
        (EuclideanSpace.single k (1 : ℝ))) x (EuclideanSpace.single k (1 : ℝ))) +
      fderiv ℝ (fun z => P i z y t) x (EuclideanSpace.single j (1 : ℝ)) = 0
  div_eq_zero : ∀ i y t, y ∈ Ω → 0 < t → ∀ x ∈ Ω,
    (∑ j : Fin d, fderiv ℝ (fun z => G i j z y t) x (EuclideanSpace.single j (1 : ℝ))) = 0
  bdry_eq_zero : ∀ i j y t, y ∈ Ω → 0 < t → ∀ x ∈ frontier Ω,
    G i j x y t = 0
  initial_cond : ∀ i y, y ∈ Ω →
    ∀ v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v → tsupport v ⊆ Ω →
      (∀ x, (∑ j : Fin d, fderiv ℝ (fun z => v z j) x
        (EuclideanSpace.single j (1 : ℝ))) = 0) →
      Filter.Tendsto (fun t => ∫ x in Ω, ∑ j : Fin d, G i j x y t * v x j)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (v y i))

/-- Does the time-dependent Stokes Green tensor on a smooth bounded domain `Ω ⊂ ℝ^d` (`d ≥ 2`)
satisfy the pointwise Gaussian bound `|G_{ij}(x, y, t)| ≤ C t^{-d/2} exp(-|x - y|^2 / t)`? -/
theorem main : ∀ (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))),
    2 ≤ d → IsSmoothBoundedDomain Ω →
    ∃ (G : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (P : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ),
      IsStokesGreenTensor Ω G P ∧
      ∃ C > 0, ∀ (i j : Fin d) (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ),
        x ∈ Ω → y ∈ Ω → 0 < t →
        |G i j x y t| ≤ C * t ^ (-(d : ℝ) / 2) * Real.exp (-dist x y ^ 2 / t) := by
  sorry

end OMA.S_mo_319443
