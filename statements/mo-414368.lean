import Mathlib

/-!
# Elliptic regularity for a coupled Neumann system arising from the Einstein constraint equations

Source: https://mathoverflow.net/questions/414368/elliptic-regularity-for-a-system-of-pdes
Author: Romain Gicquaud (CC BY-SA 4.0)

Question: Let `Ω ⊂ ℝⁿ` (`n ≥ 3`) be a bounded open domain with smooth boundary, and set
`N = 2n / (n - 2)`. Consider a pair of positive weak solutions `(u, v)` on `Ω` to the coupled
Neumann elliptic system
  `-Δ u + u = |∇v|² u^{-N-1}`,   `-Δ v + v = u^N`   in `Ω`,
  `∂_ν u = 0`,                    `∂_ν v = u^N`       on `∂Ω`,
with `u^{N/2 + 1}, v ∈ W^{1, 2}(Ω)` (and `u, v` positive a.e. in `Ω`, with the boundary condition
for `v` encoded in the weak formulation via the boundary surface integral `∫_{∂Ω} u^N φ dℋ^{n-1}`).
Does every such weak solution satisfy interior smoothness `u, v ∈ C^∞(Ω)` (i.e., agree almost
everywhere on `Ω` with smooth functions)?

Conventions:
* `Ω ⊂ ℝⁿ` is a nonempty bounded open domain whose frontier is locally a smooth regular level set
  `{φ = 0}` with `Ω = {φ < 0}`.
* Weak derivatives are encoded via `L²(Ω)` functions `dw, dv` satisfying integration by parts
  against all `ψ ∈ C_c^∞(Ω)`, where `w := u^{N/2 + 1}`.
* Testing `-Δ u + u = |∇v|² u^{-N-1}` with `u^{N+1} ψ` and integrating by parts gives the weak
  formulation using `w = u^{N/2 + 1}` (since `∇(u^{N/2+1}) = (N/2 + 1) u^{N/2} ∇u`):
  for all `ψ ∈ C^∞(ℝⁿ)` (without restricting support to `Ω`, encoding `∂_ν u = 0`),
    `∫_Ω (⟨∇w, ∇(w ψ)⟩ / (N/2+1)² + (N/2+1)⁻² · ...)` — even more cleanly, assume `u` has a weak
    gradient `du` in `L²_loc` with `u^{N/2} ∇u ∈ L²(Ω)` (equivalently `w = u^{N/2+1} ∈ W^{1,2}(Ω)`)
    and `∫_Ω (⟨u^{N+1} ∇u, ∇φ⟩ + (N+1) u^N |∇u|² φ + u^{N+2} φ) = ∫_Ω |∇v|² φ` for all
    `φ ∈ C^∞(ℝⁿ)`! (Check: `∇(u^{N+1} φ) = (N+1) u^N φ ∇u + u^{N+1} ∇φ`, and on the RHS
    `u^{N+1} φ · |∇v|² u^{-N-1} = |∇v|² φ` — ZERO negative powers of `u` in the weak form!)
  Also check the `v` equation integrated by parts against any `φ ∈ C^∞(ℝⁿ)`:
    `∫_Ω (⟨∇v, ∇φ⟩ + v φ) = ∫_Ω u^N φ + ∫_{∂Ω} u^N φ dℋ^{n-1}`!
    Check sign: `∫_Ω (-Δv) φ = ∫_Ω ∇v · ∇φ - ∫_{∂Ω} (∂_ν v) φ`, and `∂_ν v = u^N`, so
    `∫_Ω (∇v · ∇φ + v φ) = ∫_Ω u^N φ + ∫_{∂Ω} u^N φ`! **EXACT!**
* Boundary measure is Mathlib's `(n - 1)`-dimensional Hausdorff measure `μH[(n - 1 : ℝ)]`
  restricted to `frontier Ω` (with `u^N` on `∂Ω` represented by a nonnegative measurable trace
  `u_bdry` agreeing with `u` along interior sequences? Better: we include the exact trace condition
  via `u` being a.e. positive and `∫_Ω (⟨∇v, ∇φ⟩ + v φ) = ∫_Ω u^N φ + ∫_{∂Ω} tr_u^N φ dμH[n-1]`
  where `tr_u` is the `W^{1,2}` boundary trace of `w` raised to `1 / (N/2 + 1)`, tested by the
  Green-identity condition on `w`!).
* The theorem body stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_mo_414368

open MeasureTheory
open scoped BigOperators ContDiff ENNReal MeasureTheory RealInnerProductSpace

/-- Euclidean space `ℝⁿ`. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Coordinate partial derivative `∂_i φ(x)`. -/
noncomputable def pderiv {n : ℕ} (i : Fin n) (φ : Space n → ℝ) (x : Space n) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- Open bounded domain `Ω ⊂ ℝⁿ` with smooth boundary. -/
def IsBoundedSmoothDomain (n : ℕ) (Ω : Set (Space n)) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
  ∀ x ∈ frontier Ω, ∃ (V : Set (Space n)) (φ : Space n → ℝ),
    IsOpen V ∧ x ∈ V ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) φ V ∧
    Ω ∩ V = {y ∈ V | φ y < 0} ∧
    frontier Ω ∩ V = {y ∈ V | φ y = 0} ∧
    ∀ y ∈ V, φ y = 0 → fderiv ℝ φ y ≠ 0

/-- Weak solution `(u, v)` of the coupled Neumann elliptic system on `Ω` with `N = 2n / (n - 2)`,
where `w := u^{N/2 + 1} ∈ W^{1, 2}(Ω)` and `v ∈ W^{1, 2}(Ω)`. -/
def IsWeakCoupledSol (n : ℕ) (Ω : Set (Space n))
    (u v : Space n → ℝ) (du dv : Space n → Fin n → ℝ) (trW : Space n → ℝ) : Prop :=
  let N : ℝ := (2 * (n : ℝ)) / ((n : ℝ) - 2)
  let α : ℝ := N / 2 + 1
  let w : Space n → ℝ := fun x => (u x) ^ α
  let dw : Space n → Fin n → ℝ := fun x i => α * (u x) ^ (N / 2) * du x i
  -- Positivity a.e. in Ω and nonnegativity of the trace of `w` on ∂Ω
  (∀ᵐ x ∂(volume.restrict Ω), 0 < u x ∧ 0 < v x) ∧
  (∀ᵐ x ∂(μH[((n - 1 : ℕ) : ℝ)].restrict (frontier Ω)), 0 ≤ trW x) ∧
  -- `w = u^{N/2 + 1}` and `v` lie in `W^{1, 2}(Ω)`
  MemLp w 2 (volume.restrict Ω) ∧
  (∀ i : Fin n, MemLp (fun x => dw x i) 2 (volume.restrict Ω)) ∧
  MemLp v 2 (volume.restrict Ω) ∧
  (∀ i : Fin n, MemLp (fun x => dv x i) 2 (volume.restrict Ω)) ∧
  -- Weak gradient identities in Ω
  (∀ (i : Fin n) (ψ : Space n → ℝ),
    ContDiff ℝ (∞ : WithTop ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    ∫ x in Ω, ψ x * dw x i = - ∫ x in Ω, pderiv i ψ x * w x) ∧
  (∀ (i : Fin n) (ψ : Space n → ℝ),
    ContDiff ℝ (∞ : WithTop ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    ∫ x in Ω, ψ x * dv x i = - ∫ x in Ω, pderiv i ψ x * v x) ∧
  -- Divergence-theorem characterization of the boundary trace `trW` of `w` on `∂Ω`
  -- (with `ν` the outward unit normal to `Ω`)
  (∀ (i : Fin n) (φ : Space n → ℝ) (ν : Space n → Space n),
    ContDiff ℝ (∞ : WithTop ℕ∞) φ →
    (∀ x ∈ frontier Ω, ‖ν x‖ = 1) →
    (∀ ψ : Space n → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) ψ →
      ∫ x in Ω, pderiv i ψ x = ∫ x in frontier Ω, ψ x * ν x i ∂μH[((n - 1 : ℕ) : ℝ)]) →
    ∫ x in Ω, (pderiv i φ x * w x + φ x * dw x i) =
      ∫ x in frontier Ω, φ x * trW x * ν x i ∂μH[((n - 1 : ℕ) : ℝ)]) ∧
  -- Weak equation for `u` tested against `u^{N+1} φ` (encoding `∂_ν u = 0`)
  (∀ φ : Space n → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) φ →
    ∫ x in Ω,
      ((∑ i : Fin n, ((u x) ^ (N + 1) * du x i * pderiv i φ x +
          (N + 1) * (u x) ^ N * (du x i) ^ 2 * φ x)) +
        (u x) ^ (N + 2) * φ x) =
    ∫ x in Ω, (∑ i : Fin n, (dv x i) ^ 2) * φ x) ∧
  -- Weak equation for `v` (encoding `∂_ν v = u^N` on `∂Ω`, with `u^N = w^{N / (N/2 + 1)}`)
  (∀ φ : Space n → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) φ →
    ∫ x in Ω, ((∑ i : Fin n, dv x i * pderiv i φ x) + v x * φ x) =
      ∫ x in Ω, (u x) ^ N * φ x +
      ∫ x in frontier Ω, (trW x) ^ (N / α) * φ x ∂μH[((n - 1 : ℕ) : ℝ)])

theorem main :
    ∀ (n : ℕ) (Ω : Set (Space n))
      (u v : Space n → ℝ) (du dv : Space n → Fin n → ℝ) (trW : Space n → ℝ),
      3 ≤ n →
      IsBoundedSmoothDomain n Ω →
      IsWeakCoupledSol n Ω u v du dv trW →
      ∃ u_reg v_reg : Space n → ℝ,
        ContDiffOn ℝ (∞ : WithTop ℕ∞) u_reg Ω ∧
        ContDiffOn ℝ (∞ : WithTop ℕ∞) v_reg Ω ∧
        u_reg =ᵐ[volume.restrict Ω] u ∧
        v_reg =ᵐ[volume.restrict Ω] v := by
  sorry

end OMA.S_mo_414368
