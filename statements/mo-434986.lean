import Mathlib

/-!
# Fredholm alternative for the Neumann Laplacian

Source: https://mathoverflow.net/questions/434986 (student, 2022-11-20; CC BY-SA).
Credit: @Toolbloxindex

For a bounded Lipschitz domain $\Omega$ in $\mathbb{R}^n$, a forcing term $f \in L^2(\Omega)$,
and a Neumann Laplacian eigenvalue $\mu$, the question concerns the equation
$-\Delta u = \mu u + f$ with homogeneous Neumann boundary conditions.
Is it true that a weak solution in $H^1(\Omega)$ exists if and only if $f$ is perpendicular to any eigenfunction of $\mu$?

Conventions: The ambient space is real Euclidean space of arbitrary positive dimension, indexed
by `d : ℕ` with dimension `d + 1`. A bounded Lipschitz domain is a bounded connected open set
that is locally a strict epigraph at each boundary point in a translated orthonormal chart.
The chart uses a ball, and the graph is Lipschitz on the horizontal ball of the same radius.
Mathlib's `volume` restricted to the domain supplies Lebesgue measure for the integrals and
`Lp ℝ 2`, whose elements are classes modulo equality almost everywhere. The coordinatewise weak
first derivatives are square-integrable and defined by testing against smooth functions with
compact support in the domain. The weak Neumann equation uses all of $H^1(\Omega)$ as its test space.
An eigenfunction is a solution with zero forcing and nonzero $L^2$ class. Perpendicularity uses
Mathlib's real $L^2$ inner product.

Not stated here: The Dirichlet analogue, the second Green identity, and the general
compact-resolvent operator assertion from the comment.
-/

namespace OMA.S_mo_434986

open Set MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace NNReal

/-- The ambient Euclidean space, with `d` horizontal coordinates and one last coordinate. -/
abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

/-- A bounded connected open set with a Lipschitz graph chart at each boundary point. -/
def IsBoundedLipschitzDomain {d : ℕ} (Ω : Set (Ambient d)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x ∈ frontier Ω,
      ∃ (q : Ambient d ≃ₗᵢ[ℝ] Ambient d) (r : ℝ) (K : ℝ≥0)
        (g : EuclideanSpace ℝ (Fin d) → ℝ),
        0 < r ∧ LipschitzOnWith K g (Metric.ball 0 r) ∧
          ∀ y ∈ Metric.ball x r,
            let z := q (y - x)
            let z' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => z (Fin.castSucc i))
            (y ∈ Ω ↔ g z' < z (Fin.last d))

/-- Lebesgue measure restricted to the domain. -/
noncomputable def domainMeasure {d : ℕ} (Ω : Set (Ambient d)) : Measure (Ambient d) :=
  volume.restrict Ω

/-- Real square-integrable functions modulo equality almost everywhere on the domain. -/
noncomputable abbrev DomainL2 {d : ℕ} (Ω : Set (Ambient d)) := Lp ℝ 2 (domainMeasure Ω)

/-- A square-integrable function with square-integrable first weak derivatives. -/
structure H1 {d : ℕ} (Ω : Set (Ambient d)) where
  value : DomainL2 Ω
  grad : Fin (d + 1) → DomainL2 Ω
  weakDerivative :
    ∀ (i : Fin (d + 1)) (φ : Ambient d → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ x, value x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) ∂domainMeasure Ω) =
          -(∫ x, grad i x * φ x ∂domainMeasure Ω)

/-- The weak equation for `-Δu = μu + f` with homogeneous Neumann boundary conditions. -/
def IsWeakNeumannSolution {d : ℕ} {Ω : Set (Ambient d)} (μ : ℝ) (f : DomainL2 Ω)
    (u : H1 Ω) : Prop :=
  ∀ v : H1 Ω,
    (∫ x, ∑ i, u.grad i x * v.grad i x ∂domainMeasure Ω) =
      ∫ x, (μ * u.value x + f x) * v.value x ∂domainMeasure Ω

/-- A nonzero weak eigenfunction of the Neumann Laplacian at `μ`. -/
def IsNeumannEigenfunction {d : ℕ} {Ω : Set (Ambient d)} (μ : ℝ) (u : H1 Ω) : Prop :=
  u.value ≠ 0 ∧ IsWeakNeumannSolution μ 0 u

theorem main :
    ∀ (d : ℕ) (Ω : Set (Ambient d)), IsBoundedLipschitzDomain Ω →
      ∀ (f : DomainL2 Ω) (μ : ℝ), (∃ u : H1 Ω, IsNeumannEigenfunction μ u) →
        ((∃ u : H1 Ω, IsWeakNeumannSolution μ f u) ↔
          (∀ v : H1 Ω, IsNeumannEigenfunction μ v → ⟪f, v.value⟫_ℝ = 0)) := by
  sorry

end OMA.S_mo_434986
