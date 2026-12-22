import Mathlib

/-!
# Non-homogeneous modified Helmholtz equation on an infinite cylinder with Robin boundary condition

Source: https://mathoverflow.net/questions/138830/nh-modified-helmholtz-equation-with-robin-boundary-condition
Credit: @dr-jun

What is stated: MathOverflow 138830 asks for the Green's function of the non-homogeneous
modified Helmholtz equation arising from the diffusion approximation in biomedical optical imaging,
  `Δψ - k² ψ = -(1 / D) δ(x - x₀, z - z₀)`
on an infinite cylinder `B_a × ℝ ⊂ ℝ² × ℝ` of radius `a > 0` (`k > 0`, `D > 0`), with the
outward-normal Robin boundary condition `ψ - κ ∂_n ψ = 0` on the lateral wall `∂B_a × ℝ`
and decay/boundedness as `|z| → ∞`.

We formalize both sides of the exact spectral answer:
1. Sharp resonance obstruction for the stated minus-sign outward-normal Robin condition:
   at the critical Robin length `κ_* = I₀(k a) / (k I₁(k a))`, where `I₀` and `I₁` are the
   modified Bessel functions of the first kind, the radial function `v(x) = I₀(k ‖x‖)` is a
   nonzero zero-mode of `-Δ_x + k²` satisfying `v - κ_* ∂_n v = 0` on `∂B_a`. Consequently,
   for every interior point source `(x₀, z₀) ∈ B_a × ℝ`, no weak Robin-cylinder Green's function
   can have uniformly bounded cross-sectional `L¹` norm as `|z| → ∞` (in particular, no bounded
   or decaying Green's function exists).
2. Explicit decaying axial Green's function for every non-resonant transverse eigenvalue `λ > -k²`
   (covering all positive modes of the physical biomedical imaging Robin condition `ψ + κ' ∂_n ψ = 0`
   with `κ' ≥ 0`): with `γ = √(k² + λ) > 0`, the function `G(z) = exp(-γ |z - z₀|) / (2 D γ)`
   is continuous, positive, vanishes at `±∞`, and solves the exact distributional axial equation
   `∫_ℝ G(z) (η''(z) - (k² + λ) η(z)) dz = -(1 / D) η(z₀)` for every `C²` compactly supported `η`.
-/

namespace OMA.S_mo_138830

open Filter MeasureTheory Topology
open scoped BigOperators

noncomputable section

/-- Two-dimensional cross-section `ℝ²`. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Open cross-sectional disk `B_a = {x ∈ ℝ² : ‖x‖ < a}`. -/
def disk (a : ℝ) : Set R2 :=
  Metric.ball (0 : R2) a

/-- Boundary circle `∂B_a = {x ∈ ℝ² : ‖x‖ = a}`. -/
def boundaryCircle (a : ℝ) : Set R2 :=
  Metric.sphere (0 : R2) a

/-- Standard orthonormal basis vector `e_i` of `ℝ²`. -/
def basisVec (i : Fin 2) : R2 :=
  EuclideanSpace.single i 1

/-- Partial derivative `∂_i v(x)` on `ℝ²`. -/
def partialDeriv (i : Fin 2) (v : R2 → ℝ) (x : R2) : ℝ :=
  fderiv ℝ v x (basisVec i)

/-- Two-dimensional cross-sectional Laplacian `Δ_x v = ∂_0² v + ∂_1² v`. -/
def laplacian2D (v : R2 → ℝ) (x : R2) : ℝ :=
  ∑ i : Fin 2, partialDeriv i (partialDeriv i v) x

/-- Outward unit normal derivative `∂_n v(x) = Dv(x)(a⁻¹ • x)` on `∂B_a`. -/
def outwardNormalDeriv (a : ℝ) (v : R2 → ℝ) (x : R2) : ℝ :=
  fderiv ℝ v x (a⁻¹ • x)

/-- Modified Bessel function of the first kind of order 0:
`I₀(t) = ∑_{n=0}^∞ (t / 2)^(2n) / (n!)²`. -/
def besselI0 (t : ℝ) : ℝ :=
  ∑' n : ℕ, (t / 2) ^ (2 * n) / ((n.factorial : ℝ) ^ 2)

/-- Modified Bessel function of the first kind of order 1:
`I₁(t) = ∑_{n=0}^∞ (t / 2)^(2n+1) / (n! (n+1)!)`. -/
def besselI1 (t : ℝ) : ℝ :=
  ∑' n : ℕ, (t / 2) ^ (2 * n + 1) / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))

/-- Critical resonant Robin length `κ_* = I₀(k a) / (k I₁(k a))` for the outward-normal
Robin condition `ψ - κ ∂_n ψ = 0` on `∂B_a`. -/
def resonantRobinLength (a k : ℝ) : ℝ :=
  besselI0 (k * a) / (k * besselI1 (k * a))

/-- Weak (distributional) Green's function for `Δ_{x,z} ψ - k² ψ = -(1 / D) δ_{(x₀, z₀)}`
on `B_a × ℝ` with outward-normal Robin boundary condition `ψ - κ ∂_n ψ = 0` on `∂B_a × ℝ`,
tested against separable `C²` test functions `φ(x, z) = v(x) η(z)` satisfying the adjoint
Robin condition `v - κ ∂_n v = 0` on `∂B_a` and compact support in `z`. -/
def IsRobinCylinderGreen (a k D κ : ℝ) (x₀ : R2) (z₀ : ℝ) (ψ : R2 → ℝ → ℝ) : Prop :=
  ∀ (v : R2 → ℝ) (η : ℝ → ℝ),
    ContDiff ℝ 2 v →
    (∀ x ∈ boundaryCircle a, v x - κ * outwardNormalDeriv a v x = 0) →
    ContDiff ℝ 2 η →
    HasCompactSupport η →
    (∀ z : ℝ, IntegrableOn (fun x => ψ x z * v x) (disk a) volume) ∧
    (∀ z : ℝ, IntegrableOn (fun x => ψ x z * (laplacian2D v x - k ^ 2 * v x)) (disk a) volume) ∧
    Integrable
      (fun z : ℝ =>
        (∫ x in disk a, ψ x z * (laplacian2D v x - k ^ 2 * v x)) * η z +
        (∫ x in disk a, ψ x z * v x) * deriv (deriv η) z)
      volume ∧
    ∫ z : ℝ,
        ((∫ x in disk a, ψ x z * (laplacian2D v x - k ^ 2 * v x)) * η z +
         (∫ x in disk a, ψ x z * v x) * deriv (deriv η) z) =
      -(1 / D) * (v x₀ * η z₀)

/-- Uniform cross-sectional `L¹` boundedness of `ψ` along the cylinder axis `z ∈ ℝ`. -/
def HasBoundedCrossSectionL1 (a : ℝ) (ψ : R2 → ℝ → ℝ) : Prop :=
  ∃ B : ℝ, ∀ z : ℝ,
    IntegrableOn (fun x => ψ x z) (disk a) volume ∧
    ∫ x in disk a, |ψ x z| ≤ B

/-- Exact decaying axial modal Green's function for a transverse eigenvalue `λ > -k²`. -/
def axialGreen (k D lam z₀ z : ℝ) : ℝ :=
  Real.exp (-Real.sqrt (k ^ 2 + lam) * |z - z₀|) / (2 * D * Real.sqrt (k ^ 2 + lam))

theorem main :
    (∀ (a k D : ℝ) (x₀ : R2) (z₀ : ℝ),
      0 < a → 0 < k → 0 < D → x₀ ∈ disk a →
      ∀ (ψ : R2 → ℝ → ℝ),
        IsRobinCylinderGreen a k D (resonantRobinLength a k) x₀ z₀ ψ →
        ¬ HasBoundedCrossSectionL1 a ψ) ∧
    (∀ (k D lam z₀ : ℝ),
      0 < k → 0 < D → 0 < k ^ 2 + lam →
      let G := axialGreen k D lam z₀
      Continuous G ∧
      (∀ z : ℝ, 0 < G z) ∧
      Tendsto G atTop (nhds 0) ∧
      Tendsto G atBot (nhds 0) ∧
      ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → HasCompactSupport η →
        Integrable (fun z : ℝ => G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z)) volume ∧
        ∫ z : ℝ, G z * (deriv (deriv η) z - (k ^ 2 + lam) * η z) = -(1 / D) * η z₀) := by
  sorry

end

end OMA.S_mo_138830
