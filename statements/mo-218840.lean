import Mathlib

/-!
# Sobolev spaces, Finite Element Error Analysis

Source: https://mathoverflow.net/questions/218840

Let `Ω ⊂ ℝ²` be a bounded, convex, polygonal domain and, for `0 < ε < 1 / 2`, let
`H = { (u₁, u₂) ∈ H^{ε - 1/2}(Ω) × H^{ε - 1/2}(Ω) : div(u₁, u₂) ∈ L²(Ω) }`
equipped with the norm
`‖(u₁, u₂)‖_H = ‖div(u₁, u₂)‖_{L²(Ω)} + ‖u₁‖_{H^{ε - 1/2}(Ω)} + ‖u₂‖_{H^{ε - 1/2}(Ω)}`.
Is `C^∞(closure Ω) × C^∞(closure Ω)` dense in `H` with respect to `‖·‖_H`?
-/

namespace OMA.S_mo_218840

open MeasureTheory

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A subset `Ω ⊂ ℝ²` is a bounded, convex, polygonal domain if it is the nonempty open interior
of the convex hull of a finite set of points in `ℝ²`. -/
def IsBoundedConvexPolygonalDomain (Ω : Set Plane) : Prop :=
  ∃ P : Finset Plane, Ω = interior (convexHull ℝ (P : Set Plane)) ∧ Ω.Nonempty

/-- Smooth compactly supported real-valued test functions `C_c^∞(Ω)`. -/
def IsTestFunction (Ω : Set Plane) (φ : Plane → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- The type `C_c^∞(Ω)` of smooth compactly supported test functions on `Ω`. -/
abbrev TestFunction (Ω : Set Plane) : Type := {φ : Plane → ℝ // IsTestFunction Ω φ}

/-- The `i`-th partial derivative of `φ : ℝ² → ℝ`. -/
noncomputable def partialDeriv (i : Fin 2) (φ : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- The Bessel-potential Fourier weight `(1 + |2π ξ|²)^s` on `ℝ²` corresponding to the unitary
Fourier transform `ξ ↦ ∫ e^{-2π i ⟪x, ξ⟫} f(x) dx`. -/
noncomputable def besselWeight (s : ℝ) (ξ : Plane) : ℝ :=
  (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ s

/-- A real tempered distribution `U ∈ S'(ℝ²)` lies in `H^s(ℝ²)` with distributional Fourier
transform `Uhat` if `(1 + |2π ξ|²)^s ‖Uhat(ξ)‖²` is integrable and `U(ψ) = ∫ Uhat(ξ) (𝓕⁻ ψ)(ξ) dξ`
for every real Schwartz function `ψ`. -/
def HasSobolevFourier (s : ℝ) (U : SchwartzMap Plane ℝ →L[ℝ] ℝ) (Uhat : Plane → ℂ) : Prop :=
  AEStronglyMeasurable Uhat volume ∧
    Integrable (fun ξ : Plane => besselWeight s ξ * ‖Uhat ξ‖ ^ 2) volume ∧
    ∀ ψ : SchwartzMap Plane ℝ,
      (U ψ : ℂ) = ∫ ξ : Plane, Uhat ξ * FourierTransform.fourierInv (fun x : Plane => (ψ x : ℂ)) ξ

/-- Restriction of a real tempered distribution on `ℝ²` to `C_c^∞(Ω)`. -/
noncomputable def restrictToDomain (Ω : Set Plane) (U : SchwartzMap Plane ℝ →L[ℝ] ℝ)
    (φ : TestFunction Ω) : ℝ :=
  U (φ.2.2.1.toSchwartzMap φ.2.1)

/-- Membership of a distribution `u` on `Ω` in the fractional Sobolev space `H^s(Ω)` defined by
restriction from `H^s(ℝ²)`. -/
def MemHsDomain (Ω : Set Plane) (s : ℝ) (u : TestFunction Ω → ℝ) : Prop :=
  ∃ U : SchwartzMap Plane ℝ →L[ℝ] ℝ,
    (∃ Uhat : Plane → ℂ, HasSobolevFourier s U Uhat) ∧ restrictToDomain Ω U = u

/-- The restriction norm `‖u‖_{H^s(Ω)} = inf { ‖U‖_{H^s(ℝ²)} : U ∈ H^s(ℝ²), U|_Ω = u }`. -/
noncomputable def hsDomainNorm (Ω : Set Plane) (s : ℝ) (u : TestFunction Ω → ℝ) : ℝ :=
  sInf {t : ℝ | ∃ U : SchwartzMap Plane ℝ →L[ℝ] ℝ, ∃ Uhat : Plane → ℂ,
    HasSobolevFourier s U Uhat ∧ restrictToDomain Ω U = u ∧
      t = Real.sqrt (∫ ξ : Plane, besselWeight s ξ * ‖Uhat ξ‖ ^ 2)}

/-- A pair of distributions `u = (u₁, u₂)` on `Ω` has distributional divergence `g ∈ L²(Ω)`. -/
def HasWeakDiv (Ω : Set Plane) (u : (TestFunction Ω → ℝ) × (TestFunction Ω → ℝ))
    (g : Plane → ℝ) : Prop :=
  MemLp g 2 (volume.restrict Ω) ∧
    ∀ (φ : TestFunction Ω)
      (h₁ : IsTestFunction Ω (partialDeriv 0 φ.1))
      (h₂ : IsTestFunction Ω (partialDeriv 1 φ.1)),
      u.1 ⟨partialDeriv 0 φ.1, h₁⟩ + u.2 ⟨partialDeriv 1 φ.1, h₂⟩ =
        -∫ x in Ω, g x * φ.1 x

/-- The `L²(Ω)` norm `‖g‖_{L²(Ω)}`. -/
noncomputable def l2DomainNorm (Ω : Set Plane) (g : Plane → ℝ) : ℝ :=
  (eLpNorm g 2 (volume.restrict Ω)).toReal

/-- The `L²(Ω)` norm `‖div(u₁, u₂)‖_{L²(Ω)}` of the distributional divergence of `u`. -/
noncomputable def weakDivL2Norm (Ω : Set Plane)
    (u : (TestFunction Ω → ℝ) × (TestFunction Ω → ℝ)) : ℝ :=
  sInf {t : ℝ | ∃ g : Plane → ℝ, HasWeakDiv Ω u g ∧ t = l2DomainNorm Ω g}

/-- Membership in `H = { (u₁, u₂) ∈ H^{ε - 1/2}(Ω)² : div(u₁, u₂) ∈ L²(Ω) }`. -/
def MemH (Ω : Set Plane) (ε : ℝ) (u : (TestFunction Ω → ℝ) × (TestFunction Ω → ℝ)) : Prop :=
  MemHsDomain Ω (ε - 1 / 2) u.1 ∧
    MemHsDomain Ω (ε - 1 / 2) u.2 ∧
    ∃ g : Plane → ℝ, HasWeakDiv Ω u g

/-- The norm `‖(u₁, u₂)‖_H = ‖div(u₁, u₂)‖_{L²(Ω)} + ‖u₁‖_{H^{ε - 1/2}(Ω)} + ‖u₂‖_{H^{ε - 1/2}(Ω)}`. -/
noncomputable def normH (Ω : Set Plane) (ε : ℝ)
    (u : (TestFunction Ω → ℝ) × (TestFunction Ω → ℝ)) : ℝ :=
  weakDivL2Norm Ω u + hsDomainNorm Ω (ε - 1 / 2) u.1 + hsDomainNorm Ω (ε - 1 / 2) u.2

/-- Membership in `C^∞(closure Ω)`: functions agreeing on `closure Ω` with a `C^∞` function on
`ℝ²`. -/
def MemSmoothClosure (Ω : Set Plane) (v : Plane → ℝ) : Prop :=
  ∃ V : Plane → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V ∧ Set.EqOn v V (closure Ω)

/-- The regular distribution on `Ω` associated to a function `v : ℝ² → ℝ`. -/
noncomputable def toDistribution (Ω : Set Plane) (v : Plane → ℝ) (φ : TestFunction Ω) : ℝ :=
  ∫ x in Ω, v x * φ.1 x

/-- The pair of regular distributions on `Ω` associated to `(v₁, v₂)`. -/
noncomputable def pairToDistribution (Ω : Set Plane) (v : (Plane → ℝ) × (Plane → ℝ)) :
    (TestFunction Ω → ℝ) × (TestFunction Ω → ℝ) :=
  (toDistribution Ω v.1, toDistribution Ω v.2)

theorem main :
    ∀ (Ω : Set Plane), IsBoundedConvexPolygonalDomain Ω →
      ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
        (∀ v : (Plane → ℝ) × (Plane → ℝ),
          MemSmoothClosure Ω v.1 → MemSmoothClosure Ω v.2 →
            MemH Ω ε (pairToDistribution Ω v)) ∧
        (∀ u : (TestFunction Ω → ℝ) × (TestFunction Ω → ℝ), MemH Ω ε u →
          ∀ δ : ℝ, 0 < δ →
            ∃ v : (Plane → ℝ) × (Plane → ℝ),
              MemSmoothClosure Ω v.1 ∧ MemSmoothClosure Ω v.2 ∧
                normH Ω ε (u - pairToDistribution Ω v) < δ) := by
  sorry

end OMA.S_mo_218840
