import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open scoped Manifold
open MeasureTheory

namespace OMA.S_mo_420598

/-- Model space `ℂ²` for complex surfaces, carrying both complex dimension `2` and
real dimension `4`. -/
abbrev ComplexTwo : Type := Fin 2 → ℂ

/-- Standard positively oriented real basis `(1, 0), (i, 0), (0, 1), (0, i)` of `ℂ²`. -/
noncomputable def stdRealFrame : Fin 4 → ComplexTwo
  | 0 => ![1, 0]
  | 1 => ![Complex.I, 0]
  | 2 => ![0, 1]
  | 3 => ![0, Complex.I]

/-- Identification of `ℝ⁴` with `ℂ²` in the standard real coordinates
`(x₀, y₀, x₁, y₁) ↦ (x₀ + i y₀, x₁ + i y₁)`. -/
noncomputable def r4ToComplexTwo (r : Fin 4 → ℝ) : ComplexTwo :=
  ![(r 0 : ℂ) + (r 1 : ℂ) * Complex.I, (r 2 : ℂ) + (r 3 : ℂ) * Complex.I]

/-- Standard Lebesgue measure on `ℂ²` pushed forward from `ℝ⁴`. -/
noncomputable def stdMeasureComplexTwo : Measure ComplexTwo :=
  Measure.map r4ToComplexTwo volume

/-- Pullback of a pointwise real alternating `k`-form along the inverse of a chart `e`,
evaluated at `u ∈ ℂ²` on tangent vectors `v : Fin k → ℂ²`. -/
noncomputable def chartPullback {X : Type} [TopologicalSpace X] [ChartedSpace ComplexTwo X]
    {k : ℕ} (α : ∀ x : X, TangentSpace 𝓘(ℂ, ComplexTwo) x [⋀^Fin k]→ₗ[ℝ] ℝ)
    (e : OpenPartialHomeomorph X ComplexTwo) (u : ComplexTwo) (v : Fin k → ComplexTwo) : ℝ :=
  α (e.symm u) (fun j => mfderiv 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ComplexTwo) e.symm u (v j))

/-- A real `C^∞` differential `k`-form on a complex surface `X`. -/
structure SmoothForm (X : Type) [TopologicalSpace X] [ChartedSpace ComplexTwo X] (k : ℕ) where
  toFun : ∀ x : X, TangentSpace 𝓘(ℂ, ComplexTwo) x [⋀^Fin k]→ₗ[ℝ] ℝ
  smooth_in_chart : ∀ (x : X) (v : Fin k → ComplexTwo),
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => chartPullback toFun (chartAt ComplexTwo x) u v)
      (chartAt ComplexTwo x).target

/-- Exterior derivative relation `dα = d α` between a smooth `k`-form `α` and a smooth
`(k + 1)`-form `dα`, expressed in holomorphic charts by the alternating directional-derivative
formula. -/
def IsExtDeriv (X : Type) [TopologicalSpace X] [ChartedSpace ComplexTwo X] {k : ℕ}
    (α : SmoothForm X k) (dα : SmoothForm X (k + 1)) : Prop :=
  ∀ (x : X) (v : Fin (k + 1) → ComplexTwo),
    let e := chartAt ComplexTwo x
    let u := e x
    dα.toFun x (fun j => mfderiv 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ComplexTwo) e.symm u (v j)) =
      ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) *
        fderiv ℝ (fun u' => chartPullback α.toFun e u' (j.removeNth v)) u (v j)

/-- A smooth `k`-form `α` is closed (`d α = 0`). -/
def IsClosedForm (X : Type) [TopologicalSpace X] [ChartedSpace ComplexTwo X] {k : ℕ}
    (α : SmoothForm X k) : Prop :=
  ∀ (x : X) (v : Fin (k + 1) → ComplexTwo),
    let e := chartAt ComplexTwo x
    let u := e x
    ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) *
      fderiv ℝ (fun u' => chartPullback α.toFun e u' (j.removeNth v)) u (v j) = 0

/-- Exterior differential relation `df = d f` for a real `C^∞` function `f : X → ℝ`. -/
def IsFuncExtDeriv (X : Type) [TopologicalSpace X] [ChartedSpace ComplexTwo X]
    (f : X → ℝ) (df : SmoothForm X 1) : Prop :=
  ∀ (x : X) (v : ComplexTwo),
    let e := chartAt ComplexTwo x
    let u := e x
    df.toFun x ![mfderiv 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ComplexTwo) e.symm u v] =
      fderiv ℝ (fun u' => f (e.symm u')) u v

/-- Two closed real `2`-forms `α₁, α₂` represent the same de Rham cohomology class in
`H²(X; ℝ)`, i.e. `α₂ - α₁ = d β` for some smooth `1`-form `β`. -/
def SameDeRhamClass (X : Type) [TopologicalSpace X] [ChartedSpace ComplexTwo X]
    (α₁ α₂ : SmoothForm X 2) : Prop :=
  ∃ (β : SmoothForm X 1) (dβ : SmoothForm X 2),
    IsExtDeriv X β dβ ∧ ∀ x : X, α₂.toFun x - α₁.toFun x = dβ.toFun x

/-- Standard exterior (wedge) product `(α ∧ β)(v)` of a `p`-form and a `q`-form with the
`(p! q!)⁻¹` antisymmetrization normalization. -/
noncomputable def wedgeEval {V : Type} [AddCommGroup V] [Module ℝ V] {p q : ℕ}
    (α : V [⋀^Fin p]→ₗ[ℝ] ℝ) (β : V [⋀^Fin q]→ₗ[ℝ] ℝ) (v : Fin (p + q) → V) : ℝ :=
  ((Nat.factorial p * Nat.factorial q : ℕ) : ℝ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin (p + q)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      α (fun i => v (σ (Fin.castAdd q i))) *
      β (fun j => v (σ (Fin.natAdd p j)))

/-- A smooth real `2`-form on a complex surface `X` has Hodge type `(1, 1)` when it is
invariant under the complex structure `J v = i • v` on each tangent space. -/
def IsReal11Form (X : Type) [TopologicalSpace X] [ChartedSpace ComplexTwo X]
    (α : SmoothForm X 2) : Prop :=
  ∀ (x : X) (v w : TangentSpace 𝓘(ℂ, ComplexTwo) x),
    α.toFun x ![Complex.I • v, Complex.I • w] = α.toFun x ![v, w]

/-- A Kähler form on a complex surface `X`: a closed smooth real `(1, 1)`-form `ω` whose
associated symmetric bilinear form `g_ω(v, w) = ω(v, J w)` is positive definite. -/
def IsKahlerForm (X : Type) [TopologicalSpace X] [ChartedSpace ComplexTwo X]
    (ω : SmoothForm X 2) : Prop :=
  IsReal11Form X ω ∧ IsClosedForm X ω ∧
    ∀ (x : X) (v : TangentSpace 𝓘(ℂ, ComplexTwo) x),
      v ≠ 0 → 0 < ω.toFun x ![v, Complex.I • v]

/-- The Riemannian metric `g_ω(v, w) = ω_x(v, i • w)` associated to a Kähler form `ω`. -/
noncomputable def kahlerMetric {X : Type} [TopologicalSpace X] [ChartedSpace ComplexTwo X]
    (ω : SmoothForm X 2) (x : X) (v w : TangentSpace 𝓘(ℂ, ComplexTwo) x) : ℝ :=
  ω.toFun x ![v, Complex.I • w]

/-- A real `g_ω`-orthonormal frame of `T_x X`. -/
def IsMetricONB {X : Type} [TopologicalSpace X] [ChartedSpace ComplexTwo X]
    (ω : SmoothForm X 2) (x : X) (e : Fin 4 → TangentSpace 𝓘(ℂ, ComplexTwo) x) : Prop :=
  ∀ a b : Fin 4, kahlerMetric ω x (e a) (e b) = if a = b then 1 else 0

/-- Pointwise inner product `⟨α, β⟩_{g_ω} = s` on `k`-covectors at `x`. -/
def IsCovectorInner {X : Type} [TopologicalSpace X] [ChartedSpace ComplexTwo X] {k : ℕ}
    (ω : SmoothForm X 2) (x : X)
    (α β : TangentSpace 𝓘(ℂ, ComplexTwo) x [⋀^Fin k]→ₗ[ℝ] ℝ) (s : ℝ) : Prop :=
  (∃ e : Fin 4 → TangentSpace 𝓘(ℂ, ComplexTwo) x, IsMetricONB ω x e) ∧
    ∀ e : Fin 4 → TangentSpace 𝓘(ℂ, ComplexTwo) x, IsMetricONB ω x e →
      ((Nat.factorial k : ℝ)⁻¹ *
        ∑ idx : Fin k → Fin 4, α (e ∘ idx) * β (e ∘ idx)) = s

/-- Riemannian volume form `vol_ω = (1 / 2) ω ∧ ω` of a Kähler surface `(X, ω)`. -/
noncomputable def kahlerVolume {X : Type} [TopologicalSpace X] [ChartedSpace ComplexTwo X]
    (ω : SmoothForm X 2) (x : X) (v : Fin 4 → TangentSpace 𝓘(ℂ, ComplexTwo) x) : ℝ :=
  (1 / 2 : ℝ) * wedgeEval (ω.toFun x) (ω.toFun x) v

/-- Hodge star relation `sβ = ⋆_ω β` on `1`-forms (`α ∧ ⋆_ω β = ⟨α, β⟩_{g_ω} vol_ω`). -/
def IsHodgeStar1 (X : Type) [TopologicalSpace X] [ChartedSpace ComplexTwo X]
    (ω : SmoothForm X 2) (β : SmoothForm X 1) (sβ : SmoothForm X 3) : Prop :=
  ∀ (x : X) (α : TangentSpace 𝓘(ℂ, ComplexTwo) x [⋀^Fin 1]→ₗ[ℝ] ℝ) (s : ℝ),
    IsCovectorInner ω x α (β.toFun x) s →
      ∀ v : Fin 4 → TangentSpace 𝓘(ℂ, ComplexTwo) x,
        wedgeEval α (sβ.toFun x) v = s * kahlerVolume ω x v

/-- Hodge star relation `sβ = ⋆_ω β` on `2`-forms (`α ∧ ⋆_ω β = ⟨α, β⟩_{g_ω} vol_ω`). -/
def IsHodgeStar2 (X : Type) [TopologicalSpace X] [ChartedSpace ComplexTwo X]
    (ω : SmoothForm X 2) (β sβ : SmoothForm X 2) : Prop :=
  ∀ (x : X) (α : TangentSpace 𝓘(ℂ, ComplexTwo) x [⋀^Fin 2]→ₗ[ℝ] ℝ) (s : ℝ),
    IsCovectorInner ω x α (β.toFun x) s →
      ∀ v : Fin 4 → TangentSpace 𝓘(ℂ, ComplexTwo) x,
        wedgeEval α (sβ.toFun x) v = s * kahlerVolume ω x v

/-- A smooth `2`-form `α` lies in the space `ℋ^{1,1}_ω(X)` of `ω`-harmonic real `(1, 1)`-forms
(closed and coclosed of type `(1, 1)`). -/
def IsHarmonic11 (X : Type) [TopologicalSpace X] [ChartedSpace ComplexTwo X]
    (ω α : SmoothForm X 2) : Prop :=
  IsReal11Form X α ∧ IsClosedForm X α ∧
    ∃ sα : SmoothForm X 2, IsHodgeStar2 X ω α sα ∧ IsClosedForm X sα

/-- Hodge Laplacian relation `Δf = Δ_ω f = d*_ω d f` on real `C^∞` functions, characterized by
`(Δ_ω f) vol_ω = -d(⋆_ω (d f))`. -/
def IsHodgeLaplacian (X : Type) [TopologicalSpace X] [ChartedSpace ComplexTwo X]
    (ω : SmoothForm X 2) (f Δf : X → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) f ∧
    ContMDiff 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) Δf ∧
    ∃ (df : SmoothForm X 1) (sdf : SmoothForm X 3) (dsdf : SmoothForm X 4),
      IsFuncExtDeriv X f df ∧ IsHodgeStar1 X ω df sdf ∧ IsExtDeriv X sdf dsdf ∧
        ∀ (x : X) (v : Fin 4 → TangentSpace 𝓘(ℂ, ComplexTwo) x),
          Δf x * kahlerVolume ω x v = -dsdf.toFun x v

/-- Finite pairwise-disjoint measurable partition of a compact complex surface `X` into subsets
of holomorphic chart domains, defining integration of top-degree `4`-forms with the canonical
complex orientation. -/
structure ChartPartition (X : Type) [TopologicalSpace X] [ChartedSpace ComplexTwo X] where
  numParts : ℕ
  center : Fin numParts → X
  part : Fin numParts → Set X
  part_subset : ∀ r, part r ⊆ (chartAt ComplexTwo (center r)).source
  image_measurable : ∀ r, MeasurableSet ((chartAt ComplexTwo (center r)) '' part r)
  pairwise_disjoint : Pairwise (fun r s => Disjoint (part r) (part s))
  iUnion_eq_univ : (⋃ r, part r) = Set.univ

/-- Integral `∫_X η` of a `4`-form `η` over a compact complex surface `X` with respect to the
canonical orientation induced by its holomorphic atlas. -/
noncomputable def integralForm4 (X : Type) [TopologicalSpace X] [ChartedSpace ComplexTwo X]
    (η : ∀ x : X, (Fin 4 → TangentSpace 𝓘(ℂ, ComplexTwo) x) → ℝ) : ℝ :=
  open Classical in
  if h : Nonempty (ChartPartition X) then
    let P := Classical.choice h
    ∑ r : Fin P.numParts,
      ∫ u in (chartAt ComplexTwo (P.center r)) '' P.part r,
        η ((chartAt ComplexTwo (P.center r)).symm u)
          (fun j => mfderiv 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ComplexTwo)
            (chartAt ComplexTwo (P.center r)).symm u (stdRealFrame j))
        ∂stdMeasureComplexTwo
  else 0

/-- An `ℝ`-basis `{α₀ := ω, α₁, …, α_m}` of `ℋ^{1,1}_ω(X)` normalized by
`∫_X α_i ∧ ⋆_ω α_j = δ_{ij} ∫_X ω²`. -/
def IsOrthonormalHarmonic11Basis (X : Type) [TopologicalSpace X] [ChartedSpace ComplexTwo X]
    {m : ℕ} (ω : SmoothForm X 2) (α : Fin (m + 1) → SmoothForm X 2) : Prop :=
  α 0 = ω ∧
    (∀ i : Fin (m + 1), IsHarmonic11 X ω (α i)) ∧
    (∀ c : Fin (m + 1) → ℝ, (∀ x : X, ∑ i, c i • (α i).toFun x = 0) → c = 0) ∧
    (∀ β : SmoothForm X 2, IsHarmonic11 X ω β →
      ∃ c : Fin (m + 1) → ℝ, ∀ x : X, β.toFun x = ∑ i, c i • (α i).toFun x) ∧
    (∀ (i j : Fin (m + 1)) (sαj : SmoothForm X 2),
      IsHodgeStar2 X ω (α j) sαj →
        integralForm4 X (fun x v => wedgeEval ((α i).toFun x) (sαj.toFun x) v) =
          (if i = j then (1 : ℝ) else 0) *
            integralForm4 X (fun x v => wedgeEval (ω.toFun x) (ω.toFun x) v))

/-- Smooth functions `t_{ij} = t_{ji}` (with Hodge Laplacians `Δt_{ij} = Δ_ω t_{ij}`) defined by
`α_i ∧ ⋆_ω α_j = (δ_{ij} + Δ_ω t_{ij}) ω²` and `∫_X t_{ij} ω² = 0`. -/
def IsFormalityPotentials (X : Type) [TopologicalSpace X] [ChartedSpace ComplexTwo X]
    {m : ℕ} (ω : SmoothForm X 2) (α : Fin (m + 1) → SmoothForm X 2)
    (t Δt : Fin (m + 1) → Fin (m + 1) → X → ℝ) : Prop :=
  (∀ i j, t i j = t j i) ∧
    (∀ i j, IsHodgeLaplacian X ω (t i j) (Δt i j)) ∧
    (∀ (i j : Fin (m + 1)) (sαj : SmoothForm X 2),
      IsHodgeStar2 X ω (α j) sαj →
        ∀ (x : X) (v : Fin 4 → TangentSpace 𝓘(ℂ, ComplexTwo) x),
          wedgeEval ((α i).toFun x) (sαj.toFun x) v =
            ((if i = j then (1 : ℝ) else 0) + Δt i j x) *
              wedgeEval (ω.toFun x) (ω.toFun x) v) ∧
    (∀ i j,
      integralForm4 X (fun x v =>
        t i j x * wedgeEval (ω.toFun x) (ω.toFun x) v) = 0)

/-- The geometric-formality constants
`C_{ijkl} := ∫_X (t_{ij} Δ_ω t_{kl} + t_{jk} Δ_ω t_{il} + t_{ki} Δ_ω t_{jl}) ω²`. -/
noncomputable def formalityConst (X : Type) [TopologicalSpace X] [ChartedSpace ComplexTwo X]
    {m : ℕ} (ω : SmoothForm X 2) (t Δt : Fin (m + 1) → Fin (m + 1) → X → ℝ)
    (i j k l : Fin (m + 1)) : ℝ :=
  integralForm4 X (fun x v =>
    (t i j x * Δt k l x + t j k x * Δt i l x + t k i x * Δt j l x) *
      wedgeEval (ω.toFun x) (ω.toFun x) v)

/-- On every compact Kähler surface `X`, do the constants `C_{ijkl}` depend only on the Kähler
class `[ω]` and not on the choice of Kähler representative `ω` in `[ω]`? -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace ComplexTwo X] [IsManifold 𝓘(ℂ, ComplexTwo) (⊤ : ℕ∞) X]
      (m : ℕ) (ω₁ ω₂ : SmoothForm X 2)
      (α₁ α₂ : Fin (m + 1) → SmoothForm X 2)
      (t₁ Δt₁ t₂ Δt₂ : Fin (m + 1) → Fin (m + 1) → X → ℝ),
      IsKahlerForm X ω₁ →
      IsKahlerForm X ω₂ →
      SameDeRhamClass X ω₁ ω₂ →
      IsOrthonormalHarmonic11Basis X ω₁ α₁ →
      IsOrthonormalHarmonic11Basis X ω₂ α₂ →
      (∀ i : Fin (m + 1), SameDeRhamClass X (α₁ i) (α₂ i)) →
      IsFormalityPotentials X ω₁ α₁ t₁ Δt₁ →
      IsFormalityPotentials X ω₂ α₂ t₂ Δt₂ →
      ∀ i j k l : Fin (m + 1),
        formalityConst X ω₁ t₁ Δt₁ i j k l =
          formalityConst X ω₂ t₂ Δt₂ i j k l := by
  sorry

end OMA.S_mo_420598
