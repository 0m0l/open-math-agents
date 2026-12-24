import Mathlib

/-!
MathOverflow 412964
Source: https://mathoverflow.net/questions/412964/extension-of-holomorphic-line-bundles
Credit: @asieke

`X` is a compact Riemann surface of genus at least one, `E` a simple holomorphic vector bundle of
rank two with a smooth hermitian metric `K`, and `S`, `Q` are holomorphic line bundles.
A nowhere vanishing holomorphic `j : S → E` with quotient `g : E → Q` has the
second fundamental form `β* = (g ⊗ id) ∘ ∂_E ∘ j`, with `∂_E` the `(1,0)`-part of the Chern
connection of `K`.  The question: is `[j] ↦ [β*]` injective on projective classes?
-/

open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace OMA.S_mo_412964

section Defs

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- `σ` is a holomorphic section over the set `U` of the bundle `V` with model fibre `F`. -/
def HolSectionOn (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (V : X → Type)
    [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
    (U : Set X) (σ : ∀ x, V x) : Prop :=
  ContMDiffOn 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) ω (fun x => TotalSpace.mk' F x (σ x)) U

/-- A fibrewise linear map is a holomorphic bundle map when it sends holomorphic sections over
open sets to holomorphic sections. -/
def IsHolHom (F₁ F₂ : Type) [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] {V₁ V₂ : X → Type}
    [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁]
    [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)] [FiberBundle F₂ V₂]
    [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℂ (V₁ x)]
    [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℂ (V₂ x)]
    (f : ∀ x, V₁ x →ₗ[ℂ] V₂ x) : Prop :=
  ∀ U : Set X, IsOpen U → ∀ σ : (∀ x, V₁ x),
    HolSectionOn F₁ V₁ U σ → HolSectionOn F₂ V₂ U (fun x => f x (σ x))

/-- The bundle is simple: its only holomorphic endomorphisms are the constant scalars. -/
def IsSimpleBundle (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (V : X → Type)
    [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] : Prop :=
  ∀ T : (∀ x, V x →ₗ[ℂ] V x), IsHolHom F F T → ∃ c : ℂ, ∀ x v, T x v = c • v

/-- A smooth hermitian metric, conjugate linear in the first variable. Smoothness (for the
underlying real surface) is tested on local holomorphic sections, which include local frames. -/
structure HermitianMetric (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (V : X → Type)
    [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] where
  /-- the hermitian form on each fibre -/
  form : ∀ x, V x →ₗ⋆[ℂ] V x →ₗ[ℂ] ℂ
  conj_symm : ∀ x v w, starRingEnd ℂ (form x v w) = form x w v
  pos : ∀ x v, v ≠ 0 → 0 < (form x v v).re
  smooth : ∀ U : Set X, IsOpen U → ∀ σ τ : (∀ x, V x), HolSectionOn F V U σ →
    HolSectionOn F V U τ →
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun x => form x (σ x) (τ x)) U

/-- The real differential of a complex valued function on `X`. -/
noncomputable def realDiff (f : X → ℂ) (x : X) : ℂ →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x

/-- The `(1,0)`-part `∂f` of the differential, `∂f(v) = (df(v) - i df(iv)) / 2`.
The tangent space at `x` is identified with `ℂ` by Mathlib's preferred chart. -/
noncomputable def del (f : X → ℂ) (x : X) (v : TangentSpace 𝓘(ℂ) x) : ℂ :=
  let w : ℂ := v
  (realDiff f x w - Complex.I * realDiff f x (Complex.I * w)) / 2

/-- `D` is the value at `x` of `∂_E σ`, where `∂_E` is the `(1,0)`-part of the Chern connection
of `K` and `σ` is a section holomorphic near `x`. As the Chern connection is metric and its
`(0,1)`-part kills holomorphic sections, `∂_E σ` is characterised by
`∂ K(τ, σ) = K(τ, ∂_E σ)` for all holomorphic sections `τ` near `x`. -/
def IsChernPartial {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {V : X → Type}
    [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] (K : HermitianMetric F V)
    (σ : ∀ x, V x) (x : X) (D : TangentSpace 𝓘(ℂ) x →ₗ[ℂ] V x) : Prop :=
  ∀ (U : Set X) (τ : ∀ x, V x), IsOpen U → x ∈ U → HolSectionOn F V U τ →
    ∀ v, del (fun y => K.form y (τ y) (σ y)) x v = K.form x (τ x) (D v)

/-- `0 → S → E → Q → 0` is a short exact sequence of holomorphic bundles, with maps `j`, `g`;
in particular `j` is a nowhere vanishing section of `Hom(S, E)`. -/
structure IsExtension {S E Q : X → Type}
    [TopologicalSpace (TotalSpace ℂ S)] [∀ x, TopologicalSpace (S x)] [FiberBundle ℂ S]
    [∀ x, AddCommGroup (S x)] [∀ x, Module ℂ (S x)]
    [TopologicalSpace (TotalSpace (ℂ × ℂ) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (ℂ × ℂ) E] [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace ℂ Q)] [∀ x, TopologicalSpace (Q x)] [FiberBundle ℂ Q]
    [∀ x, AddCommGroup (Q x)] [∀ x, Module ℂ (Q x)]
    (j : ∀ x, S x →ₗ[ℂ] E x) (g : ∀ x, E x →ₗ[ℂ] Q x) : Prop where
  hol_j : IsHolHom ℂ (ℂ × ℂ) j
  hol_g : IsHolHom (ℂ × ℂ) ℂ g
  inj : ∀ x, Function.Injective (j x)
  surj : ∀ x, Function.Surjective (g x)
  exact : ∀ x, LinearMap.range (j x) = LinearMap.ker (g x)

/-- `β` is the second fundamental form `β* = (g ⊗ id) ∘ ∂_E ∘ j`, a `(1,0)`-form with values in
`Hom(S, Q)`: for every local holomorphic section `s` of `S`, `β(v)(s) = g (∂_E (j s) (v))`. -/
def IsSecondFundamentalForm {S E Q : X → Type}
    [TopologicalSpace (TotalSpace ℂ S)] [∀ x, TopologicalSpace (S x)] [FiberBundle ℂ S]
    [∀ x, AddCommGroup (S x)] [∀ x, Module ℂ (S x)]
    [TopologicalSpace (TotalSpace (ℂ × ℂ) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (ℂ × ℂ) E] [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, AddCommGroup (Q x)] [∀ x, Module ℂ (Q x)]
    (K : HermitianMetric (ℂ × ℂ) E) (j : ∀ x, S x →ₗ[ℂ] E x) (g : ∀ x, E x →ₗ[ℂ] Q x)
    (β : ∀ x, TangentSpace 𝓘(ℂ) x →ₗ[ℂ] S x →ₗ[ℂ] Q x) : Prop :=
  ∀ (x : X) (U : Set X) (s : ∀ x, S x), IsOpen U → x ∈ U → HolSectionOn ℂ S U s →
    ∃ D : TangentSpace 𝓘(ℂ) x →ₗ[ℂ] E x,
      IsChernPartial K (fun y => j y (s y)) x D ∧ ∀ v, β x v (s x) = g x (D v)

end Defs

/-- Injectivity of `[j] ↦ [β*]`: over every compact connected Riemann surface of positive genus
(equivalently, not simply connected), for every simple rank two `E` with hermitian metric `K`,
and all line bundles `S`, `Q`, proportional second fundamental forms force proportional maps. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X], ¬ SimplyConnectedSpace X →
    ∀ (S E Q : X → Type)
      [TopologicalSpace (TotalSpace ℂ S)] [∀ x, TopologicalSpace (S x)]
      [∀ x, AddCommGroup (S x)] [∀ x, Module ℂ (S x)] [FiberBundle ℂ S] [VectorBundle ℂ ℂ S]
      [ContMDiffVectorBundle ω ℂ S 𝓘(ℂ)]
      [TopologicalSpace (TotalSpace (ℂ × ℂ) E)] [∀ x, TopologicalSpace (E x)]
      [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [FiberBundle (ℂ × ℂ) E]
      [VectorBundle ℂ (ℂ × ℂ) E] [ContMDiffVectorBundle ω (ℂ × ℂ) E 𝓘(ℂ)]
      [TopologicalSpace (TotalSpace ℂ Q)] [∀ x, TopologicalSpace (Q x)]
      [∀ x, AddCommGroup (Q x)] [∀ x, Module ℂ (Q x)] [FiberBundle ℂ Q] [VectorBundle ℂ ℂ Q]
      [ContMDiffVectorBundle ω ℂ Q 𝓘(ℂ)],
      IsSimpleBundle (ℂ × ℂ) E →
    ∀ (K : HermitianMetric (ℂ × ℂ) E)
      (j₁ j₂ : ∀ x, S x →ₗ[ℂ] E x) (g₁ g₂ : ∀ x, E x →ₗ[ℂ] Q x)
      (β₁ β₂ : ∀ x, TangentSpace 𝓘(ℂ) x →ₗ[ℂ] S x →ₗ[ℂ] Q x),
      IsExtension j₁ g₁ → IsExtension j₂ g₂ →
      IsSecondFundamentalForm K j₁ g₁ β₁ → IsSecondFundamentalForm K j₂ g₂ β₂ →
      (∃ c : ℂ, c ≠ 0 ∧ ∀ x v s, β₁ x v s = c • β₂ x v s) →
      ∃ c : ℂ, c ≠ 0 ∧ ∀ x s, j₁ x s = c • j₂ x s := by
  sorry

end OMA.S_mo_412964
