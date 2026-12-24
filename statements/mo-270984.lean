import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# MathOverflow 270984: A quantity associated with a Riemannian surface

Source: https://mathoverflow.net/questions/270984

For a Riemannian vector bundle `(E, g)` of rank `n`, the product Riemannian bundle
`(E ⊕ E, g ⊕ g)` has structure group reduced to the diagonal orthogonal subgroup
`D(O(n) ⊕ O(n)) = {A ⊕ A | A ∈ O(n)} ⊂ Sp(2n)`, yielding a fiberwise symplectic form `ω` via a
maximal trivialization atlas of `(E ⊕ E, g ⊕ g)` with transition maps in `D(O(n) ⊕ O(n))`.
Applying this to `E = TM` for a compact oriented smooth Riemannian surface `(M, g)` and letting
`q(M, g) = sup_T |∫_M T*(ω)|` over all smooth isometric bundle embeddings `T : TM → TM ⊕ TM`,
is `q(M, g)` finite, and is it independent of the choice of maximal trivialization atlas with
transition maps in `D(O(2) ⊕ O(2))`?
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_270984

universe u

/-- A smooth `2`-manifold `M` is oriented if every chart transition map in its atlas has strictly
positive Jacobian determinant on its domain. -/
def IsOrientedSurface (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] : Prop :=
  ∀ e₁ ∈ atlas (EuclideanSpace ℝ (Fin 2)) M,
    ∀ e₂ ∈ atlas (EuclideanSpace ℝ (Fin 2)) M,
      ∀ y ∈ (e₁.symm ≫ₕ e₂).source,
        0 < LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) y).toLinearMap

/-- A smooth (`C^∞`) Riemannian metric on a smooth `2`-manifold `M`: a symmetric,
positive-definite bilinear form on each tangent space `TangentSpace (𝓡 2) x` with smooth
components in every atlas chart. -/
structure SmoothRiemannianMetric (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] where
  inner : ∀ x : M, TangentSpace (𝓡 2) x →ₗ[ℝ] TangentSpace (𝓡 2) x →ₗ[ℝ] ℝ
  symm : ∀ (x : M) (v w : TangentSpace (𝓡 2) x), inner x v w = inner x w v
  pos : ∀ (x : M) (v : TangentSpace (𝓡 2) x), v ≠ 0 → 0 < inner x v v
  smooth_in_chart :
    ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 2)) M, ∀ i j : Fin 2,
      ContDiffOn ℝ ∞
        (fun y => inner (e.symm y)
          (mfderiv (𝓡 2) (𝓡 2) e.symm y (EuclideanSpace.single i 1))
          (mfderiv (𝓡 2) (𝓡 2) e.symm y (EuclideanSpace.single j 1)))
        e.target

/-- The product Riemannian inner product `g ⊕ g` on a fiber of `TM ⊕ TM`. -/
noncomputable def prodInner {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (g : SmoothRiemannianMetric M) (x : M)
    (u v : TangentSpace (𝓡 2) x × TangentSpace (𝓡 2) x) : ℝ :=
  g.inner x u.1 v.1 + g.inner x u.2 v.2

/-- The standard Euclidean inner product on the model fiber `ℝ² ⊕ ℝ²`. -/
noncomputable def stdProdInner
    (u v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  @inner ℝ _ _ u.1 v.1 + @inner ℝ _ _ u.2 v.2

/-- The standard symplectic form `ω₀((u₁, u₂), (v₁, v₂)) = ⟨u₁, v₂⟩ - ⟨u₂, v₁⟩` on `ℝ² ⊕ ℝ²`,
which is preserved by `D(O(2) ⊕ O(2)) ⊂ Sp(4)`. -/
noncomputable def stdSymplectic
    (u v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  @inner ℝ _ _ u.1 v.2 - @inner ℝ _ _ u.2 v.1

/-- Membership in the orthogonal group `O(2)` on `EuclideanSpace ℝ (Fin 2)`. -/
def IsOrthogonal2
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ u v : EuclideanSpace ℝ (Fin 2), @inner ℝ _ _ (A u) (A v) = @inner ℝ _ _ u v

/-- Membership in the diagonal orthogonal subgroup
`D(O(2) ⊕ O(2)) = {A ⊕ A | A ∈ O(2)} ⊂ Sp(4)` on `ℝ² ⊕ ℝ²`. -/
def InDiagOrthGroup
    (L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
    IsOrthogonal2 A ∧ ∀ u : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      L u = (A u.1, A u.2)

/-- A smooth local vector-bundle trivialization of `TM ⊕ TM` over an open subset `baseSet ⊆ M`. -/
structure DoubleTangentTriv (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] where
  baseSet : Set M
  isOpen_baseSet : IsOpen baseSet
  toFun : ∀ x : M,
    (TangentSpace (𝓡 2) x × TangentSpace (𝓡 2) x) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
  bijective : ∀ x ∈ baseSet, Function.Bijective (toFun x)
  smooth_fst :
    ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 2)) M, ∀ i : Fin 2,
      ContDiffOn ℝ ∞
        (fun y => toFun (e.symm y)
          (mfderiv (𝓡 2) (𝓡 2) e.symm y (EuclideanSpace.single i 1), 0))
        (e.target ∩ e.symm ⁻¹' baseSet)
  smooth_snd :
    ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 2)) M, ∀ i : Fin 2,
      ContDiffOn ℝ ∞
        (fun y => toFun (e.symm y)
          (0, mfderiv (𝓡 2) (𝓡 2) e.symm y (EuclideanSpace.single i 1)))
        (e.target ∩ e.symm ⁻¹' baseSet)

/-- A local trivialization `ψ` of `TM ⊕ TM` is orthonormal for the product metric `g ⊕ g`. -/
def IsOrthonormalTriv {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (g : SmoothRiemannianMetric M) (ψ : DoubleTangentTriv M) : Prop :=
  ∀ x ∈ ψ.baseSet, ∀ u v : TangentSpace (𝓡 2) x × TangentSpace (𝓡 2) x,
    stdProdInner (ψ.toFun x u) (ψ.toFun x v) = prodInner g x u v

/-- Two local trivializations `ψ₁, ψ₂` have transition map in `D(O(2) ⊕ O(2))` on their
overlap. -/
def AreDiagOrthCompatible {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (ψ₁ ψ₂ : DoubleTangentTriv M) : Prop :=
  ∀ x ∈ ψ₁.baseSet ∩ ψ₂.baseSet,
    ∃ L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      InDiagOrthGroup L ∧
      ∀ u : TangentSpace (𝓡 2) x × TangentSpace (𝓡 2) x,
        ψ₂.toFun x u = L (ψ₁.toFun x u)

/-- A trivialization atlas of the Riemannian bundle `(TM ⊕ TM, g ⊕ g)` reducing its structure
group to `D(O(2) ⊕ O(2))`. -/
def IsDiagOrthAtlas {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (g : SmoothRiemannianMetric M) (𝒜 : Set (DoubleTangentTriv M)) : Prop :=
  (∀ ψ ∈ 𝒜, IsOrthonormalTriv g ψ) ∧
    (∀ x : M, ∃ ψ ∈ 𝒜, x ∈ ψ.baseSet) ∧
    (∀ ψ₁ ∈ 𝒜, ∀ ψ₂ ∈ 𝒜, AreDiagOrthCompatible ψ₁ ψ₂)

/-- A maximal trivialization atlas of `(TM ⊕ TM, g ⊕ g)` with transition maps in
`D(O(2) ⊕ O(2))`. -/
def IsMaximalDiagOrthAtlas {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (g : SmoothRiemannianMetric M) (𝒜 : Set (DoubleTangentTriv M)) : Prop :=
  IsDiagOrthAtlas g 𝒜 ∧
    ∀ 𝒜' : Set (DoubleTangentTriv M), IsDiagOrthAtlas g 𝒜' → 𝒜 ⊆ 𝒜' → 𝒜 = 𝒜'

/-- The fiberwise symplectic form `ω` on `TM ⊕ TM` induced by a `D(O(2) ⊕ O(2))`-atlas `𝒜`
(independent of the chosen chart `ψ ∈ 𝒜` containing `x` since `D(O(2) ⊕ O(2)) ⊂ Sp(4)`). -/
noncomputable def atlasSymplectic {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (𝒜 : Set (DoubleTangentTriv M)) (x : M)
    (u v : TangentSpace (𝓡 2) x × TangentSpace (𝓡 2) x) : ℝ :=
  open Classical in
  if h : ∃ ψ ∈ 𝒜, x ∈ ψ.baseSet then
    stdSymplectic ((Classical.choose h).toFun x u) ((Classical.choose h).toFun x v)
  else 0

/-- A smooth isometric vector-bundle embedding `T : (TM, g) → (TM ⊕ TM, g ⊕ g)`. -/
structure SmoothIsometricEmbedding {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (g : SmoothRiemannianMetric M) where
  toFun : ∀ x : M,
    TangentSpace (𝓡 2) x →ₗ[ℝ] (TangentSpace (𝓡 2) x × TangentSpace (𝓡 2) x)
  isometric : ∀ (x : M) (v w : TangentSpace (𝓡 2) x),
    prodInner g x (toFun x v) (toFun x w) = g.inner x v w
  smooth_in_chart :
    ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 2)) M, ∀ i : Fin 2,
      ContDiffOn ℝ ∞
        (fun y =>
          let w := toFun (e.symm y)
            (mfderiv (𝓡 2) (𝓡 2) e.symm y (EuclideanSpace.single i 1))
          (mfderiv (𝓡 2) (𝓡 2) e (e.symm y) w.1,
           mfderiv (𝓡 2) (𝓡 2) e (e.symm y) w.2))
        e.target

/-- The pullback `2`-form `T*(ω)` on `TM`. -/
noncomputable def pullbackTwoForm {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    {g : SmoothRiemannianMetric M} (𝒜 : Set (DoubleTangentTriv M))
    (T : SmoothIsometricEmbedding g) (x : M)
    (v w : TangentSpace (𝓡 2) x) : ℝ :=
  atlasSymplectic 𝒜 x (T.toFun x v) (T.toFun x w)

/-- A finite smooth partition of unity on `M` subordinate to oriented atlas charts. -/
structure ChartPartitionOfUnity (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] where
  len : ℕ
  chart : Fin len → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))
  chart_mem : ∀ k : Fin len, chart k ∈ atlas (EuclideanSpace ℝ (Fin 2)) M
  weight : Fin len → M → ℝ
  smooth_weight : ∀ k : Fin len, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (weight k)
  nonneg_weight : ∀ (k : Fin len) (x : M), 0 ≤ weight k x
  supp_subset : ∀ k : Fin len, tsupport (weight k) ⊆ (chart k).source
  sum_eq_one : ∀ x : M, ∑ k : Fin len, weight k x = 1

/-- Integral `∫_M η` of a `2`-form `η` computed in a subordinate smooth partition of unity `P`. -/
noncomputable def integrateTwoFormWith {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (P : ChartPartitionOfUnity M)
    (η : ∀ x : M, TangentSpace (𝓡 2) x → TangentSpace (𝓡 2) x → ℝ) : ℝ :=
  ∑ k : Fin P.len,
    ∫ y in (P.chart k).target,
      P.weight k ((P.chart k).symm y) *
        η ((P.chart k).symm y)
          (mfderiv (𝓡 2) (𝓡 2) (P.chart k).symm y (EuclideanSpace.single 0 1))
          (mfderiv (𝓡 2) (𝓡 2) (P.chart k).symm y (EuclideanSpace.single 1 1))

/-- Integral `∫_M η` of a `2`-form `η` over a compact oriented smooth surface `M`. -/
noncomputable def integrateTwoForm (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (η : ∀ x : M, TangentSpace (𝓡 2) x → TangentSpace (𝓡 2) x → ℝ) : ℝ :=
  open Classical in
  if h : Nonempty (ChartPartitionOfUnity M) then
    integrateTwoFormWith (Classical.choice h) η
  else 0

/-- The set `{|∫_M T*(ω)| : T smooth isometric embedding TM → TM ⊕ TM}`. -/
def pullbackIntegralSet {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (g : SmoothRiemannianMetric M) (𝒜 : Set (DoubleTangentTriv M)) : Set ℝ :=
  Set.range fun T : SmoothIsometricEmbedding g =>
    |integrateTwoForm M (pullbackTwoForm 𝒜 T)|

/-- The quantity `q(M, g) = sup_T |∫_M T*(ω)|` associated with `(M, g)` and atlas `𝒜`. -/
noncomputable def surfaceQuantity {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (g : SmoothRiemannianMetric M) (𝒜 : Set (DoubleTangentTriv M)) : ℝ :=
  sSup (pullbackIntegralSet g 𝒜)

/-- For every compact oriented smooth Riemannian surface `(M, g)`, a maximal trivialization
atlas of `(TM ⊕ TM, g ⊕ g)` with transition maps in `D(O(2) ⊕ O(2))` exists, the quantity
`q(M, g) = sup_T |∫_M T*(ω)|` is finite (over a nonempty, bounded-above set of pullback
integrals), and `q(M, g)` is independent of the choice of maximal `D(O(2) ⊕ O(2))`-atlas. -/
theorem main :
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M],
      IsOrientedSurface M →
      ∀ g : SmoothRiemannianMetric M,
        (∃ 𝒜 : Set (DoubleTangentTriv M), IsMaximalDiagOrthAtlas g 𝒜) ∧
        (∀ 𝒜 : Set (DoubleTangentTriv M), IsMaximalDiagOrthAtlas g 𝒜 →
          (pullbackIntegralSet g 𝒜).Nonempty ∧ BddAbove (pullbackIntegralSet g 𝒜)) ∧
        (∀ 𝒜₁ 𝒜₂ : Set (DoubleTangentTriv M),
          IsMaximalDiagOrthAtlas g 𝒜₁ → IsMaximalDiagOrthAtlas g 𝒜₂ →
          surfaceQuantity g 𝒜₁ = surfaceQuantity g 𝒜₂) := by
  sorry

end OMA.S_mo_270984
