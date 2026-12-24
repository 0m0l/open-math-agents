import Mathlib

/-!
MathOverflow 261883
Source: https://mathoverflow.net/questions/261883/topology-of-a-convergent-sequence-of-stable-maps-on-a-symplectic-manifold
Credit: @asieke
-/

namespace OMA.S_mo_261883

open Filter Set Metric Bundle
open scoped Topology Manifold ContDiff ENNReal

noncomputable section

section Target

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The `2`-form `Ω`, read in the chart centred at `x₀`. -/
def formInChart (Ω : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (x₀ : M) (y u v : E) : ℝ :=
  Ω ((extChartAt 𝓘(ℝ, E) x₀).symm y)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y u)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y v)

/-- `Ω` is a symplectic form: smooth, alternating, nondegenerate and closed
(`dΩ = 0`, written in every chart by the usual cyclic formula). -/
structure IsSymplectic
    (Ω : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) : Prop where
  smooth : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x (Ω x))
  alternating : ∀ x v, Ω x v v = 0
  nondegenerate : ∀ x v, (∀ w, Ω x v w = 0) → v = 0
  closed : ∀ x₀ : M, ∀ y ∈ (extChartAt 𝓘(ℝ, E) x₀).target, ∀ u v w : E,
    fderiv ℝ (fun y' ↦ formInChart Ω x₀ y' v w) y u
      + fderiv ℝ (fun y' ↦ formInChart Ω x₀ y' w u) y v
      + fderiv ℝ (fun y' ↦ formInChart Ω x₀ y' u v) y w = 0

/-- `J` is a smooth almost complex structure. -/
structure IsAlmostComplex
    (J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop where
  smooth : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) x (J x))
  sq : ∀ x v, J x (J x v) = -v

/-- `J` is compatible with `Ω`: it preserves `Ω` and `Ω (v, J v) > 0` for `v ≠ 0`. -/
structure IsCompatible
    (Ω : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop where
  invariant : ∀ x v w, Ω x (J x v) (J x w) = Ω x v w
  tame : ∀ x v, v ≠ 0 → 0 < Ω x v (J x v)

/-- The Riemannian distance of a smooth Riemannian metric `g` (infimum of lengths of paths). -/
def gDist (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (x y : M) : ℝ≥0∞ :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  Manifold.riemannianEDist 𝓘(ℝ, E) x y

/-- The open `ε`-ball centred at `p` for the Riemannian distance of `g`. -/
def gBall (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (p : M) (ε : ℝ) : Set M :=
  {x | gDist g p x < ENNReal.ofReal ε}

/-- `f : S → M` is a smooth `J`-holomorphic map from a Riemann surface: in every holomorphic
coordinate, `f` is smooth and `df (i v) = J (df v)`. -/
def IsJHolomorphic (J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (f : S → M) : Prop :=
  ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun ζ ↦ f (e.symm ζ)) e.target ∧
    ∀ ζ ∈ e.target, ∀ v : ℂ,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ ↦ f (e.symm ζ)) ζ (Complex.I * v : ℂ) =
        J (f (e.symm ζ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ ↦ f (e.symm ζ)) ζ v)

end Target

section Nodal

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type*}

/-- The two preimages `a n`, `b n` of the node `n` are glued together. -/
def NodeRel (a b : ι → S) (x y : S) : Prop := ∃ n, x = a n ∧ y = b n

/-- The nodal curve with normalization `S`, obtained by gluing `a n` to `b n` for every `n`.
The nodal curve may be connected although its normalization `S` is not. -/
abbrev NodalCurve (a b : ι → S) : Type _ := Quot (NodeRel a b)

/-- `x` is one of the two preimages of a node. -/
def IsNodal (a b : ι → S) (x : S) : Prop := ∃ n, x = a n ∨ x = b n

/-- Stability of a map from a nodal curve: only finitely many automorphisms. -/
def IsStable {M : Type*} (a b : ι → S) (f : S → M) : Prop :=
  {φ : S ≃ₜ S | ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω φ ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω φ.symm ∧
    (∀ x y, NodeRel a b x y → NodeRel a b (φ x) (φ y) ∨ NodeRel a b (φ y) (φ x)) ∧
    ∀ x, f (φ x) = f x}.Finite

/-- The open unit disc of a local coordinate `e`. -/
def unitDisc (e : OpenPartialHomeomorph S ℂ) : Set S := e.source ∩ e ⁻¹' ball 0 1

/-- `z n` and `w n` are holomorphic coordinates centred at the two preimages of the node `n`,
defined on pairwise disjoint unit discs. -/
structure IsNodeCoordinates (a b : ι → S) (z w : ι → OpenPartialHomeomorph S ℂ) : Prop where
  z_mem : ∀ n, z n ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S
  w_mem : ∀ n, w n ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S
  z_center : ∀ n, a n ∈ (z n).source ∧ z n (a n) = 0
  w_center : ∀ n, b n ∈ (w n).source ∧ w n (b n) = 0
  z_target : ∀ n, closedBall 0 1 ⊆ (z n).target
  w_target : ∀ n, closedBall 0 1 ⊆ (w n).target
  disjoint_zz : ∀ m n, m ≠ n → Disjoint (unitDisc (z m)) (unitDisc (z n))
  disjoint_ww : ∀ m n, m ≠ n → Disjoint (unitDisc (w m)) (unitDisc (w n))
  disjoint_zw : ∀ m n, Disjoint (unitDisc (z m)) (unitDisc (w n))

/-- `S` with the closed discs `|z n| ≤ |t n|`, `|w n| ≤ |t n|` removed. -/
def plumbingRegion (z w : ι → OpenPartialHomeomorph S ℂ) (t : ι → ℂ) : Set S :=
  {x | ∀ n, (x ∈ unitDisc (z n) → ‖t n‖ < ‖z n x‖) ∧ (x ∈ unitDisc (w n) → ‖t n‖ < ‖w n x‖)}

/-- `ψ` presents the smooth surface `X` as the plumbing of the nodal curve with nonzero
parameters `t n`: `X` is obtained from the region above by the gluing `z w = t` on the necks. -/
structure IsPlumbing {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (z w : ι → OpenPartialHomeomorph S ℂ) (t : ι → ℂ) (ψ : S → X) : Prop where
  param : ∀ n, t n ≠ 0 ∧ ‖t n‖ < 1
  localDiffeo : IsLocalDiffeomorphOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ (plumbingRegion z w t)
  surj : ψ '' plumbingRegion z w t = univ
  glue : ∀ x ∈ plumbingRegion z w t, ∀ y ∈ plumbingRegion z w t, (ψ x = ψ y ↔ x = y ∨ ∃ n,
    (x ∈ unitDisc (z n) ∧ y ∈ unitDisc (w n) ∧ z n x * w n y = t n) ∨
    (x ∈ unitDisc (w n) ∧ y ∈ unitDisc (z n) ∧ w n x * z n y = t n))

/-- The neck of size `δ` at the node `n`: the points of the plumbing annulus `z w = t n` with
`|z| < δ` and `|w| < δ`, in the coordinate `z`. -/
def neck (z w : ι → OpenPartialHomeomorph S ℂ) (t : ι → ℂ) (δ : ℝ) (n : ι) : Set S :=
  {x | x ∈ plumbingRegion z w t ∧ x ∈ unitDisc (z n) ∧ ‖z n x‖ < δ ∧ ‖t n‖ / ‖z n x‖ < δ}

/-- Convergence of all derivatives, uniformly near `ζ`. -/
def SmoothConvAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ℕ → ℂ → V) (F₀ : ℂ → V) (ζ : ℂ) : Prop :=
  ∀ k : ℕ, Tendsto (fun q : ℕ × ℂ ↦ iteratedFDeriv ℝ k (F q.1) q.2) (atTop ×ˢ 𝓝 ζ)
    (𝓝 (iteratedFDeriv ℝ k F₀ ζ))

/-- The complex structure of `X` pulled back by a map `h : ℂ → X`, as a field of real
endomorphisms of `ℂ`. -/
def pullbackComplexStructure {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (h : ℂ → X)
    (ζ : ℂ) : ℂ →L[ℝ] ℂ :=
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h ζ
  A.inverse ∘L (Complex.I • ContinuousLinearMap.id ℝ ℂ) ∘L A

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Gromov (stable) convergence of maps `fν ν : C ν → M` with smooth domains to a map `f` from the
nodal curve `(S, a, b)`.  For large `ν`, `C ν` is a plumbing of the nodal curve with parameters
tending to `0`; away from the nodes the complex structures and the maps converge in `C^∞_loc`; and
the diameters of the images of the necks tend to `0`. -/
def GromovConverges
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (C : ℕ → Type*) [∀ ν, TopologicalSpace (C ν)] [∀ ν, ChartedSpace ℂ (C ν)]
    (fν : ∀ ν, C ν → M) (a b : ι → S) (f : S → M) : Prop :=
  ∃ (z w : ι → OpenPartialHomeomorph S ℂ) (t : ℕ → ι → ℂ) (ψ : ∀ ν, S → C ν),
    IsNodeCoordinates a b z w ∧
    (∀ n, Tendsto (fun ν ↦ t ν n) atTop (𝓝 0)) ∧
    (∀ᶠ ν in atTop, IsPlumbing z w (t ν) (ψ ν)) ∧
    -- the complex structures converge in `C^∞_loc` away from the nodes
    (∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ ζ ∈ e.target, ¬ IsNodal a b (e.symm ζ) →
      SmoothConvAt (fun ν ↦ pullbackComplexStructure (fun ξ ↦ ψ ν (e.symm ξ)))
        (fun _ ↦ Complex.I • ContinuousLinearMap.id ℝ ℂ) ζ) ∧
    -- the maps converge in `C^∞_loc` away from the nodes
    (∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ ζ ∈ e.target, ¬ IsNodal a b (e.symm ζ) →
      Tendsto (fun q : ℕ × ℂ ↦ fν q.1 (ψ q.1 (e.symm q.2))) (atTop ×ˢ 𝓝 ζ) (𝓝 (f (e.symm ζ))) ∧
      ∀ y₀ : M, f (e.symm ζ) ∈ (extChartAt 𝓘(ℝ, E) y₀).source →
        SmoothConvAt (fun ν ξ ↦ extChartAt 𝓘(ℝ, E) y₀ (fν ν (ψ ν (e.symm ξ))))
          (fun ξ ↦ extChartAt 𝓘(ℝ, E) y₀ (f (e.symm ξ))) ζ) ∧
    -- the diameters of the images of the necks tend to `0`
    (∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ ν in atTop, ∀ n,
      ∀ x ∈ neck z w (t ν) δ n, ∀ y ∈ neck z w (t ν) δ n,
        gDist g (fν ν (ψ ν x)) (fν ν (ψ ν y)) < η)

end Nodal

/-- Affirmative answer to the question, for connected closed Riemann surfaces `C ν` and a connected
nodal curve `NodalCurve a b`. The normalization `S` of the nodal curve need not be connected. -/
theorem main : ∀
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    -- the compact symplectic manifold, the almost complex structure and the metric
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M]
    (Ω : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (hΩ : IsSymplectic Ω)
    (J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hJ : IsAlmostComplex J) (hΩJ : IsCompatible Ω J)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (hg : ∀ x v w, g.inner x v w = Ω x v (J x w))
    -- the injective `J`-holomorphic curves, defined on connected closed Riemann surfaces
    (C : ℕ → Type*) [∀ ν, TopologicalSpace (C ν)] [∀ ν, ChartedSpace ℂ (C ν)]
    [∀ ν, IsManifold 𝓘(ℂ) ω (C ν)] [∀ ν, CompactSpace (C ν)] [∀ ν, T2Space (C ν)]
    [∀ ν, ConnectedSpace (C ν)]
    (fν : ∀ ν, C ν → M) (hfν : ∀ ν, IsJHolomorphic J (fν ν))
    (hfν_inj : ∀ ν, Function.Injective (fν ν))
    -- the limit: an injective stable map from a connected nodal curve with normalization `S`
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [CompactSpace S] [T2Space S]
    {ι : Type*} [Finite ι] (a b : ι → S) (hab : Function.Injective (Sum.elim a b))
    [ConnectedSpace (NodalCurve a b)]
    (f : S → M) (hf : IsJHolomorphic J f) (hf_node : ∀ x y, NodeRel a b x y → f x = f y)
    (hf_stable : IsStable a b f)
    (hf_inj : Function.Injective (Quot.lift f hf_node : NodalCurve a b → M))
    (hconv : GromovConverges g C fν a b f)
    -- the point
    (p : M) (hp : p ∈ range (Quot.lift f hf_node : NodalCurve a b → M)),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∃ ν₀ : ℕ, ∀ ν > ν₀,
      ((∃ x : S, ¬ IsNodal a b x ∧ f x = p) →
        ContractibleSpace ↥(gBall g p ε ∩ range (fν ν))) ∧
      ((∃ n, f (a n) = p) →
        Nonempty (ContinuousMap.HomotopyEquiv ↥(gBall g p ε ∩ range (fν ν)) Circle)) := by
  sorry

end

end OMA.S_mo_261883
