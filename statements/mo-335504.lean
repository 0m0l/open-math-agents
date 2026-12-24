import Mathlib

/-!
MathOverflow 335504
Source: https://mathoverflow.net/questions/335504/volume-form-on-unit-normal-bundle-via-moving-frames
Credit: @asieke

Setting.  `M` is an embedded smooth `m`-dimensional submanifold of `ℝ^(m+n)`, given by its inclusion
`f : M → ℝ^(m+n)` (a smooth immersion which is a topological embedding), with the induced metric, so
that the tangent space of `M` at `p` is the range of `df_p` and the normal space is its orthogonal
complement.  The unit sphere of the normal space only makes sense for `n ≥ 1`; we write `n = k + 1`,
so that the form in question has degree `n - 1 = k`.

Question.  Is `ω^{m+n}_{m+1} ∧ ⋯ ∧ ω^{m+n}_{m+n-1} = dσ`, where `dσ` is a differential form of degree
`n - 1` on the unit normal bundle `B₁` whose restriction to each fiber is the volume element of the
fiber?  The left side is a form on the set `B` of all adapted orthonormal frames, and `B` is mapped to
`B₁` by `φ₁`, so the identity means `ω^{m+n}_{m+1} ∧ ⋯ ∧ ω^{m+n}_{m+n-1} = φ₁^* dσ` on `B`.  As in the
source, nothing is assumed about orientations: not for `M`, not for its normal bundle, and `B`
contains the adapted frames of both orientations.

Sign conventions.  `ω̃^i_j = ⟨e_i, de_j⟩`, that is `de_j = ∑ i, ω̃^i_j e_i`: the upper index is the
coefficient, the lower index the vector which is differentiated.  On `B` one has `ω^i_j = -ω^j_i`, so
the opposite index convention multiplies the wedge product by the constant `(-1)^(n-1)`, which can be
absorbed in `dσ` and does not affect the question.
-/

open scoped Manifold ContDiff InnerProductSpace
open Module

namespace OMA.S_mo_335504

/-! ### Forms on manifolds and on subsets of manifolds -/

section Forms

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ V H) {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ V' H') {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N']

/-- Fields of alternating `r`-forms on the tangent spaces of `N` (no regularity imposed). -/
abbrev FormField (N : Type*) [TopologicalSpace N] [ChartedSpace H N] (r : ℕ) :=
  ∀ x : N, (TangentSpace I x) [⋀^Fin r]→ₗ[ℝ] ℝ

/-- The pullback `φ^* α` of a field of forms:
`(φ^* α)_x (X₁, …, X_r) = α_{φ x} (dφ X₁, …, dφ X_r)`. -/
noncomputable def pullback {r : ℕ} (φ : N → N') (α : FormField I' N' r) : FormField I N r :=
  fun x => (α (φ x)).compLinearMap (mfderiv I I' φ x).toLinearMap

/-- `X` is a tangent vector at `x` to the subset (submanifold) `S` of `N`: it is the velocity at
time `0` of a smooth curve of `N` which stays in `S` and passes through `x` at time `0`. -/
def IsTangentTo (S : Set N) (x : N) (X : TangentSpace I x) : Prop :=
  ∃ γ : ℝ → N, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ (∀ t, γ t ∈ S) ∧
    tangentMap 𝓘(ℝ, ℝ) I γ ⟨0, (1 : ℝ)⟩ = ⟨x, X⟩

/-- A field of forms restricts to a smooth differential form on the submanifold `S`: its pullback
under every smooth map from a Euclidean space into `S` (in particular under every local
parametrization of `S`) has smooth coefficients. -/
def IsSmoothFormOn {r : ℕ} (S : Set N) (α : FormField I N r) : Prop :=
  ∀ (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → N), ContMDiff (𝓡 d) I ∞ g → (∀ x, g x ∈ S) →
    ∀ w : Fin r → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) => pullback (𝓡 d) I g α x w)

/-- The wedge product `α₁ ∧ ⋯ ∧ α_r` of linear forms:
`(α₁ ∧ ⋯ ∧ α_r) (X₁, …, X_r) = det (α_i (X_j))`. -/
noncomputable def wedge {W : Type*} [AddCommGroup W] [Module ℝ W] {r : ℕ}
    (α : Fin r → W →ₗ[ℝ] ℝ) : W [⋀^Fin r]→ₗ[ℝ] ℝ :=
  (Matrix.detRowAlternating (n := Fin r) (R := ℝ)).compLinearMap (LinearMap.pi α)

end Forms

/-! ### The orthonormal frame bundle of Euclidean space and its connection forms -/

/-- Euclidean space `ℝ^N`. -/
abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The vector space containing the frame bundle of `ℝ^N`: a base point and `N` vectors. -/
abbrev PreFrame (N : ℕ) := Euc N × (Fin N → Euc N)

/-- The orthonormal frame bundle `F ℝ^N`: pairs `(x, (e₁, …, e_N))` with `e` orthonormal. -/
def frameBundle (N : ℕ) : Set (PreFrame N) := {z | Orthonormal ℝ z.2}

/-- The connection form `ω̃^i_j` at the frame `z = (x, e)`: the coefficient of `e_i` in the
expansion `de_j = ∑ i, ω̃^i_j e_i`, that is `ω̃^i_j = ⟨e_i, de_j⟩` as `e` is orthonormal. -/
noncomputable def connForm {N : ℕ} (i j : Fin N) (z : PreFrame N) : PreFrame N →ₗ[ℝ] ℝ :=
  (innerₛₗ ℝ (z.2 i)) ∘ₗ (LinearMap.proj j) ∘ₗ (LinearMap.snd ℝ (Euc N) (Fin N → Euc N))

/-! ### The submanifold, its unit normal bundle and its adapted frames -/

section Submanifold

variable {m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc m) M]
  (f : M → Euc (m + (k + 1)))

/-- The tangent space of the submanifold at `p`, as a subspace of `ℝ^(m+n)`. -/
noncomputable def tangentPlane (p : M) : Submodule ℝ (Euc (m + (k + 1))) :=
  LinearMap.range (mfderiv (𝓡 m) 𝓘(ℝ, Euc (m + (k + 1))) f p).toLinearMap

/-- The normal space `N_p M`. -/
noncomputable def normalPlane (p : M) : Submodule ℝ (Euc (m + (k + 1))) := (tangentPlane f p)ᗮ

/-- The unit normal bundle `B₁`. -/
def unitNormalBundle : Set (M × Euc (m + (k + 1))) :=
  {q | q.2 ∈ normalPlane f q.1 ∧ ‖q.2‖ = 1}

/-- The set `B ⊆ M × F ℝ^(m+n)` of adapted frames: `(p, (x, e))` with `x` the position of `p`,
`e₁, …, e_m` tangent to `M` and `e_{m+1}, …, e_{m+n}` normal to `M` at `p`.  There is no condition
on the orientation of the frame. -/
def adaptedFrames : Set (M × PreFrame (m + (k + 1))) :=
  {b | b.2 ∈ frameBundle (m + (k + 1)) ∧ b.2.1 = f b.1 ∧
    (∀ i : Fin m, b.2.2 (Fin.castAdd (k + 1) i) ∈ tangentPlane f b.1) ∧
    ∀ j : Fin (k + 1), b.2.2 (Fin.natAdd m j) ∈ normalPlane f b.1}

/-- The projection `φ₁ (p, e₁, …, e_{m+n}) = (p, e_{m+n})`. -/
def phi₁ (b : M × PreFrame (m + (k + 1))) : M × Euc (m + (k + 1)) :=
  (b.1, b.2.2 (Fin.natAdd m (Fin.last k)))

/-- The model with corners of `M × ℝ^(m+n)`, in which `B₁` lies. -/
noncomputable abbrev modelB₁ (m k : ℕ) := (𝓡 m).prod 𝓘(ℝ, Euc (m + (k + 1)))

/-- The model with corners of `M × (frames)`, in which `B` lies. -/
noncomputable abbrev modelB (m k : ℕ) := (𝓡 m).prod 𝓘(ℝ, PreFrame (m + (k + 1)))

/-- The form `ω^i_j`: the pullback of `ω̃^i_j` under the projection
`M × F ℝ^(m+n) → F ℝ^(m+n)`. -/
noncomputable def omega (i j : Fin (m + (k + 1))) (b : M × PreFrame (m + (k + 1))) :
    TangentSpace (modelB m k) b →ₗ[ℝ] ℝ :=
  (connForm i j b.2) ∘ₗ
    (mfderiv (modelB m k) 𝓘(ℝ, PreFrame (m + (k + 1)))
      (Prod.snd : M × PreFrame (m + (k + 1)) → PreFrame (m + (k + 1))) b).toLinearMap

/-- The form `ω^{m+n}_{m+1} ∧ ⋯ ∧ ω^{m+n}_{m+n-1}` of degree `n - 1 = k`. -/
noncomputable def omegaWedge : FormField (modelB m k) (M × PreFrame (m + (k + 1))) k :=
  fun b => wedge fun j : Fin k =>
    omega (Fin.natAdd m (Fin.last k)) (Fin.natAdd m j.castSucc) b

/-- The restriction of `σ` to every fiber of `B₁` is the volume element of the fiber.  The fiber
over `p` is the unit sphere `S` of the Euclidean space `N_p M`, included by `v ↦ (p, v)`, and `T_v S`
is the orthogonal complement of `v` in `N_p M`.  So `(u₁, …, u_k)` is an orthonormal basis of `T_v S`
exactly when `(v, u₁, …, u_k)` is an orthonormal basis `b` of `N_p M`.

The volume element of `S` as a form depends on an orientation of `S`, and the source does not choose
one.  A form of degree `k` on the `k`-dimensional Euclidean space `T_v S` is the volume form of one of
the two orientations if and only if it takes the values `±1` on orthonormal bases.  This is what is
required here.  It is the weakest reading: it holds for the volume form of any orientation. -/
def RestrictsToFiberVolume (σ : FormField (modelB₁ m k) (M × Euc (m + (k + 1))) k) : Prop :=
  ∀ (p : M) (b : OrthonormalBasis (Fin (k + 1)) ℝ (normalPlane f p)),
    |pullback 𝓘(ℝ, Euc (m + (k + 1))) (modelB₁ m k) (fun v => (p, v)) σ
      (b 0 : Euc (m + (k + 1))) (fun i : Fin k => (b i.succ : Euc (m + (k + 1))))| = 1

end Submanifold

/-- **Is `ω^{m+n}_{m+1} ∧ ⋯ ∧ ω^{m+n}_{m+n-1} = dσ`?**

The claim of the source, for all dimensions `m`, all codimensions `n = k + 1 ≥ 1` and every embedded
submanifold `M` of `ℝ^(m+n)`: there is a form `σ = dσ` of degree `n - 1` on the unit normal bundle
`B₁` such that

* `σ` is a smooth differential form on `B₁`;
* the restriction of `σ` to each fiber of `B₁` is the volume element of the fiber;
* `ω^{m+n}_{m+1} ∧ ⋯ ∧ ω^{m+n}_{m+n-1} = φ₁^* σ` on `B`, at every adapted orthonormal frame and for
  all tangent vectors of `B`. -/
theorem main : ∀ (m k : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc m) M]
    [IsManifold (𝓡 m) ∞ M] (f : M → Euc (m + (k + 1))),
    ContMDiff (𝓡 m) 𝓘(ℝ, Euc (m + (k + 1))) ∞ f →
    (∀ p, Function.Injective (mfderiv (𝓡 m) 𝓘(ℝ, Euc (m + (k + 1))) f p)) →
    Topology.IsEmbedding f →
    ∃ σ : FormField (modelB₁ m k) (M × Euc (m + (k + 1))) k,
      IsSmoothFormOn (modelB₁ m k) (unitNormalBundle f) σ ∧
      RestrictsToFiberVolume f σ ∧
      ∀ b ∈ adaptedFrames f, ∀ X : Fin k → TangentSpace (modelB m k) b,
        (∀ i, IsTangentTo (modelB m k) (adaptedFrames f) b (X i)) →
        omegaWedge b X = pullback (modelB m k) (modelB₁ m k) phi₁ σ b X := by
  sorry

end OMA.S_mo_335504
