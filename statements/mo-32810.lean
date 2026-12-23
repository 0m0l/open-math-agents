import Mathlib

/-!
# Are the eigenvalues of the Laplacian of a generic Kähler metric simple?

Source: https://mathoverflow.net/questions/32810
Asked by Joel Fine (2010-07-21). Credit: @chenyangsu.

Mathematical statement:
Given a compact connected complex manifold `M` with a fixed Kähler class `[ω₀]`,
is it true that for a generic (comeagre / residual) smooth Kähler metric in `[ω₀]`,
the scalar Laplace-Beltrami operator acting on functions has simple eigenvalues
(every eigenspace has dimension at most 1)?

Formalization notes:
- A compact connected complex `m`-manifold is modeled on `EuclideanSpace ℂ (Fin m)`
  with `[T2Space M] [CompactSpace M] [ConnectedSpace M]` and holomorphic atlas
  `[IsManifold 𝓘(ℂ, ComplexModel m) ∞ M]`. Connectedness is standard and required
  so that the 0-eigenspace (locally constant functions) is 1-dimensional rather than
  having dimension equal to the number of connected components.
- A smooth Kähler metric `g₀` is represented at each point `p : M` (in the preferred
  holomorphic chart `chartAt (ComplexModel m) p`) by a symmetric positive-definite
  `J`-invariant real bilinear form `g₀.inner p`, whose pullback `metricInChart` to
  every chart `e ∈ atlas (ComplexModel m) M` is smooth (`ContDiffOn ℝ ∞`) and whose
  fundamental 2-form `ω(u, v) = g(i • u, v)` is closed (`dω = 0` in every chart).
- By the `∂∂̄`-lemma on a compact Kähler manifold, smooth Kähler metrics in the fixed
  Kähler class `[ω₀]` are parametrized (up to additive constants on the potential,
  which preserves comeagreness) by the open convex cone `KahlerPotential g₀` of smooth
  real functions `φ ∈ C^∞(M, ℝ)` such that `g₀ + L_φ > 0`, where `L_φ` is the real
  symmetric `J`-invariant Levi form corresponding to `i ∂∂̄ φ`.
- `C^∞(M, ℝ)` is endowed with its standard Fréchet `C^∞` topology (`smoothFrechetTopology`),
  the initial topology of uniform convergence of all iterated derivatives of every order
  on all compact subsets of chart targets, and `KahlerPotential g₀` carries the subspace
  topology. Genericity is membership in the `residual` filter of Mathlib (complement of
  a meagre set).
- On a Kähler manifold, the Riemannian Laplace-Beltrami operator on smooth real functions
  agrees identically in every holomorphic chart with `Δ_g f = -tr_g(L_f) = -2 ∑ g^{j k̄} ∂_j ∂_{k̄} f`
  (all first-order Christoffel terms cancel by `dω = 0`), computed directly as
  `-((bilinearMatrix (g p))⁻¹ * bilinearMatrix (leviFormAt f p)).trace`.
- By elliptic regularity and reality of `Δ_g`, simplicity of eigenvalues on `L^2(M, ℂ)` is
  equivalent to every real eigenspace in `C^∞(M, ℝ)` having dimension at most 1.
-/

namespace OMA.S_mo_32810

open Manifold
open scoped ContDiff Manifold Topology

/-- The complex Euclidean model space `ℂ^m`. -/
abbrev ComplexModel (m : ℕ) := EuclideanSpace ℂ (Fin m)

/-- Multiplication by `i` on `ℂ^m`, viewed as an `ℝ`-linear map. -/
noncomputable def JMap (m : ℕ) : ComplexModel m →L[ℝ] ComplexModel m :=
  ((Complex.I : ℂ) • ContinuousLinearMap.id ℂ (ComplexModel m)).restrictScalars ℝ

/-- Pullback of a continuous `ℝ`-bilinear form `B` along a continuous `ℝ`-linear map `L`:
`(bilinearPullback B L) u v = B (L u) (L v)`. -/
noncomputable def bilinearPullback {m : ℕ}
    (B : ComplexModel m →L[ℝ] ComplexModel m →L[ℝ] ℝ)
    (L : ComplexModel m →L[ℝ] ComplexModel m) :
    ComplexModel m →L[ℝ] ComplexModel m →L[ℝ] ℝ :=
  ((B.comp L).flip.comp L).flip

/-- The standard `ℝ`-basis of `ℂ^m`, with `Sum.inl i ↦ e_i` and `Sum.inr i ↦ i • e_i`. -/
noncomputable def realBasisVec (m : ℕ) : Fin m ⊕ Fin m → ComplexModel m
  | Sum.inl i => EuclideanSpace.single i (1 : ℂ)
  | Sum.inr i => EuclideanSpace.single i Complex.I

/-- The `2m × 2m` real matrix of an `ℝ`-bilinear form on `ℂ^m` in the standard real basis. -/
noncomputable def bilinearMatrix {m : ℕ}
    (B : ComplexModel m →L[ℝ] ComplexModel m →L[ℝ] ℝ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.of fun a b ↦ B (realBasisVec m a) (realBasisVec m b)

/-- Trace of a bilinear form `B` with respect to a positive-definite symmetric bilinear form `g`,
computed as `tr(G⁻¹ B)` in the standard real basis of `ℂ^m`. -/
noncomputable def metricTrace {m : ℕ}
    (g B : ComplexModel m →L[ℝ] ComplexModel m →L[ℝ] ℝ) : ℝ :=
  ((bilinearMatrix g)⁻¹ * bilinearMatrix B).trace

/-- The real symmetric `J`-invariant Levi form of `ψ : ℂ^m → ℝ` at `z`,
`L_ψ(z)(u, v) = (1/2) (D²ψ(z)(u, v) + D²ψ(z)(i • u, i • v))`,
corresponding to the `(1, 1)`-form `i ∂∂̄ ψ`. -/
noncomputable def leviFormLocal {m : ℕ} (ψ : ComplexModel m → ℝ) (z : ComplexModel m) :
    ComplexModel m →L[ℝ] ComplexModel m →L[ℝ] ℝ :=
  let H := fderiv ℝ (fderiv ℝ ψ) z
  (1 / 2 : ℝ) • (H + bilinearPullback H (JMap m))

section ManifoldDefs

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (ComplexModel m) M]

/-- Coordinate expression of a pointwise bilinear form `g` in a chart `e`, pulled back from the
preferred chart `chartAt (ComplexModel m) (e.symm z)`. -/
noncomputable def metricInChart
    (g : M → ComplexModel m →L[ℝ] ComplexModel m →L[ℝ] ℝ)
    (e : OpenPartialHomeomorph M (ComplexModel m)) (z : ComplexModel m) :
    ComplexModel m →L[ℝ] ComplexModel m →L[ℝ] ℝ :=
  bilinearPullback (g (e.symm z))
    (fderiv ℝ (chartAt (ComplexModel m) (e.symm z) ∘ e.symm) z)

/-- Coordinate expression of the associated fundamental 2-form `ω(u, v) = g(i • u, v)`
in a chart `e`. -/
noncomputable def kahlerFormInChart
    (g : M → ComplexModel m →L[ℝ] ComplexModel m →L[ℝ] ℝ)
    (e : OpenPartialHomeomorph M (ComplexModel m)) (z : ComplexModel m) :
    ComplexModel m →L[ℝ] ComplexModel m →L[ℝ] ℝ :=
  (metricInChart g e z).comp (JMap m)

/-- A smooth Kähler metric on a complex manifold `M`, represented at each `p : M` by a
symmetric positive-definite `J`-invariant bilinear form in the preferred chart at `p`
whose chart expressions are smooth and whose fundamental 2-form is closed. -/
structure KahlerMetric (m : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (ComplexModel m) M] where
  inner : M → ComplexModel m →L[ℝ] ComplexModel m →L[ℝ] ℝ
  symm : ∀ (p : M) (u v : ComplexModel m), inner p u v = inner p v u
  pos : ∀ (p : M) (u : ComplexModel m), u ≠ 0 → 0 < inner p u u
  jInvariant : ∀ (p : M) (u v : ComplexModel m),
    inner p (JMap m u) (JMap m v) = inner p u v
  smooth : ∀ e ∈ atlas (ComplexModel m) M,
    ContDiffOn ℝ ∞ (metricInChart inner e) e.target
  closed : ∀ e ∈ atlas (ComplexModel m) M, ∀ z ∈ e.target,
    ∀ u v w : ComplexModel m,
      fderiv ℝ (kahlerFormInChart inner e) z u v w +
      fderiv ℝ (kahlerFormInChart inner e) z v w u +
      fderiv ℝ (kahlerFormInChart inner e) z w u v = 0

/-- The Levi form of a real-valued function `φ : M → ℝ` at `p : M`, evaluated in the preferred
chart at `p`. -/
noncomputable def leviFormAt (φ : M → ℝ) (p : M) :
    ComplexModel m →L[ℝ] ComplexModel m →L[ℝ] ℝ :=
  leviFormLocal (φ ∘ (chartAt (ComplexModel m) p).symm) (chartAt (ComplexModel m) p p)

/-- Smooth real-valued functions `C^∞(M, ℝ)` on `M`. -/
abbrev SmoothRealFun (m : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (ComplexModel m) M] :=
  C^∞⟮𝓘(ℝ, ComplexModel m), M; ℝ⟯

/-- The Fréchet `C^∞` topology on `C^∞(M, ℝ)`: uniform convergence of all iterated derivatives
of every order `k : ℕ` on every compact subset `K ⊆ e.target` of every chart `e` in the atlas. -/
noncomputable abbrev smoothFrechetTopology (m : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (ComplexModel m) M] :
    TopologicalSpace (SmoothRealFun m M) :=
  ⨅ (e : atlas (ComplexModel m) M) (k : ℕ),
    TopologicalSpace.induced
      (fun f : SmoothRealFun m M ↦
        UniformOnFun.ofFun {K : Set (ComplexModel m) | IsCompact K ∧ K ⊆ e.1.target}
          (iteratedFDeriv ℝ k ((f : M → ℝ) ∘ e.1.symm)))
      inferInstance

/-- The bilinear tensor `g_φ = g₀ + L_φ` associated to a smooth potential `φ`, corresponding
to the Kähler form `ω_φ = ω₀ + i ∂∂̄ φ`. -/
noncomputable def perturbedMetric (g₀ : KahlerMetric m M) (φ : SmoothRealFun m M) (p : M) :
    ComplexModel m →L[ℝ] ComplexModel m →L[ℝ] ℝ :=
  g₀.inner p + leviFormAt (φ : M → ℝ) p

/-- A smooth potential `φ : C^∞(M, ℝ)` is admissible for the Kähler class of `g₀` if
`g₀ + L_φ` is everywhere positive definite. -/
def IsKahlerPotential (g₀ : KahlerMetric m M) (φ : SmoothRealFun m M) : Prop :=
  ∀ (p : M) (u : ComplexModel m), u ≠ 0 → 0 < perturbedMetric g₀ φ p u u

/-- The open convex cone of Kähler potentials representing the Kähler class of `g₀`. -/
abbrev KahlerPotential (g₀ : KahlerMetric m M) :=
  {φ : SmoothRealFun m M // IsKahlerPotential g₀ φ}

/-- The subspace Fréchet `C^∞` topology on the space of Kähler potentials. -/
noncomputable abbrev kahlerPotentialTopology (g₀ : KahlerMetric m M) :
    TopologicalSpace (KahlerPotential g₀) :=
  TopologicalSpace.induced Subtype.val (smoothFrechetTopology m M)

/-- The scalar Kähler Laplace-Beltrami operator `Δ_g f = -tr_g(L_f)` acting on `C^∞(M, ℝ)`. -/
noncomputable def kahlerLaplacian
    (g : M → ComplexModel m →L[ℝ] ComplexModel m →L[ℝ] ℝ)
    (f : SmoothRealFun m M) (p : M) : ℝ :=
  -metricTrace (g p) (leviFormAt (f : M → ℝ) p)

/-- All eigenvalues of `Δ_g` on smooth real functions are simple: every eigenspace has
dimension at most `1`. -/
def HasSimpleLaplacianSpectrum
    (g : M → ComplexModel m →L[ℝ] ComplexModel m →L[ℝ] ℝ) : Prop :=
  ∀ (lam : ℝ) (f h : SmoothRealFun m M),
    (∀ p : M, kahlerLaplacian g f p = lam * f p) →
    (∀ p : M, kahlerLaplacian g h p = lam * h p) →
    (∃ p : M, f p ≠ 0) →
    ∃ c : ℝ, ∀ p : M, h p = c * f p

end ManifoldDefs

/--
Given a compact connected complex manifold `M` with a fixed Kähler metric `g₀` (fixing a
Kähler class `[ω₀]`), the set of Kähler potentials `φ` in the open Fréchet `C^∞` cone
`{φ ∈ C^∞(M, ℝ) | ω₀ + i ∂∂̄ φ > 0}` whose Kähler metric has simple Laplacian eigenvalues
is comeagre (belongs to the `residual` filter).

Source: https://mathoverflow.net/questions/32810 (Joel Fine).
-/
theorem main :
    ∀ (m : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M] [ChartedSpace (ComplexModel m) M]
      [IsManifold 𝓘(ℂ, ComplexModel m) ∞ M]
      (g₀ : KahlerMetric m M),
      {φ : KahlerPotential g₀ |
        HasSimpleLaplacianSpectrum (perturbedMetric g₀ φ.1)} ∈
        @residual (KahlerPotential g₀) (kahlerPotentialTopology g₀) := by
  sorry

end OMA.S_mo_32810
