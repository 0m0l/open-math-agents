import Mathlib

/-!
# Parabolic regularity (hypoellipticity) for generalized Laplacians on vector bundles

Source: https://mathoverflow.net/questions/384617/hypoellipticity-or-parabolic-regularity-for-vector-bundles
Author: Alex M. (CC BY-SA 4.0)

Question: Let `E → M` be a finite-rank Hermitian vector bundle over a smooth Riemannian manifold
`(M, g)` (not necessarily compact), and let `H : Γ^∞(E) → Γ^∞(E)` be a generalized Laplacian with
smooth coefficients (with the parabolic heat-equation sign `∂_t u = H u`). If `u` is an `L²_loc`
section of the pullback bundle over `(0, ∞) × M` satisfying `(∂_t - H) u = 0` in the
distributional sense, must `u` agree almost everywhere with a smooth section on `(0, ∞) × M`?

Conventions:
* `(M, g)` is modeled as a connected, Hausdorff, second-countable smooth `n`-manifold (`1 ≤ n`,
  not necessarily compact) with smooth Riemannian bundle structure and compatible metric
  `IsRiemannianManifold (𝓡 n) M`; volume measure is `μH[n]`.
* `E` is modeled as a smooth finite-rank complex Hermitian vector bundle `V` with fiber
  `Fib r = EuclideanSpace ℂ (Fin r)` (`1 ≤ r`) and smooth Hermitian inner product `h`
  (`ℂ`-linear in slot 1, conjugate-linear in slot 2).
* By Berline–Getzler–Vergne (Prop. 2.5), every generalized Laplacian with heat-equation sign
  (principal symbol `-‖ξ‖_g² · Id`) takes the form `H = Δ^∇ + A₀` for a smooth linear connection
  `∇` (not required to be metric-compatible) and a smooth zero-order bundle endomorphism `A₀`,
  where `Δ^∇ s p = ∑ i, (∇_{E_i} (∇_{E_i} s) - ∇_{∇^LC_{E_i} E_i} s)` in any local smooth
  `g`-orthonormal frame `E_0, ..., E_{n-1}`.
* `Hstar` denotes the smooth formal adjoint of `H` with respect to `h` and `μH[n]` on compactly
  supported smooth sections.
* Distributional `(∂_t - H) u = 0` is tested against smooth compactly supported sections `φ` on
  `(0, ∞) × M`: `∫ ⟨u(t, p), (-∂_t φ(t, p) - H^*(φ t)(p))⟩ d(t, p) = 0`.
* The theorem body stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_mo_384617

open Bundle Filter Manifold MeasureTheory
open scoped BigOperators Bundle ContDiff Manifold RealInnerProductSpace Topology

/-- Euclidean `n`-space modeling `M`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Complex model fiber `ℂ^r` of the Hermitian vector bundle `E`. -/
abbrev Fib (r : ℕ) := EuclideanSpace ℂ (Fin r)

/-- Smooth vector field `X : ∀ p, T_p M`. -/
def IsSmoothVF (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) (∞ : WithTop ℕ∞) M] (X : ∀ p : M, TangentSpace (𝓡 n) p) : Prop :=
  ContMDiff (𝓡 n) (𝓡 n).tangent (∞ : WithTop ℕ∞)
    (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 n) M))

/-- Smooth section of `V`. -/
def IsSmoothSec (n r : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (V : M → Type) [TopologicalSpace (TotalSpace (Fib r) V)] [∀ p, AddCommGroup (V p)]
    [∀ p, Module ℂ (V p)] [∀ p, TopologicalSpace (V p)] [FiberBundle (Fib r) V]
    (s : ∀ p : M, V p) : Prop :=
  ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Fib r)) (∞ : WithTop ℕ∞)
    (fun p => (⟨p, s p⟩ : TotalSpace (Fib r) V))

/-- Smooth time-dependent section `φ : ℝ → ∀ p, V p` on `(0, ∞) × M`. -/
def IsSmoothTimeSec (n r : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (V : M → Type) [TopologicalSpace (TotalSpace (Fib r) V)] [∀ p, AddCommGroup (V p)]
    [∀ p, Module ℂ (V p)] [∀ p, TopologicalSpace (V p)] [FiberBundle (Fib r) V]
    (φ : ℝ → ∀ p : M, V p) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, Fib r)) (∞ : WithTop ℕ∞)
    (fun z : ℝ × M => (⟨z.2, φ z.1 z.2⟩ : TotalSpace (Fib r) V))
    (Set.Ioi (0 : ℝ) ×ˢ Set.univ)

/-- Smooth Hermitian inner product on `V` (`ℂ`-linear in slot 1, conjugate-linear in slot 2). -/
def IsSmoothHermitian (n r : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (V : M → Type) [TopologicalSpace (TotalSpace (Fib r) V)] [∀ p, AddCommGroup (V p)]
    [∀ p, Module ℂ (V p)] [∀ p, TopologicalSpace (V p)] [FiberBundle (Fib r) V]
    (h : ∀ p : M, V p →ₗ[ℂ] V p →ₗ⋆[ℂ] ℂ) : Prop :=
  (∀ p (u v : V p), starRingEnd ℂ (h p u v) = h p v u) ∧
  (∀ p (u : V p), 0 ≤ (h p u u).re) ∧
  (∀ p (u : V p), (h p u u).re = 0 → u = 0) ∧
  (∀ s₁ s₂ : ∀ p : M, V p, IsSmoothSec n r M V s₁ → IsSmoothSec n r M V s₂ →
    ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) (∞ : WithTop ℕ∞) (fun p => h p (s₁ p) (s₂ p)))

/-- Norm induced by the Hermitian inner product `h`. -/
noncomputable def hnorm {M : Type} {V : M → Type} [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
    (h : ∀ p : M, V p →ₗ[ℂ] V p →ₗ⋆[ℂ] ℂ) (p : M) (u : V p) : ℝ :=
  Real.sqrt (h p u u).re

/-- Levi-Civita connection of the Riemannian metric on `M`. -/
def IsLeviCivita (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) (∞ : WithTop ℕ∞) M] [RiemannianBundle (fun p : M => TangentSpace (𝓡 n) p)]
    (lc : ∀ p : M, TangentSpace (𝓡 n) p → (∀ q : M, TangentSpace (𝓡 n) q) →
      TangentSpace (𝓡 n) p) : Prop :=
  (∀ p v₁ v₂ Y, lc p (v₁ + v₂) Y = lc p v₁ Y + lc p v₂ Y) ∧
  (∀ p (a : ℝ) v Y, lc p (a • v) Y = a • lc p v Y) ∧
  (∀ p v Y₁ Y₂, IsSmoothVF n M Y₁ → IsSmoothVF n M Y₂ →
    lc p v (fun q => Y₁ q + Y₂ q) = lc p v Y₁ + lc p v Y₂) ∧
  (∀ p v (f : M → ℝ) Y, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞) f → IsSmoothVF n M Y →
    lc p v (fun q => f q • Y q) =
      (id (α := ℝ) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p v)) • Y p + f p • lc p v Y) ∧
  (∀ X Y, IsSmoothVF n M X → IsSmoothVF n M Y → IsSmoothVF n M (fun p => lc p (X p) Y)) ∧
  (∀ p v Y Z, IsSmoothVF n M Y → IsSmoothVF n M Z →
    id (α := ℝ) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun q => inner ℝ (Y q) (Z q)) p v) =
      inner ℝ (lc p v Y) (Z p) + inner ℝ (Y p) (lc p v Z)) ∧
  (∀ X Y, IsSmoothVF n M X → IsSmoothVF n M Y →
    ∀ (f : M → ℝ), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞) f → ∀ p : M,
      id (α := ℝ) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p (lc p (X p) Y - lc p (Y p) X)) =
      id (α := ℝ) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ)
        (fun q => id (α := ℝ) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f q (Y q))) p (X p)) -
      id (α := ℝ) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ)
        (fun q => id (α := ℝ) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f q (X q))) p (Y p)))

/-- Generalized Laplacian `H = Δ^∇ + A₀` with heat-equation sign (principal symbol `-‖ξ‖_g² Id`)
and smooth formal adjoint `Hstar` on compactly supported smooth sections. -/
def IsGeneralizedLaplacian (n r : ℕ) (M : Type) [MetricSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) (∞ : WithTop ℕ∞) M] [RiemannianBundle (fun p : M => TangentSpace (𝓡 n) p)]
    [MeasurableSpace M] [BorelSpace M]
    (lc : ∀ p : M, TangentSpace (𝓡 n) p → (∀ q : M, TangentSpace (𝓡 n) q) →
      TangentSpace (𝓡 n) p)
    (V : M → Type) [TopologicalSpace (TotalSpace (Fib r) V)] [∀ p, AddCommGroup (V p)]
    [∀ p, Module ℂ (V p)] [∀ p, TopologicalSpace (V p)] [FiberBundle (Fib r) V]
    (h : ∀ p : M, V p →ₗ[ℂ] V p →ₗ⋆[ℂ] ℂ)
    (H Hstar : (∀ p : M, V p) → (∀ p : M, V p)) : Prop :=
  ∃ (cov : ∀ p : M, TangentSpace (𝓡 n) p → (∀ q : M, V q) → V p)
    (A0 : ∀ p : M, V p →ₗ[ℂ] V p),
    (∀ p v₁ v₂ s, cov p (v₁ + v₂) s = cov p v₁ s + cov p v₂ s) ∧
    (∀ p (a : ℝ) v s, cov p (a • v) s = (a : ℂ) • cov p v s) ∧
    (∀ p v s₁ s₂, IsSmoothSec n r M V s₁ → IsSmoothSec n r M V s₂ →
      cov p v (fun q => s₁ q + s₂ q) = cov p v s₁ + cov p v s₂) ∧
    (∀ p v (f : M → ℂ) s, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) (∞ : WithTop ℕ∞) f → IsSmoothSec n r M V s →
      cov p v (fun q => f q • s q) =
        (id (α := ℂ) (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) f p v)) • s p + f p • cov p v s) ∧
    (∀ X s, IsSmoothVF n M X → IsSmoothSec n r M V s →
      IsSmoothSec n r M V (fun p => cov p (X p) s)) ∧
    (∀ s, IsSmoothSec n r M V s → IsSmoothSec n r M V (fun p => A0 p (s p))) ∧
    (∀ (p : M) (U : Set M) (E : Fin n → ∀ q : M, TangentSpace (𝓡 n) q),
      IsOpen U → p ∈ U →
      (∀ i, IsSmoothVF n M (E i)) →
      (∀ q ∈ U, ∀ i j : Fin n, inner ℝ (E i q) (E j q) = if i = j then (1 : ℝ) else 0) →
      ∀ s, IsSmoothSec n r M V s →
        H s p =
          (∑ i : Fin n,
            (cov p (E i p) (fun q => cov q (E i q) s) - cov p (lc p (E i p) (E i)) s)) +
          A0 p (s p)) ∧
    (∀ s, IsSmoothSec n r M V s → IsSmoothSec n r M V (Hstar s)) ∧
    (∀ s₁ s₂ : ∀ p : M, V p,
      IsSmoothSec n r M V s₁ → IsSmoothSec n r M V s₂ →
      IsCompact (closure {p : M | s₁ p ≠ 0}) →
      IsCompact (closure {p : M | s₂ p ≠ 0}) →
      ∫ p, h p (H s₁ p) (s₂ p) ∂(Measure.hausdorffMeasure (n : ℝ)) =
      ∫ p, h p (s₁ p) (Hstar s₂ p) ∂(Measure.hausdorffMeasure (n : ℝ)))

/-- Time derivative of a time-dependent section in local trivialization coordinates. -/
noncomputable def dtSec (r : ℕ) {M : Type} {V : M → Type}
    [TopologicalSpace M] [TopologicalSpace (TotalSpace (Fib r) V)]
    [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
    [∀ p, TopologicalSpace (V p)] [FiberBundle (Fib r) V] [VectorBundle ℂ (Fib r) V]
    (φ : ℝ → ∀ p : M, V p) (t : ℝ) (p : M) : V p :=
  (trivializationAt (Fib r) V p).symmL ℂ p
    (deriv (fun s : ℝ => (trivializationAt (Fib r) V p ⟨p, φ s p⟩).2) t)

theorem main :
    ∀ (n : ℕ) (M : Type) [MetricSpace M] [ConnectedSpace M] [SecondCountableTopology M]
      [MeasurableSpace M] [BorelSpace M]
      [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) (∞ : WithTop ℕ∞) M]
      [RiemannianBundle (fun p : M => TangentSpace (𝓡 n) p)]
      [IsContMDiffRiemannianBundle (𝓡 n) (∞ : WithTop ℕ∞) (Euc n)
        (fun p : M => TangentSpace (𝓡 n) p)]
      [IsRiemannianManifold (𝓡 n) M]
      (r : ℕ) (V : M → Type) [TopologicalSpace (TotalSpace (Fib r) V)]
      [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)] [∀ p, TopologicalSpace (V p)]
      [FiberBundle (Fib r) V] [VectorBundle ℂ (Fib r) V] [VectorBundle ℝ (Fib r) V]
      [ContMDiffVectorBundle (∞ : WithTop ℕ∞) (Fib r) V (𝓡 n)]
      (h : ∀ p : M, V p →ₗ[ℂ] V p →ₗ⋆[ℂ] ℂ)
      (lc : ∀ p : M, TangentSpace (𝓡 n) p → (∀ q : M, TangentSpace (𝓡 n) q) →
        TangentSpace (𝓡 n) p)
      (H Hstar : (∀ p : M, V p) → (∀ p : M, V p))
      (u : ℝ → ∀ p : M, V p),
      1 ≤ n →
      1 ≤ r →
      IsSmoothHermitian n r M V h →
      IsLeviCivita n M lc →
      IsGeneralizedLaplacian n r M lc V h H Hstar →
      -- `u` is locally `L²` on `(0, ∞) × M`
      (∀ (a b : ℝ) (K : Set M), 0 < a → a < b → IsCompact K →
        IntegrableOn (fun z : ℝ × M => (hnorm h z.2 (u z.1 z.2)) ^ 2)
          (Set.Icc a b ×ˢ K) (volume.prod (Measure.hausdorffMeasure (n : ℝ)))) →
      -- `(∂_t - H) u = 0` in the sense of distributions on `(0, ∞) × M`
      (∀ φ : ℝ → ∀ p : M, V p,
        IsSmoothTimeSec n r M V φ →
        IsCompact (closure {z : ℝ × M | φ z.1 z.2 ≠ 0}) →
        closure {z : ℝ × M | φ z.1 z.2 ≠ 0} ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ →
        ∫ z : ℝ × M,
          h z.2 (u z.1 z.2) (- dtSec r φ z.1 z.2 - Hstar (φ z.1) z.2)
          ∂(volume.prod (Measure.hausdorffMeasure (n : ℝ))) = 0) →
      ∃ u_reg : ℝ → ∀ p : M, V p,
        IsSmoothTimeSec n r M V u_reg ∧
        (∀ᵐ z ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (Measure.hausdorffMeasure (n : ℝ))),
          u_reg z.1 z.2 = u z.1 z.2) := by
  sorry

end OMA.S_mo_384617
