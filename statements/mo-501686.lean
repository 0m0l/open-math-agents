import Mathlib

/-!
# Green function of the Dirac operator on a spinor bundle

Source: https://mathoverflow.net/questions/501686/green-function-of-the-dirac-operator-on-spinor-bundle
Author: benny (CC BY-SA 4.0)

Question: Let `(Mⁿ, g)` be a closed Riemannian manifold (`n ≥ 1`), let `S → M` be a spinor (more
generally, Hermitian Dirac) bundle with Dirac operator `D`, and let `a ∈ ℂ`. Suppose
`G_a : (M × M) \ Δ → S ⊠ S*` is a Green function for `D - a`, i.e. a smooth section off the
diagonal `Δ` that is locally integrable on `M × M`, belongs to `L²(M \ B_r(q))` for every `q ∈ M`
and `r > 0`, and satisfies `(D_p - a) G_a(p, q) = δ_q Id_{S_q}` in the sense of distributions:
  `∫_M ⟨G_a(p, q) ψ₀, (D - ā) φ(p)⟩ dμ(p) = ⟨ψ₀, φ(q)⟩`
for all `q ∈ M`, `ψ₀ ∈ S_q`, and smooth sections `φ` of `S`. Does there exist `C, δ > 0` such that
  `‖G_a(p, q) ψ‖_{S_p} ≤ C · d(p, q)^{1 - n} · ‖ψ‖_{S_q}`
for all `(p, q) ∈ (M × M) \ Δ` with `d(p, q) < δ` and all `ψ ∈ S_q`?

Conventions:
* `(M, g)` is modeled as a compact, connected, Hausdorff, second-countable smooth `n`-manifold
  (`1 ≤ n`) with a smooth Riemannian bundle structure and compatible metric satisfying
  `IsRiemannianManifold (𝓡 n) M` (`edist = riemannianEDist`). The Riemannian volume measure is
  modeled by `μH[n]` (`MeasureTheory.Measure.hausdorffMeasure n`).
* `S` is modeled as a smooth finite-rank complex Hermitian vector bundle `V` over `M` with model
  fiber `Fib r = EuclideanSpace ℂ (Fin r)` (`1 ≤ r`) and a smooth Hermitian inner product `h`
  (`ℂ`-linear in the first slot, conjugate-linear in the second, positive definite).
* A Dirac structure consists of a metric-compatible covariant derivative `cov`, a smooth
  skew-adjoint Clifford multiplication `c` satisfying `c(v)² = -‖v‖_g² · Id`, and the formally
  self-adjoint Dirac operator `D s p = ∑ i, c p (e i) (cov p (e i) s)` computed in any
  `g_p`-orthonormal basis `e` of `T_p M`. (This covers every spinor bundle on a closed spin
  manifold, as well as general Dirac bundles.)
* Because `M` is compact, compactly supported smooth sections coincide with smooth sections.
* The exponent uses integer power `(dist p q) ^ (1 - (n : ℤ))` to avoid natural-number
  truncation.
* The theorem body stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_mo_501686

open Bundle Filter Manifold MeasureTheory
open scoped BigOperators Bundle ContDiff Manifold RealInnerProductSpace Topology

/-- Euclidean `n`-space modeling `M`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Complex model fiber `ℂ^r` of the Hermitian vector bundle. -/
abbrev Fib (r : ℕ) := EuclideanSpace ℂ (Fin r)

/-- `s` is a smooth (`C^∞`) section of the bundle `V`. -/
def IsSmoothSec (n r : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (V : M → Type) [TopologicalSpace (TotalSpace (Fib r) V)] [∀ p, AddCommGroup (V p)]
    [∀ p, Module ℂ (V p)] [∀ p, TopologicalSpace (V p)] [FiberBundle (Fib r) V]
    (s : ∀ p : M, V p) : Prop :=
  ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Fib r)) (∞ : WithTop ℕ∞)
    (fun p => (⟨p, s p⟩ : TotalSpace (Fib r) V))

/-- Smooth Hermitian inner product on `V` (`ℂ`-linear in slot 1, conjugate-linear in slot 2). -/
def IsSmoothHermitian (n r : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (V : M → Type) [TopologicalSpace (TotalSpace (Fib r) V)] [∀ p, AddCommGroup (V p)]
    [∀ p, Module ℂ (V p)] [∀ p, TopologicalSpace (V p)] [FiberBundle (Fib r) V]
    (h : ∀ p : M, V p →ₗ[ℂ] V p →ₗ⋆[ℂ] ℂ) : Prop :=
  (∀ p (u v : V p), starRingEnd ℂ (h p u v) = h p v u) ∧
  (∀ p (u : V p), 0 ≤ (h p u u).re) ∧
  (∀ p (u : V p), (h p u u).re = 0 → u = 0) ∧
  (∀ s₁ s₂ : ∀ p : M, V p,
    IsSmoothSec n r M V s₁ → IsSmoothSec n r M V s₂ →
    ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) (∞ : WithTop ℕ∞) (fun p => h p (s₁ p) (s₂ p)))

/-- Norm of a fiber vector `u ∈ V p` induced by the Hermitian inner product `h`. -/
noncomputable def hnorm {M : Type} {V : M → Type}
    [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
    (h : ∀ p : M, V p →ₗ[ℂ] V p →ₗ⋆[ℂ] ℂ) (p : M) (u : V p) : ℝ :=
  Real.sqrt (h p u u).re

/-- A metric-compatible covariant derivative on `V` together with a skew-adjoint Clifford
multiplication and its formally self-adjoint Dirac operator `D`. -/
def IsDiracOperator (n r : ℕ) (M : Type) [MetricSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) (∞ : WithTop ℕ∞) M] [RiemannianBundle (fun p : M => TangentSpace (𝓡 n) p)]
    [MeasurableSpace M] [BorelSpace M]
    (V : M → Type) [TopologicalSpace (TotalSpace (Fib r) V)] [∀ p, AddCommGroup (V p)]
    [∀ p, Module ℂ (V p)] [∀ p, TopologicalSpace (V p)] [FiberBundle (Fib r) V]
    (h : ∀ p : M, V p →ₗ[ℂ] V p →ₗ⋆[ℂ] ℂ)
    (cov : ∀ p : M, TangentSpace (𝓡 n) p → (∀ q : M, V q) → V p)
    (c : ∀ p : M, TangentSpace (𝓡 n) p →ₗ[ℝ] (V p →ₗ[ℂ] V p))
    (D : (∀ p : M, V p) → (∀ p : M, V p)) : Prop :=
  -- `cov` is ℝ-linear in the tangent direction
  (∀ p (v₁ v₂ : TangentSpace (𝓡 n) p) s,
    cov p (v₁ + v₂) s = cov p v₁ s + cov p v₂ s) ∧
  (∀ p (t : ℝ) (v : TangentSpace (𝓡 n) p) s,
    cov p (t • v) s = (t : ℂ) • cov p v s) ∧
  -- `cov` is ℂ-linear and satisfies the Leibniz rule on smooth sections
  (∀ p v s₁ s₂,
    IsSmoothSec n r M V s₁ → IsSmoothSec n r M V s₂ →
    cov p v (fun q => s₁ q + s₂ q) = cov p v s₁ + cov p v s₂) ∧
  (∀ p v (f : M → ℂ) s,
    ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) (∞ : WithTop ℕ∞) f →
    IsSmoothSec n r M V s →
    cov p v (fun q => f q • s q) =
      (id (α := ℂ) (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) f p v)) • s p + f p • cov p v s) ∧
  -- `cov` is compatible with the Hermitian metric `h`
  (∀ p v s₁ s₂,
    IsSmoothSec n r M V s₁ → IsSmoothSec n r M V s₂ →
    mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (fun q => h q (s₁ q) (s₂ q)) p v =
      h p (cov p v s₁) (s₂ p) + h p (s₁ p) (cov p v s₂)) ∧
  -- `cov` preserves smooth sections when paired with smooth vector fields
  (∀ (X : ∀ p : M, TangentSpace (𝓡 n) p) s,
    ContMDiff (𝓡 n) (𝓡 n).tangent (∞ : WithTop ℕ∞)
      (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 n) M)) →
    IsSmoothSec n r M V s →
    IsSmoothSec n r M V (fun p => cov p (X p) s)) ∧
  -- Clifford multiplication is smooth, skew-adjoint, and satisfies `c(v)² = -‖v‖_g² · Id`
  (∀ (X : ∀ p : M, TangentSpace (𝓡 n) p) s,
    ContMDiff (𝓡 n) (𝓡 n).tangent (∞ : WithTop ℕ∞)
      (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 n) M)) →
    IsSmoothSec n r M V s →
    IsSmoothSec n r M V (fun p => c p (X p) (s p))) ∧
  (∀ p v (u w : V p), h p (c p v u) w = - h p u (c p v w)) ∧
  (∀ p v (u : V p), c p v (c p v u) = (-((inner ℝ v v : ℝ) : ℂ)) • u) ∧
  -- `D s p = ∑ i, c p (e i) (cov p (e i) s)` in any `g_p`-orthonormal basis `e` of `T_p M`
  (∀ p (e : Fin n → TangentSpace (𝓡 n) p),
    (∀ i j : Fin n, inner ℝ (e i) (e j) = if i = j then (1 : ℝ) else 0) →
    ∀ s, IsSmoothSec n r M V s →
      D s p = ∑ i : Fin n, c p (e i) (cov p (e i) s)) ∧
  -- `D` maps smooth sections to smooth sections and is formally self-adjoint
  (∀ s, IsSmoothSec n r M V s → IsSmoothSec n r M V (D s)) ∧
  (∀ s₁ s₂, IsSmoothSec n r M V s₁ → IsSmoothSec n r M V s₂ →
    ∫ p, h p (D s₁ p) (s₂ p) ∂(Measure.hausdorffMeasure (n : ℝ)) =
    ∫ p, h p (s₁ p) (D s₂ p) ∂(Measure.hausdorffMeasure (n : ℝ)))

open Classical in
/-- `G` is a Green function for `D - a` on `(M, g, V)`. -/
def IsGreenFunction (n r : ℕ) (M : Type) [MetricSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) (∞ : WithTop ℕ∞) M] [MeasurableSpace M] [BorelSpace M]
    (V : M → Type) [TopologicalSpace (TotalSpace (Fib r) V)] [∀ p, AddCommGroup (V p)]
    [∀ p, Module ℂ (V p)] [∀ p, TopologicalSpace (V p)] [FiberBundle (Fib r) V]
    [VectorBundle ℂ (Fib r) V]
    (h : ∀ p : M, V p →ₗ[ℂ] V p →ₗ⋆[ℂ] ℂ)
    (D : (∀ p : M, V p) → (∀ p : M, V p))
    (a : ℂ)
    (G : ∀ (p q : M), p ≠ q → V q →ₗ[ℂ] V p) : Prop :=
  -- Smooth off the diagonal `Δ` in local bundle trivializations
  (∀ (p₀ q₀ : M), p₀ ≠ q₀ → ∀ w : Fib r,
    ContMDiffOn ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, Fib r) (∞ : WithTop ℕ∞)
      (fun x : M × M =>
        if hpq : x.1 ≠ x.2 then
          ((trivializationAt (Fib r) V p₀)
            ⟨x.1, G x.1 x.2 hpq ((trivializationAt (Fib r) V q₀).symmL ℂ x.2 w)⟩).2
        else 0)
      {x : M × M | x.1 ≠ x.2 ∧
        x.1 ∈ (trivializationAt (Fib r) V p₀).baseSet ∧
        x.2 ∈ (trivializationAt (Fib r) V q₀).baseSet}) ∧
  -- Locally integrable on `M × M` (for each fixed `q`, integrable over compact `M`)
  (∀ (q : M) (ψ₀ : V q),
    Integrable
      (fun p : M => if hpq : p ≠ q then hnorm h p (G p q hpq ψ₀) else 0)
      (Measure.hausdorffMeasure (n : ℝ))) ∧
  -- Square-integrable away from `q`: `G(·, q) ∈ L²(M \ B_r(q))` for all `r > 0`
  (∀ (q : M) (ρ : ℝ), 0 < ρ → ∀ (ψ₀ : V q),
    IntegrableOn
      (fun p : M => (if hpq : p ≠ q then hnorm h p (G p q hpq ψ₀) else 0) ^ 2)
      (Metric.ball q ρ)ᶜ
      (Measure.hausdorffMeasure (n : ℝ))) ∧
  -- Distributional equation `(D_p - a) G_a(p, q) = δ_q Id_{S_q}`
  (∀ (q : M) (ψ₀ : V q) (φ : ∀ p : M, V p),
    IsSmoothSec n r M V φ →
    ∫ p,
      h p (if hpq : p ≠ q then G p q hpq ψ₀ else 0)
          (D φ p - starRingEnd ℂ a • φ p)
      ∂(Measure.hausdorffMeasure (n : ℝ)) = h q ψ₀ (φ q))

theorem main :
    ∀ (n : ℕ) (M : Type) [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
      [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
      [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) (∞ : WithTop ℕ∞) M]
      [RiemannianBundle (fun p : M => TangentSpace (𝓡 n) p)]
      [IsContMDiffRiemannianBundle (𝓡 n) (∞ : WithTop ℕ∞) (Euc n) (fun p : M => TangentSpace (𝓡 n) p)]
      [IsRiemannianManifold (𝓡 n) M]
      (r : ℕ) (V : M → Type) [TopologicalSpace (TotalSpace (Fib r) V)]
      [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)] [∀ p, TopologicalSpace (V p)]
      [FiberBundle (Fib r) V] [VectorBundle ℂ (Fib r) V] [VectorBundle ℝ (Fib r) V]
      [ContMDiffVectorBundle (∞ : WithTop ℕ∞) (Fib r) V (𝓡 n)]
      (h : ∀ p : M, V p →ₗ[ℂ] V p →ₗ⋆[ℂ] ℂ)
      (cov : ∀ p : M, TangentSpace (𝓡 n) p → (∀ q : M, V q) → V p)
      (c : ∀ p : M, TangentSpace (𝓡 n) p →ₗ[ℝ] (V p →ₗ[ℂ] V p))
      (D : (∀ p : M, V p) → (∀ p : M, V p))
      (a : ℂ)
      (G : ∀ (p q : M), p ≠ q → V q →ₗ[ℂ] V p),
      1 ≤ n →
      1 ≤ r →
      IsSmoothHermitian n r M V h →
      IsDiracOperator n r M V h cov c D →
      IsGreenFunction n r M V h D a G →
      ∃ (C δ : ℝ), 0 < C ∧ 0 < δ ∧
        ∀ (p q : M) (hpq : p ≠ q) (ψ : V q),
          dist p q < δ →
          hnorm h p (G p q hpq ψ) ≤ C * (dist p q) ^ (1 - (n : ℤ)) * hnorm h q ψ := by
  sorry

end OMA.S_mo_501686
