import Mathlib

/-!
# Regularity of an elliptic PDE with mixed Dirichlet–Robin boundary conditions

Source: https://mathoverflow.net/questions/443944

Consider the elliptic PDE with mixed Dirichlet–Robin boundary conditions on a bounded
annular domain `Ω = {x ∈ ℝⁿ : r₀ < ‖x‖ < r₁}` (`n ≥ 2`, `0 < r₀ < r₁`) with inner
Dirichlet boundary `Γ₀ = {‖x‖ = r₀}` and outer Robin boundary `Γ₁ = {‖x‖ = r₁}`:
  `-Δu + u = f` in `Ω`,
  `u + ∂_ν u = g` on `Γ₁`,
  `u = 0` on `Γ₀`,
where `f ∈ L²(Ω)` and `g ∈ L²(Γ₁)`. By the Lax–Milgram theorem there exists a unique
weak solution `u ∈ H¹_{Γ₀}(Ω)`, and from the equation its weak Laplacian satisfies
`Δu = u - f ∈ L²(Ω)`.

The MathOverflow question asks:
1. Does it follow that `u ∈ H²(Ω)`?
2. More generally, for a smooth symmetric uniformly elliptic matrix `K(x)`, does
   `-div(K(x) ∇u) + u = f` with `u + ∂_ν^K u = g` on `Γ₁` and `u = 0` on `Γ₀` satisfy
   `div(K(x) ∇u) ∈ L²(Ω) → u ∈ H²(Ω)`?

Since (1) is the special case `K(x) = I` of (2), a counterexample to (1) (i.e. a proof
of `¬ OMA.S_mo_443944.main`) refutes both (1) and (2) simultaneously.
-/

open MeasureTheory

namespace OMA.S_mo_443944

/-- The bounded open annulus `{x ∈ ℝⁿ : r₀ < ‖x‖ < r₁}` in `n`-dimensional Euclidean space. -/
def annulus (n : ℕ) (r₀ r₁ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | r₀ < ‖x‖ ∧ ‖x‖ < r₁}

/-- The `i`-th partial derivative of a function on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- Smooth compactly supported test functions `C_c^∞(Ω)`. -/
def IsTestFunction {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- Smooth functions on `ℝⁿ` vanishing on a neighborhood of the inner closed ball `{‖x‖ ≤ r₀}`. -/
def IsSmoothZeroNearInner {n : ℕ} (r₀ : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ ∃ ε > 0, ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < r₀ + ε → φ x = 0

/-- `v` is the `i`-th weak partial derivative of `u` on `Ω`. -/
def HasWeakPartialDeriv {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (i : Fin n)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, IsTestFunction Ω φ →
    ∫ x in Ω, u x * partialDeriv i φ x = - ∫ x in Ω, v x * φ x

/-- `w` is the weak Laplacian of `u` on `Ω`. -/
def HasWeakLaplacian {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u w : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, IsTestFunction Ω φ →
    ∫ x in Ω, u x * (∑ i : Fin n, partialDeriv i (partialDeriv i φ) x) = ∫ x in Ω, w x * φ x

/-- `u` belongs to `H¹_{Γ₀}(Ω)` with weak gradient `gradU` and outer boundary trace `traceU` on
`Γ₁ = {‖x‖ = r₁}` (parameterized via `ω ↦ r₁ • ω` on the unit sphere) if `(u, gradU, traceU)` is
the limit in `H¹(Ω) × L²(Γ₁)` of smooth functions vanishing near `Γ₀`. -/
def InH1ZeroInner {n : ℕ} (r₀ r₁ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradU : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (traceU : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (annulus n r₀ r₁)) ∧
  (∀ i : Fin n, MemLp (gradU i) 2 (volume.restrict (annulus n r₀ r₁)) ∧
    HasWeakPartialDeriv (annulus n r₀ r₁) i u (gradU i)) ∧
  MemLp traceU 2 (volume.toSphere (E := EuclideanSpace ℝ (Fin n))) ∧
  ∀ ε > 0, ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, IsSmoothZeroNearInner r₀ φ ∧
    (∫ x in annulus n r₀ r₁, (φ x - u x) ^ 2) < ε ∧
    (∀ i : Fin n, ∫ x in annulus n r₀ r₁, (partialDeriv i φ x - gradU i x) ^ 2 < ε) ∧
    (∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (φ (r₁ • (ω : EuclideanSpace ℝ (Fin n))) - traceU ω) ^ 2 ∂volume.toSphere) < ε

/-- Weak solution of the mixed Dirichlet–Robin problem `-Δu + u = f` in `Ω`,
`u + ∂_ν u = g` on `Γ₁`, `u = 0` on `Γ₀`.
The surface integral on `Γ₁ = {‖x‖ = r₁}` is `r₁ ^ (n - 1) * ∫_{S^{n-1}} ... ∂volume.toSphere`. -/
def IsWeakSolution {n : ℕ} (r₀ r₁ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradU : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (traceU : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) : Prop :=
  InH1ZeroInner r₀ r₁ u gradU traceU ∧
  ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradφ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (traceφ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ),
    InH1ZeroInner r₀ r₁ φ gradφ traceφ →
    (∫ x in annulus n r₀ r₁, (∑ i : Fin n, gradU i x * gradφ i x) + u x * φ x) +
      r₁ ^ (n - 1) * (∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        traceU ω * traceφ ω ∂volume.toSphere) =
    (∫ x in annulus n r₀ r₁, f x * φ x) +
      r₁ ^ (n - 1) * (∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g ω * traceφ ω ∂volume.toSphere)

/-- Membership in the Sobolev space `H²(Ω)`: `u`, all first weak partial derivatives `∂_i u`,
and all second weak partial derivatives `∂_j ∂_i u` lie in `L²(Ω)`. -/
def InH2 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧
  ∃ (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
    (∀ i : Fin n, MemLp (g i) 2 (volume.restrict Ω) ∧ HasWeakPartialDeriv Ω i u (g i)) ∧
    (∀ i j : Fin n, MemLp (h i j) 2 (volume.restrict Ω) ∧ HasWeakPartialDeriv Ω j (g i) (h i j))

/-- Does every weak solution `u ∈ H¹_{Γ₀}(Ω)` of `-Δu + u = f` in an annular domain `Ω`,
with `u + ∂_ν u = g` on `Γ₁`, `u = 0` on `Γ₀`, `f ∈ L²(Ω)`, `g ∈ L²(Γ₁)`, and `Δu ∈ L²(Ω)`,
automatically belong to `H²(Ω)`? -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (r₀ r₁ : ℝ), 0 < r₀ → r₀ < r₁ →
    ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ),
      MemLp f 2 (volume.restrict (annulus n r₀ r₁)) →
      MemLp g 2 (volume.toSphere (E := EuclideanSpace ℝ (Fin n))) →
    ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (gradU : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
      (traceU : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ),
      IsWeakSolution r₀ r₁ f g u gradU traceU →
      (∃ lapU : EuclideanSpace ℝ (Fin n) → ℝ,
        MemLp lapU 2 (volume.restrict (annulus n r₀ r₁)) ∧
        HasWeakLaplacian (annulus n r₀ r₁) u lapU) →
      InH2 (annulus n r₀ r₁) u := by
  sorry

end OMA.S_mo_443944
