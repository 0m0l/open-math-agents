import Mathlib

/-!
# Convergence in capacity implies γ-convergence

Source: https://mathoverflow.net/questions/391993

Let `A` and `A_n` (`n ∈ ℕ`) be quasi-open subsets of an open ball `B = B(x₀, R) ⊆ ℝ^N`
(`N ≥ 1`, `R > 0`). For a quasi-open set `E ⊆ B`, let `u_E ∈ H₀¹(E)` be the weak solution
of the homogeneous Dirichlet Poisson equation `-Δu = 1` in `E`, meaning
  `∫ x in E, ∇u_E(x) · ∇φ(x) = ∫ x in E, φ(x)` for all `φ ∈ H₀¹(E)`.

If `cap(A △ A_n) → 0` as `n → ∞`, where `cap` is the standard `H¹`-capacity in `ℝ^N`,
then `u_{A_n} → u_A` strongly in `L²(B)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace OMA.S_mo_391993

/-- The `i`-th partial derivative of a function on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def partialDeriv {N : ℕ} (i : Fin N) (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- Smooth compactly supported functions `C_c^∞(ℝ^N)`. -/
def IsSmoothCompact {N : ℕ} (φ : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ

/-- `v` is the `i`-th weak partial derivative of `u` on `ℝ^N`. -/
def HasWeakPartialDeriv {N : ℕ} (i : Fin N)
    (u v : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, IsSmoothCompact φ →
    ∫ x, u x * partialDeriv i φ x = - ∫ x, v x * φ x

/-- Membership in `H₀¹(ℝ^N)` with weak gradient `gradU`, defined as the `H¹(ℝ^N)`-closure
of `C_c^∞(ℝ^N)` (which coincides with `H¹(ℝ^N)`). -/
def InH01RN {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (gradU : Fin N → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  MemLp u 2 volume ∧
  (∀ i : Fin N, MemLp (gradU i) 2 volume ∧ HasWeakPartialDeriv i u (gradU i)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ, IsSmoothCompact φ ∧
    (∫ x, (φ x - u x) ^ 2) < ε ∧
    ∀ i : Fin N, (∫ x, (partialDeriv i φ x - gradU i x) ^ 2) < ε

/-- The `H¹`-capacity of a subset `E ⊆ ℝ^N`, defined as the infimum of `∫ (u² + |∇u|²)`
over all `u ∈ H₀¹(ℝ^N)` satisfying `u ≥ 1` a.e. on an open neighborhood of `E`. -/
noncomputable def cap {N : ℕ} (E : Set (EuclideanSpace ℝ (Fin N))) : ℝ≥0∞ :=
  sInf { c : ℝ≥0∞ |
    ∃ (u : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradU : Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
      InH01RN u gradU ∧
      (∃ U : Set (EuclideanSpace ℝ (Fin N)),
        IsOpen U ∧ E ⊆ U ∧ ∀ᵐ x ∂(volume.restrict U), 1 ≤ u x) ∧
      c = ENNReal.ofReal (∫ x, (u x) ^ 2 + ∑ i : Fin N, (gradU i x) ^ 2) }

/-- A function `u : ℝ^N → ℝ` is quasi-continuous if for every `ε > 0` there is an open
set `G` of capacity `< ε` outside which `u` is continuous. -/
def IsQuasiContinuous {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ G : Set (EuclideanSpace ℝ (Fin N)),
    IsOpen G ∧ cap G < ENNReal.ofReal ε ∧ ContinuousOn u Gᶜ

/-- A set `A ⊆ ℝ^N` is quasi-open if for every `ε > 0` there is an open set `U ⊇ A`
such that `cap(U \ A) < ε`. -/
def IsQuasiOpen {N : ℕ} (A : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U : Set (EuclideanSpace ℝ (Fin N)),
    IsOpen U ∧ A ⊆ U ∧ cap (U \ A) < ENNReal.ofReal ε

/-- Membership in `H₀¹(A)` for a set `A ⊆ ℝ^N`: `u ∈ H₀¹(ℝ^N)` and its quasi-continuous
representative vanishes outside `A` up to a set of zero capacity. -/
def InH01 {N : ℕ} (A : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (gradU : Fin N → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  InH01RN u gradU ∧
  ∃ uTilde : EuclideanSpace ℝ (Fin N) → ℝ,
    uTilde =ᵐ[volume] u ∧
    IsQuasiContinuous uTilde ∧
    cap {x | x ∉ A ∧ uTilde x ≠ 0} = 0

/-- Weak solution of `-Δu = 1` in `H₀¹(A)`: `u ∈ H₀¹(A)` and
`∫ x in A, ∇u(x) · ∇φ(x) = ∫ x in A, φ(x)` for all `φ ∈ H₀¹(A)`. -/
def IsPoissonSol {N : ℕ} (A : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (gradU : Fin N → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  InH01 A u gradU ∧
  ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (gradφ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
    InH01 A φ gradφ →
    ∫ x in A, (∑ i : Fin N, gradU i x * gradφ i x) = ∫ x in A, φ x

/-- If `A, A_n ⊆ B(x₀, R)` are quasi-open sets with `cap(A △ A_n) → 0`, then the weak
solutions `u_n ∈ H₀¹(A_n)` of `-Δu = 1` converge strongly in `L²(B(x₀, R))` to the weak
solution `u_A ∈ H₀¹(A)` of `-Δu = 1`. -/
theorem main :
    ∀ (N : ℕ), 1 ≤ N →
    ∀ (x₀ : EuclideanSpace ℝ (Fin N)) (R : ℝ), 0 < R →
    ∀ (A : Set (EuclideanSpace ℝ (Fin N)))
      (An : ℕ → Set (EuclideanSpace ℝ (Fin N))),
      IsQuasiOpen A →
      A ⊆ Metric.ball x₀ R →
      (∀ n, IsQuasiOpen (An n)) →
      (∀ n, An n ⊆ Metric.ball x₀ R) →
      Tendsto (fun n => cap (symmDiff A (An n))) atTop (𝓝 0) →
    ∀ (uA : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradUA : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
      (un : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
      (gradUn : ℕ → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
      IsPoissonSol A uA gradUA →
      (∀ n, IsPoissonSol (An n) (un n) (gradUn n)) →
      Tendsto (fun n => ∫ x in Metric.ball x₀ R, (un n x - uA x) ^ 2) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_391993
