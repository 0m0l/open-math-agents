import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Is the spectral fractional Sobolev norm equivalent to other norms (e.g. Gagliardo...)?

Source: https://mathoverflow.net/questions/397351
Credit: @gawydion

Formalization notes:
- `Ω` is a bounded open connected subdomain of `ℝ^n` (`EuclideanSpace ℝ (Fin n)`) with
  polyhedral boundary (`IsPolyhedralDomain`), modeled as the interior of the closure of a finite
  union of open convex polytopes (finite intersections of open half-spaces).
- `IsDirichletEigenbasis Ω ψ lam` encodes a complete `L²(Ω)`-orthonormal sequence of Dirichlet
  eigenfunctions `ψ_i` of `-Δ` on `Ω` with positive eigenvalues `lam_i → ∞` and homogeneous
  Dirichlet boundary conditions `ψ_i = 0` on `∂Ω`.
- `spectralNormSq Ω ψ lam s v` is `∑' i, lam_i^s * (∫_Ω v * ψ_i)^2`.
- `gagliardoNormSq Ω s v` is the standard Sobolev-Slobodeckij squared norm
  `∫_Ω v^2 + ∫_Ω ∫_Ω (v(x) - v(y))^2 / dist(x, y)^(n + 2s)`.
- `lionsMagenesNormSq Ω v` adds the Lions-Magenes boundary weight `∫_Ω v(x)^2 / dist(x, ∂Ω)`
  needed at the critical index `s = 1/2`.
- Norm equivalence is stated on the dense core `C_c^∞(Ω)` of smooth compactly supported
  functions in `Ω`.
-/

namespace OMA.S_mo_397351

open MeasureTheory

/-- Euclidean space `ℝ^n`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A bounded open connected subdomain of `ℝ^n` with polygonal/polyhedral boundary. -/
def IsPolyhedralDomain {n : ℕ} (Ω : Set (Euc n)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
  ∃ (m : ℕ) (P : Fin m → Set (Euc n)),
    (∀ i, ∃ (k : ℕ) (a : Fin k → Euc n) (b : Fin k → ℝ),
      P i = ⋂ j, {x : Euc n | inner ℝ (a j) x < b j}) ∧
    Ω = interior (closure (⋃ i, P i))

/-- The Euclidean Laplacian `Δ f(x) = ∑_k ∂²f / ∂x_k² (x)`. -/
noncomputable def laplacian {n : ℕ} (f : Euc n → ℝ) (x : Euc n) : ℝ :=
  ∑ k : Fin n,
    deriv (fun t : ℝ =>
      deriv (fun u : ℝ => f (x + (t + u) • EuclideanSpace.basisFun (Fin n) ℝ k)) 0) 0

/-- `(ψ, lam)` is a complete `L²(Ω)`-orthonormal eigenbasis of the Dirichlet Laplacian `-Δ` on `Ω`
with positive eigenvalues `lam_i → ∞`. -/
def IsDirichletEigenbasis {n : ℕ} (Ω : Set (Euc n))
    (ψ : ℕ → Euc n → ℝ) (lam : ℕ → ℝ) : Prop :=
  (∀ i, 0 < lam i) ∧
  Filter.Tendsto lam Filter.atTop Filter.atTop ∧
  (∀ i, IntegrableOn (fun x => (ψ i x) ^ 2) Ω volume) ∧
  (∀ i j, ∫ x in Ω, ψ i x * ψ j x = if i = j then 1 else 0) ∧
  (∀ v : Euc n → ℝ, IntegrableOn (fun x => (v x) ^ 2) Ω volume →
    ∫ x in Ω, (v x) ^ 2 = ∑' i : ℕ, (∫ x in Ω, v x * ψ i x) ^ 2) ∧
  (∀ i, ContinuousOn (ψ i) (closure Ω) ∧ ∀ x ∈ frontier Ω, ψ i x = 0) ∧
  (∀ i, ContDiffOn ℝ 2 (ψ i) Ω ∧ ∀ x ∈ Ω, - laplacian (ψ i) x = lam i * ψ i x)

/-- Smooth functions with compact support contained in `Ω` (`C_c^∞(Ω)`). -/
def IsSmoothCompactSupportIn {n : ℕ} (Ω : Set (Euc n)) (v : Euc n → ℝ) : Prop :=
  (∀ m : ℕ, ContDiff ℝ m v) ∧
  ∃ K : Set (Euc n), IsCompact K ∧ K ⊆ Ω ∧ ∀ x, x ∉ K → v x = 0

/-- The squared spectral fractional Sobolev norm `‖v‖_{Ḣ^s}^2 = ∑_i λ_i^s (∫_Ω v ψ_i)^2`. -/
noncomputable def spectralNormSq {n : ℕ} (Ω : Set (Euc n))
    (ψ : ℕ → Euc n → ℝ) (lam : ℕ → ℝ) (s : ℝ) (v : Euc n → ℝ) : ℝ :=
  ∑' i : ℕ, (lam i) ^ s * (∫ x in Ω, v x * ψ i x) ^ 2

/-- The squared Gagliardo (Sobolev-Slobodeckij) norm on `Ω`. -/
noncomputable def gagliardoNormSq {n : ℕ} (Ω : Set (Euc n)) (s : ℝ) (v : Euc n → ℝ) : ℝ :=
  (∫ x in Ω, (v x) ^ 2) +
  ∫ x in Ω, ∫ y in Ω, (v x - v y) ^ 2 / (dist x y) ^ ((n : ℝ) + 2 * s)

/-- The squared Lions-Magenes norm for `H^{1/2}_{00}(Ω)`. -/
noncomputable def lionsMagenesNormSq {n : ℕ} (Ω : Set (Euc n)) (v : Euc n → ℝ) : ℝ :=
  gagliardoNormSq Ω (1 / 2 : ℝ) v +
  ∫ x in Ω, (v x) ^ 2 / Metric.infDist x (frontier Ω)

/-- For `s ∈ (0, 1)` and a bounded polyhedral domain `Ω ⊆ ℝ^n`, is the spectral fractional
Sobolev norm `‖·‖_{Ḣ^s}` equivalent on `C_c^∞(Ω)` to the Gagliardo norm (for `s ≠ 1/2`) and
to the Lions-Magenes `H^{1/2}_{00}` norm (for `s = 1/2`)? -/
theorem main :
    ∀ (n : ℕ), 0 < n →
      ∀ (s : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ (Ω : Set (Euc n)), IsPolyhedralDomain Ω →
      ∀ (ψ : ℕ → Euc n → ℝ) (lam : ℕ → ℝ), IsDirichletEigenbasis Ω ψ lam →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ v : Euc n → ℝ, IsSmoothCompactSupportIn Ω v →
            let stdNormSq :=
              if s = 1 / 2 then lionsMagenesNormSq Ω v else gagliardoNormSq Ω s v
            c * stdNormSq ≤ spectralNormSq Ω ψ lam s v ∧
            spectralNormSq Ω ψ lam s v ≤ C * stdNormSq := by
  sorry

end OMA.S_mo_397351
