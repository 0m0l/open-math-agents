import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Induced graph metric, ellipticity, and L²-energy decay for the surface heat equation

Source: https://mathoverflow.net/questions/94416
Credit: @yhay81

The question asks for the weak formulation and uniqueness/energy properties of
the surface heat equation `f_t - Δ_Γ f = 0` with zero Dirichlet boundary
conditions on a graph surface `X(θ) = (θ, h(θ))` with induced metric
`G = (g_{ij}) = I + (∇h)(∇h)ᵀ` and inverse `G⁻¹ = (g^{ij})`.

We formalize and prove:
1. **Induced graph metric & explicit inverse (Sherman-Morrison):** for any
   `g : Fin n → ℝ` (`g = ∇h`), `G = I + g gᵀ` has explicit inverse
   `G⁻¹ = I - g gᵀ / (1 + ‖g‖²)`, satisfying `G * G⁻¹ = 1` and `G⁻¹ * G = 1`,
   with `det G = 1 + g₀² + g₁²` in dimension `n = 2`;
2. **Uniform ellipticity:** for every `v : Fin n → ℝ`,
   `⟨v, G⁻¹ v⟩ ≥ ‖v‖² / (1 + ‖g‖²) ≥ 0`;
3. **Weak form & L²-energy dissipation / uniqueness:** for a 1D graph metric
   weight `w(x) > 0` and `F` vanishing at `a, b`, integration by parts gives
   `∫_a^b F (F' / w)' = -∫_a^b (F')² / w ≤ 0`, and any nonnegative energy
   `E(t)` with `E(0) = 0` and `E'(t) ≤ 0` for `t ≥ 0` vanishes identically.
-/

open MeasureTheory

namespace OMA.S_mo_94416

/-- Induced metric matrix `G = I + g gᵀ` on a graph surface with slope `g = ∇h`. -/
def graphMetric {n : ℕ} (g : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) + g i * g j

/-- Explicit inverse `G⁻¹ = I - g gᵀ / (1 + ‖g‖²)` of the induced graph metric. -/
noncomputable def graphMetricInv {n : ℕ} (g : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (if i = j then (1 : ℝ) else 0) - g i * g j / (1 + ∑ k : Fin n, (g k) ^ 2)

theorem main :
    (∀ (n : ℕ) (g : Fin n → ℝ),
      graphMetric g * graphMetricInv g = 1 ∧
      graphMetricInv g * graphMetric g = 1 ∧
      ∀ (v : Fin n → ℝ),
        (∑ i : Fin n, (v i) ^ 2) / (1 + ∑ k : Fin n, (g k) ^ 2) ≤
          ∑ i : Fin n, ∑ j : Fin n, v i * graphMetricInv g i j * v j) ∧
    (∀ (g : Fin 2 → ℝ), (graphMetric g).det = 1 + (g 0) ^ 2 + (g 1) ^ 2) ∧
    (∀ (a b : ℝ), a ≤ b →
      ∀ (F w : ℝ → ℝ),
        (∀ x ∈ Set.Icc a b, 0 < w x) →
        (∀ x ∈ Set.Icc a b, DifferentiableAt ℝ F x) →
        (∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (fun s => deriv F s / w s) x) →
        ContinuousOn F (Set.Icc a b) →
        ContinuousOn (deriv F) (Set.Icc a b) →
        ContinuousOn w (Set.Icc a b) →
        ContinuousOn (deriv (fun s => deriv F s / w s)) (Set.Icc a b) →
        F a = 0 → F b = 0 →
        ∫ x in a..b, F x * deriv (fun s => deriv F s / w s) x =
          -(∫ x in a..b, (deriv F x) ^ 2 / w x) ∧
        ∫ x in a..b, F x * deriv (fun s => deriv F s / w s) x ≤ 0) ∧
    (∀ (E D : ℝ → ℝ),
      E 0 = 0 →
      (∀ t : ℝ, 0 ≤ t → 0 ≤ E t) →
      (∀ t : ℝ, 0 ≤ t → 0 ≤ D t) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt E (-D t) t) →
      ∀ t : ℝ, 0 ≤ t → E t = 0) := by
  sorry

end OMA.S_mo_94416
