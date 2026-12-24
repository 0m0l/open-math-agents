import Mathlib

/-!
# Negative Paneitz constant on the n-sphere

Source: https://mathoverflow.net/questions/68243

For `n > 4` and a smooth Riemannian metric `g` on the `n`-sphere `S^n`, let
`Pi(g) = \int_{S^n} (a_n R_g^2 - b_n |Ric_g|^2) dv_g`,
where `a_n = (n - 4)(n^3 - 4 n^2 + 16 n - 16) / (16 (n - 1)^2 (n - 2)^2)` and
`b_n = 2 (n - 4) / (n - 2)^2`, `R_g` is the scalar curvature, and `|Ric_g|` is
the pointwise norm of the Ricci tensor.

We represent a smooth Riemannian metric on `S^n` in its standard two-chart
stereographic atlas `(U_N, phi_N)` and `(U_S, phi_S)`, whose transition map on
`R^n \ {0}` is spherical inversion `tau(y) = y / ||y||^2`. Because `U_N = S^n \ {N}`
covers `S^n` up to a single point (measure zero), the Riemannian integral over `S^n`
equals the integral over `R^n` against `sqrt(det g_N(x)) dx`.
-/

namespace OMA.S_mo_68243

open MeasureTheory
open scoped ContDiff

/-- Euclidean coordinate space `R^n` for stereographic charts of `S^n`. -/
abbrev Rn (n : ℕ) := Fin n → ℝ

/-- Squared Euclidean norm `||x||^2 = sum_i x_i^2` on `R^n`. -/
def sqNorm {n : ℕ} (x : Rn n) : ℝ :=
  ∑ i : Fin n, (x i) ^ 2

/-- Transition map `tau(y) = y / ||y||^2` between the two stereographic charts of `S^n`. -/
noncomputable def stereoTransition {n : ℕ} (y : Rn n) : Rn n :=
  fun i => y i / sqNorm y

/-- Jacobian matrix `D tau(y)` of the stereographic transition map `tau(y) = y / ||y||^2`. -/
noncomputable def stereoJacobian {n : ℕ} (y : Rn n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (if i = j then (1 : ℝ) else 0) / sqNorm y - 2 * y i * y j / (sqNorm y) ^ 2

/-- A smooth Riemannian metric on the `n`-sphere `S^n`, represented in its standard
two-chart stereographic atlas `(U_N, phi_N)` and `(U_S, phi_S)`. -/
structure SphereRiemannianMetric (n : ℕ) where
  /-- Metric tensor in the north-pole-omitted stereographic chart `U_N = S^n \ {N} -> R^n`. -/
  gN : Rn n → Matrix (Fin n) (Fin n) ℝ
  /-- Metric tensor in the south-pole-omitted stereographic chart `U_S = S^n \ {S} -> R^n`. -/
  gS : Rn n → Matrix (Fin n) (Fin n) ℝ
  /-- Smoothness of all coordinate entries in chart `U_N`. -/
  gN_smooth : ∀ i j : Fin n, ContDiff ℝ ∞ (fun x => gN x i j)
  /-- Smoothness of all coordinate entries in chart `U_S`. -/
  gS_smooth : ∀ i j : Fin n, ContDiff ℝ ∞ (fun x => gS x i j)
  /-- Symmetric positive-definiteness at every point of chart `U_N`. -/
  gN_posDef : ∀ x : Rn n, (gN x).PosDef
  /-- Symmetric positive-definiteness at every point of chart `U_S`. -/
  gS_posDef : ∀ x : Rn n, (gS x).PosDef
  /-- Pullback compatibility on the chart overlap `U_N \cap U_S ~ R^n \ {0}`. -/
  compat : ∀ y : Rn n, y ≠ 0 →
    gN y = (stereoJacobian y).transpose * gS (stereoTransition y) * stereoJacobian y

/-- Coordinate partial derivative `d/dx_i` of a scalar function on `R^n`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (F : Rn n → ℝ) (x : Rn n) : ℝ :=
  fderiv ℝ F x (Pi.single i 1)

/-- Christoffel symbols of the second kind `Gamma^k_{ij}` in local coordinates. -/
noncomputable def christoffel {n : ℕ} (g : Rn n → Matrix (Fin n) (Fin n) ℝ)
    (k i j : Fin n) (x : Rn n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin n, (g x)⁻¹ k l *
    (partialDeriv i (fun y => g y j l) x +
     partialDeriv j (fun y => g y i l) x -
     partialDeriv l (fun y => g y i j) x)

/-- Ricci curvature tensor `Ric_{ij}` in local coordinates. -/
noncomputable def ricciTensor {n : ℕ} (g : Rn n → Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) (x : Rn n) : ℝ :=
  (∑ k : Fin n,
    (partialDeriv k (christoffel g k i j) x -
     partialDeriv j (christoffel g k i k) x)) +
  (∑ k : Fin n, ∑ l : Fin n,
    (christoffel g k k l x * christoffel g l i j x -
     christoffel g k j l x * christoffel g l i k x))

/-- Scalar curvature `R_g = sum_{i,j} g^{ij} Ric_{ij}` in local coordinates. -/
noncomputable def scalarCurvature {n : ℕ} (g : Rn n → Matrix (Fin n) (Fin n) ℝ)
    (x : Rn n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (g x)⁻¹ i j * ricciTensor g i j x

/-- Squared norm `|Ric_g|^2 = sum_{i,j,k,l} g^{ik} g^{jl} Ric_{ij} Ric_{kl}` in local coordinates. -/
noncomputable def ricciNormSq {n : ℕ} (g : Rn n → Matrix (Fin n) (Fin n) ℝ)
    (x : Rn n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    (g x)⁻¹ i k * (g x)⁻¹ j l * ricciTensor g i j x * ricciTensor g k l x

/-- Riemannian volume density `sqrt(det g)` in local coordinates. -/
noncomputable def volumeDensity {n : ℕ} (g : Rn n → Matrix (Fin n) (Fin n) ℝ)
    (x : Rn n) : ℝ :=
  Real.sqrt (g x).det

/-- Coefficient `a_n = (n - 4)(n^3 - 4 n^2 + 16 n - 16) / (16 (n - 1)^2 (n - 2)^2)`. -/
noncomputable def paneitzA (n : ℕ) : ℝ :=
  ((n : ℝ) - 4) * ((n : ℝ) ^ 3 - 4 * (n : ℝ) ^ 2 + 16 * (n : ℝ) - 16) /
    (16 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2) ^ 2)

/-- Coefficient `b_n = 2 (n - 4) / (n - 2)^2`. -/
noncomputable def paneitzB (n : ℕ) : ℝ :=
  2 * ((n : ℝ) - 4) / ((n : ℝ) - 2) ^ 2

/-- Integrand `(a_n R_g^2 - b_n |Ric_g|^2) sqrt(det g)` in the stereographic chart `U_N`. -/
noncomputable def paneitzIntegrand (n : ℕ) (g : Rn n → Matrix (Fin n) (Fin n) ℝ)
    (x : Rn n) : ℝ :=
  (paneitzA n * (scalarCurvature g x) ^ 2 - paneitzB n * ricciNormSq g x) *
    volumeDensity g x

/-- The Paneitz functional `Pi(g) = \int_{S^n} (a_n R_g^2 - b_n |Ric_g|^2) dv_g`. -/
noncomputable def paneitzFunctional (n : ℕ) (g : SphereRiemannianMetric n) : ℝ :=
  ∫ x : Rn n, paneitzIntegrand n g.gN x

/-- For every `n > 4`, there exists a smooth Riemannian metric `g` on `S^n` for which
the Paneitz functional `Pi(g)` is strictly negative. -/
theorem main :
    ∀ n : ℕ, 4 < n →
      ∃ g : SphereRiemannianMetric n,
        Integrable (paneitzIntegrand n g.gN) ∧
        paneitzFunctional n g < 0 := by
  sorry

end OMA.S_mo_68243
