import Mathlib

/-!
# Distribution of random Projections on the Stiefel Manifold

Source: https://mathoverflow.net/questions/165979
Credit: @bufoproover

Let `p < m < n` be natural-number dimensions, with rows and columns indexed
from zero by `Fin`. Let `U` be uniform on the complex Stiefel manifold of
`n × m` matrices satisfying `Uᴴ * U = I`. The uniform law is obtained by taking
the first `m` columns of a Haar probability sample from the unitary group of
degree `n`. Let `T` be an arbitrary deterministic complex `n × p` matrix,
with no rank assumption. What is the distribution of `Tᴴ * U * Uᴴ * T`?
The source mentions a Wishart approximation for large dimensions with
`m = o(√n)` and asks for the exact law at finite dimensions.

The exact law is specified by equality of pushforward measures on the Borel
space of complex `p × p` matrices. Factor `T = Q * R` with `Qᴴ * Q = I`.
Take independent complex Gaussian matrices `G` and `H` of sizes `m × p`
and `(n - m) × p`, respectively. All real and imaginary coordinates are
independent real Gaussians of mean zero and variance `1/2`. Put `A = Gᴴ * G`,
`B = Hᴴ * H`, and `S = (A + B)⁻¹ᐟ²`. The law is that of
`Rᴴ * S * A * S * R`. Here `S` is the inverse of the positive square root;
the total matrix inverse returns zero on singular inputs, which occur
with probability zero for `A + B`. There is no restriction `p ≤ n - m`.
-/

namespace OMA.S_mo_165979

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

abbrev UnitaryMatrix (n : ℕ) := ↥(Matrix.unitaryGroup (Fin n) ℂ)

abbrev GaussianCoordinates (r p : ℕ) := (Fin r × Fin p) → ℝ × ℝ

noncomputable def gaussianCoordinatesLaw (r p : ℕ) :
    Measure (GaussianCoordinates r p) :=
  let ν := gaussianReal 0 (1 / 2)
  Measure.pi (fun _ : Fin r × Fin p => ν.prod ν)

def matrixOfCoordinates {r p : ℕ} (x : GaussianCoordinates r p) :
    Matrix (Fin r) (Fin p) ℂ :=
  Matrix.of (fun i j => Complex.mk (x (i, j)).1 (x (i, j)).2)

theorem main :
    ∀ (n m p : ℕ) (hpm : p < m) (hmn : m < n)
      (T : Matrix (Fin n) (Fin p) ℂ),
      letI : MeasurableSpace (UnitaryMatrix n) := borel _
      letI : MeasurableSpace (Matrix (Fin p) (Fin p) ℂ) := borel _
      ∀ μ : Measure (UnitaryMatrix n), μ.IsHaarMeasure → IsProbabilityMeasure μ →
        ∃ (Q : Matrix (Fin n) (Fin p) ℂ) (R : Matrix (Fin p) (Fin p) ℂ),
          Qᴴ * Q = 1 ∧ T = Q * R ∧
            Measure.map
              (fun V : UnitaryMatrix n =>
                let U := (V : Matrix (Fin n) (Fin n) ℂ).submatrix
                  id (Fin.castLE (Nat.le_of_lt hmn))
                Tᴴ * U * Uᴴ * T) μ =
            Measure.map
              (fun x : GaussianCoordinates m p × GaussianCoordinates (n - m) p =>
                let G := matrixOfCoordinates x.1
                let H := matrixOfCoordinates x.2
                let A := Gᴴ * G
                let B := Hᴴ * H
                let S := (CFC.sqrt (A + B))⁻¹
                Rᴴ * S * A * S * R)
              ((gaussianCoordinatesLaw m p).prod (gaussianCoordinatesLaw (n - m) p)) := by
  sorry

end OMA.S_mo_165979
