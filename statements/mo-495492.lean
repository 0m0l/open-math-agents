import Mathlib

/-!
# A covariance-uniform bound for the empirical eigenspace statistic

Source: https://mathoverflow.net/questions/495492
Credit: @darylmartis

The question asks for bounds valid for every positive definite covariance.
We state the answer for finite upper bounds depending only on the sample
size and dimension. We allow the expectation of the nonnegative norm to
be infinite, as it can be at the endpoint where the dimension is one more
than the sample size.

We parameterize the covariance by its positive definite square root S.
If X = S Z is the data matrix, put G = Xᵀ X and A = Xᵀ S X. On the
probability-one event that X has full column rank, the operator norm in
the question is the supremum, over vectors w, of

  n ‖G⁻¹ A w‖² / ‖X w‖².

Indeed, write X = U D Wᵀ in a thin singular value decomposition. With
v = D Wᵀ w the denominator is ‖v‖², and the numerator is
n ‖D⁻¹ Uᵀ S U v‖². Its supremum is the norm of the matrix in the
question because V = D²/n. The zero vector contributes zero under
Lean's convention for real division. This formula avoids choices of
eigenvectors in repeated eigenspaces.
-/

namespace OMA.S_mo_495492

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

noncomputable def standardEntries (d n : ℕ) :
    Measure ((Fin d × Fin n) → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

def normSq {k : ℕ} (v : Fin k → ℝ) : ℝ := ∑ j, (v j) ^ 2

noncomputable def statistic {d n : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (z : (Fin d × Fin n) → ℝ) : ℝ≥0∞ :=
  let X : Matrix (Fin d) (Fin n) ℝ := S * Matrix.of (fun i j => z (i, j))
  let G := X.transpose * X
  let A := X.transpose * S * X
  ⨆ w : Fin n → ℝ, ENNReal.ofReal
    ((n : ℝ) * normSq ((G⁻¹ * A).mulVec w) / normSq (X.mulVec w))

theorem main : ∀ n d : ℕ, 0 < n → n < d → ∀ B : ℝ≥0,
    ∃ S : Matrix (Fin d) (Fin d) ℝ, S.PosDef ∧
      (B : ℝ≥0∞) < ∫⁻ z, statistic S z ∂standardEntries d n := by
  sorry

end OMA.S_mo_495492
