import Mathlib

/-!
# singular values of a noisy matrix

Source: https://mathoverflow.net/questions/111827
Credit: @lwcfr

The question. `U` is a true `m × n` matrix and `Ũ = U + E` is a measured version of it, where the
entries of `E` are i.i.d. `N(0, σ²)`. The author asks: (1) what is the relationship between the
singular values of `Ũ` and those of `U`, and (2) the same for the singular vectors. The question is
open-ended; the answers point to matrix perturbation theory.

What is stated. A precise reading of part (1): for the Gaussian noise model of the question, the
expected change of every singular value is at most `σ (√m + √n)`:
`E |σᵢ(U + E) - σᵢ(U)| ≤ σ (√m + √n)`. The bound comes from Weyl's inequality for singular values
(`|σᵢ(U + E) - σᵢ(U)| ≤ σ₀(E)`, the operator norm of `E`) together with `E ‖G‖ ≤ √m + √n` for a
standard Gaussian `m × n` matrix (Gordon / Davidson–Szarek).

Singular values use Mathlib's `LinearMap.singularValues`: zero-indexed, in decreasing order, with
the values beyond the rank equal to `0`.

Not stated: part (2), about singular vectors (e.g. Wedin's sin-θ theorem), which needs a gap
condition between singular values that the question does not specify.
-/

namespace OMA.S_mo_111827

open MeasureTheory ProbabilityTheory

/-- The `i`-th singular value (zero-indexed, decreasing) of a real `m × n` matrix, viewed as a map
`ℝⁿ → ℝᵐ` between Euclidean spaces. -/
noncomputable def sv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues i

/-- The noisy-matrix model of the question: `E` has i.i.d. `N(0, v)` entries (`v = σ²`). Then the
expected change of each singular value of `U` is at most `√v (√m + √n)`. -/
theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℝ) (v : NNReal)
      (E : Ω → Matrix (Fin m) (Fin n) ℝ),
      (∀ i j, Measurable fun ω => E ω i j) →
      (∀ i j, P.map (fun ω => E ω i j) = gaussianReal 0 v) →
      iIndepFun (fun (p : Fin m × Fin n) (ω : Ω) => E ω p.1 p.2) P →
      ∀ i : ℕ,
      ∫ ω, |sv (U + E ω) i - sv U i| ∂P ≤ Real.sqrt v * (Real.sqrt m + Real.sqrt n) := by
  sorry

end OMA.S_mo_111827
