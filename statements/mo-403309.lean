import Mathlib

/-!
# A recurrence for the Gaussian orthogonal ensemble moments

Source: https://mathoverflow.net/questions/403309

Ledoux's five-term recurrence answers the question about a GOE analogue of
the Harer–Zagier recurrence. The diagonal entries have variance two, and
the independent entries above the diagonal have variance one.

Reference: https://www.numdam.org/article/AIHPB_2009__45_3_754_0.pdf, Theorem 2.
-/

namespace OMA.S_mo_403309

open MeasureTheory ProbabilityTheory

noncomputable def entryLaw (n : ℕ) : Measure ((Fin n × Fin n) → ℝ) :=
  Measure.pi fun ij : Fin n × Fin n => gaussianReal 0 (if ij.1 = ij.2 then 2 else 1)

noncomputable def moment (n r : ℕ) : ℝ :=
  ∫ x, Matrix.trace ((Matrix.of fun (i j : Fin n) => x (min i j, max i j)) ^ (2 * r))
    ∂entryLaw n

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      let N : ℝ := n
      moment n 0 = N ∧
      moment n 1 = N ^ 2 + N ∧
      moment n 2 = 2 * N ^ 3 + 5 * N ^ 2 + 5 * N ∧
      moment n 3 = 5 * N ^ 4 + 22 * N ^ 3 + 52 * N ^ 2 + 41 * N ∧
      ∀ r : ℕ, 4 ≤ r →
        let p : ℝ := r
        (p + 1) * moment n r =
          (4 * p - 1) * (2 * N - 1) * moment n (r - 1) +
          (2 * p - 3) * (10 * p ^ 2 - 9 * p - 8 * N ^ 2 + 8 * N) *
            moment n (r - 2) -
          5 * (2 * p - 3) * (2 * p - 4) * (2 * p - 5) * (2 * N - 1) *
            moment n (r - 3) -
          2 * (2 * p - 3) * (2 * p - 4) * (2 * p - 5) * (2 * p - 6) * (2 * p - 7) *
            moment n (r - 4) := by
  sorry

end OMA.S_mo_403309
