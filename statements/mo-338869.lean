import Mathlib

/-!
# Small non-real eigenvalues do not force products of real matrices to contract

Source: https://mathoverflow.net/questions/338869
Credit: @jaredwilder

READING CHOICES:
- The question asks whether real matrices with all characteristic-polynomial roots non-real and of modulus less than one act mostly contractively on the unit sphere and whether products tend to zero almost everywhere.
- A counterexample in dimension n=2 already refutes any unconditional assertion from eigenvalue modulus alone, even though the source's later iid-Ginibre asymptotics are an additional probabilistic restriction not covered here.
- For a real matrix, all its complex characteristic roots are evaluated after entrywise extension from real to complex coefficients.
- The spectral hypotheses below preserve both source conditions: every complex root has nonzero imaginary part and Euclidean complex modulus strictly below 1, for each of two matrices.
- The conclusion exhibits two such matrices for which the deterministic alternating product (A B)^k expands exponentially. For every real input vector except the coordinate hyperplane x_0=0, the absolute value of its first output coordinate tends to infinity.
- This is stronger than a single exceptional vector: the excluded coordinate hyperplane has planar Lebesgue measure zero. The theorem states the pointwise everywhere-off-the-hyperplane assertion; it does not require a separate measure-zero lemma.
- The witnesses use A=[[0,3],[-1/6,0]], B=[[0,1/6],[-3,0]]. Their eigenvalues are plus/minus i/sqrt(2), but AB=diag(-9,-1/36).
-/

namespace OMA.S_mo_338869

/-- Two real 2-by-2 spectrally stable matrices with non-real complex eigenvalues
can have alternating products that diverge on every vector off a codimension-one
coordinate hyperplane, so eigenvalue control alone is insufficient. -/
theorem main : ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ),
    (∀ z : ℂ, Polynomial.eval z ((A.map (algebraMap ℝ ℂ)).charpoly) = 0 →
      z.im ≠ 0 ∧ ‖z‖ < 1) ∧
    (∀ z : ℂ, Polynomial.eval z ((B.map (algebraMap ℝ ℂ)).charpoly) = 0 →
      z.im ≠ 0 ∧ ‖z‖ < 1) ∧
    (∀ x : Fin 2 → ℝ, x 0 ≠ 0 →
      Filter.Tendsto (fun n : ℕ => |Matrix.mulVec ((A*B)^n) x 0|)
        Filter.atTop Filter.atTop) := by
  sorry

end OMA.S_mo_338869
