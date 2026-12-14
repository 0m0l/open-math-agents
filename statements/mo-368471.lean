import Mathlib

/-!
# Spectral radius of A^T A on l^p versus the operator norm of A
Source: https://mathoverflow.net/questions/368471
The asker wants an l^p analogue of r_2(A^T A) = ||A||_2^2, i.e. a relation between
the spectral radius r_p(A^T A) and the norms of A on l^p.
Here A = [[1,1],[0,0]] (zero padding gives the semi-infinite matrix; the spectrum is the same up to 0),
acting on l^p(Fin 2) for 1 < p < infinity.  The claim: r_p(A^T A) = ||A||_p * ||A^T||_p
(the general upper bound r_p(A^T A) <= ||A^T||_p ||A||_p is attained), while the
naive guess r_p(A^T A) = ||A||_p^2 fails for every p different from 2.
So the spectral radius is not a function of ||A||_p alone; the product with ||A^T||_p
(= ||A||_q) is the right quantity here.
-/

namespace OMA.S_mo_368471

/-- The operator on `l^p(Fin 2)` given by a real 2x2 matrix. -/
noncomputable def mop (p : ENNReal) [Fact (1 ≤ p)] (M : Matrix (Fin 2) (Fin 2) ℝ) :
    PiLp p (fun _ : Fin 2 => ℝ) →L[ℝ] PiLp p (fun _ : Fin 2 => ℝ) :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv p ℝ (Fin 2 → ℝ)).symm.toLinearMap ∘ₗ Matrix.toLin' M ∘ₗ
      (WithLp.linearEquiv p ℝ (Fin 2 → ℝ)).toLinearMap)

theorem main : ∀ (p : ENNReal) [Fact (1 ≤ p)], 1 < p → p ≠ ⊤ → p ≠ 2 →
    spectralRadius ℝ (mop p (Matrix.transpose !![1, 1; 0, 0]) * mop p !![1, 1; 0, 0])
        = ENNReal.ofReal (‖mop p !![1, 1; 0, 0]‖ * ‖mop p (Matrix.transpose !![1, 1; 0, 0])‖) ∧
    spectralRadius ℝ (mop p (Matrix.transpose !![1, 1; 0, 0]) * mop p !![1, 1; 0, 0])
        ≠ ENNReal.ofReal (‖mop p !![1, 1; 0, 0]‖ ^ 2) := by
  sorry

end OMA.S_mo_368471
