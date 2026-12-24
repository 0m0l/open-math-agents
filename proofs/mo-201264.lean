import OMAStatements.S_mo_201264
import Mathlib

open OMA.S_mo_201264

private lemma liePoisson_eq_det (x u v : Fin 3 → ℝ) :
    liePoisson x u v = Matrix.det (eulerMat x u v) := by
  unfold liePoisson dot3 cross3 eulerMat
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_201264.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Skew-symmetry, determinant identity, and coordinate Jacobi identity
    intro x u v i j k
    refine ⟨by unfold liePoisson dot3 cross3; simp; ring, liePoisson_eq_det x u v, ?_⟩
    dsimp only
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [dot3, cross3, Pi.single_apply] <;> ring
  · -- (2) Casimir invariance, rank 0 at 0 vs nonzero off 0, unique sphere radius
    intro x v
    refine ⟨by unfold liePoisson dot3 cross3; simp; ring,
      fun hx u w => by rw [hx]; unfold liePoisson dot3 cross3; simp,
      ?_, ?_⟩
    · intro hx
      have hex : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
        by_contra h; push Not at h
        exact hx (funext fun i => by fin_cases i <;> simp [h.1, h.2.1, h.2.2])
      rcases hex with h0 | h1 | h2
      · refine ⟨![0, 1, 0], ![0, 0, 1], ?_⟩
        unfold liePoisson dot3 cross3; simpa using h0
      · refine ⟨![0, 0, 1], ![1, 0, 0], ?_⟩
        unfold liePoisson dot3 cross3; simpa using h1
      · refine ⟨![1, 0, 0], ![0, 1, 0], ?_⟩
        unfold liePoisson dot3 cross3; simpa using h2
    · refine ⟨Real.sqrt (casimir x), ⟨Real.sqrt_nonneg _, (Real.sq_sqrt (by unfold casimir; positivity)).symm⟩, ?_⟩
      rintro r ⟨hr, heq⟩
      rw [heq, Real.sqrt_sq hr]
  · -- (3) SO(3) invariance of Casimir and Lie-Poisson bracket
    intro R x u v hRt hdet
    refine ⟨?_, ?_⟩
    · have hdot : ∀ a b : Fin 3 → ℝ,
          dotProduct (Matrix.mulVec R a) (Matrix.mulVec R b) = dotProduct a b := fun a b => by
        calc dotProduct (Matrix.mulVec R a) (Matrix.mulVec R b)
            = dotProduct (Matrix.vecMul a (Matrix.transpose R)) (Matrix.mulVec R b) := by
              rw [Matrix.vecMul_transpose]
          _ = dotProduct a (Matrix.mulVec (Matrix.transpose R) (Matrix.mulVec R b)) :=
              (Matrix.dotProduct_mulVec a (Matrix.transpose R) (Matrix.mulVec R b)).symm
          _ = dotProduct a (Matrix.mulVec (Matrix.transpose R * R) b) := by
              rw [Matrix.mulVec_mulVec]
          _ = dotProduct a b := by rw [hRt, Matrix.one_mulVec]
      have hcas : ∀ a : Fin 3 → ℝ, casimir a = dotProduct a a := fun a => by
        unfold casimir dotProduct; rw [Fin.sum_univ_three]; ring
      rw [hcas, hcas, hdot]
    · rw [liePoisson_eq_det, liePoisson_eq_det]
      have hmat : eulerMat (Matrix.mulVec R x) (Matrix.mulVec R u) (Matrix.mulVec R v) =
          eulerMat x u v * Matrix.transpose R := by
        ext i j
        fin_cases i <;>
          simp [eulerMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, mul_comm]
      rw [hmat, Matrix.det_mul, Matrix.det_transpose, hdet, mul_one]
  · -- (4) Euler rigid-body equations conserve both Casimir and kinetic energy
    intro I₀ I₁ I₂ x t _ _ _ h0 h1 h2
    refine ⟨?_, ?_⟩
    · have hd : HasDerivAt (fun s => (x s 0) ^ 2 + (x s 1) ^ 2 + (x s 2) ^ 2) 0 t :=
        (((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)).congr_deriv (by ring)
      exact hd.deriv
    · have hd : HasDerivAt
          (fun s => (1 / 2 : ℝ) * (I₀⁻¹ * (x s 0) ^ 2 + I₁⁻¹ * (x s 1) ^ 2 + I₂⁻¹ * (x s 2) ^ 2)) 0 t :=
        (((((h0.pow 2).const_mul I₀⁻¹).add ((h1.pow 2).const_mul I₁⁻¹)).add
          ((h2.pow 2).const_mul I₂⁻¹)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      exact hd.deriv
