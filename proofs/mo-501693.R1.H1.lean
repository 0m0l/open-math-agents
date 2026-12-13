import OMAReductions.R_mo_501693_R1

-- Step mo-501693.R1.H1: X ~ N(0, A) with A = [[1, 1/2], [1/2, 1]] and L x = (x₀, -x₁).
-- Then L X has covariance B = [[1, -1/2], [-1/2, 1]], A - B = [[0, 1], [1, 0]] is unitary (norm 1),
-- and |L x|² = |x|² pointwise, so the two sums of squares have the same law.

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace OMA.M501693

noncomputable def s : Fin 2 → ℝ := ![1, -1]

noncomputable def Lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 (fun i => s i * x i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp; ring

noncomputable def L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap Lin

lemma L_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : L x i = s i * x i := rfl

noncomputable def A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]

noncomputable def B : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1 / 2; -1 / 2, 1]

noncomputable def M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 0, Real.sqrt 3 / 2]

lemma A_psd : A.PosSemidef := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hA : A = M.conjTranspose * M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, M, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
  rw [hA]
  exact Matrix.posSemidef_conjTranspose_mul_self M

end OMA.M501693

open OMA.M501693 in
theorem OMA.solution : OMA.R_mo_501693_R1.H1 := by
  unfold OMA.R_mo_501693_R1.H1 OMA.S_mo_501693.SpectralCounterexample
  have hA : A.PosSemidef := A_psd
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) => x) (multivariateGaussian 0 A) :=
    IsGaussian.memLp_two_id.integrable one_le_two
  refine ⟨multivariateGaussian 0 A, L, inferInstance, inferInstance, inferInstance, ?_, ?_,
    A, B, ?_, ?_, ?_, ?_⟩
  · exact integral_id_multivariateGaussian
  · have h := L.integral_comp_comm hint
    rw [h, integral_id_multivariateGaussian, map_zero]
  · intro i
    fin_cases i <;> simp [A, B]
  · intro i j
    refine ⟨covariance_eval_multivariateGaussian hA i j, ?_⟩
    simp only [L_apply]
    rw [covariance_const_mul_left (X := fun x : EuclideanSpace ℝ (Fin 2) => x i),
      covariance_const_mul_right (Y := fun x : EuclideanSpace ℝ (Fin 2) => x j),
      covariance_eval_multivariateGaussian hA i j]
    fin_cases i <;> fin_cases j <;> simp [s, A, B] <;> norm_num
  · have hU : A - B = !![0, 1; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_num
    rw [hU]
    apply CStarRing.norm_of_mem_unitary
    rw [Unitary.mem_iff]
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
  · congr 1
    funext x
    simp [L_apply, s, Fin.sum_univ_two]
