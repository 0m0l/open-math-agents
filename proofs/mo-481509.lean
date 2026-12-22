import OMAStatements.S_mo_481509

open OMA.S_mo_481509
open Matrix WithLp
open scoped BigOperators MatrixOrder

theorem OMA.solution : type_of% @OMA.S_mo_481509.main := by
  classical
  intro n W hW
  let x : Fin n → EuclideanSpace ℝ (Fin 1) := fun i => toLp 2 (fun _ => (i.val : ℝ))
  have hx : Function.Injective x := by
    intro i j h
    have he := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) h
    change (i.val : ℝ) = (j.val : ℝ) at he
    exact Fin.ext (by exact_mod_cast he)
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => -(W i j * ‖x i - x j‖ ^ 2)
  have hA : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [A, Matrix.of_apply, star_trivial]
    rw [hW.apply i j, norm_sub_rev]
  let r : ℝ := ∑ i, |hA.eigenvalues i|
  have hle : A ≤ algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) r := by
    apply le_algebraMap_of_spectrum_le _ hA.isSelfAdjoint
    intro z hz
    rw [hA.spectrum_real_eq_range_eigenvalues] at hz
    obtain ⟨i, rfl⟩ := hz
    exact (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (hA.eigenvalues j)) (Finset.mem_univ i))
  let M : Matrix (Fin n) (Fin n) ℝ := algebraMap ℝ _ r - A
  have hM : 0 ≤ M := Matrix.nonneg_iff_posSemidef.mpr (Matrix.le_iff.mp hle)
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  let μ : Fin n → EuclideanSpace ℝ (Fin n) := fun i => toLp 2 (fun k => B k i)
  refine ⟨μ, x, hx, ?_⟩
  intro i j hij
  have hnorm : ‖x i - x j‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx.ne hij)))
  apply (eq_div_iff hnorm).mpr
  have hentry := congrArg (fun C : Matrix (Fin n) (Fin n) ℝ => C i j) hB
  change M i j = (star B * B) i j at hentry
  simp only [M, Matrix.sub_apply, Matrix.algebraMap_matrix_apply, if_neg hij, A,
    Matrix.of_apply, sub_neg_eq_add, zero_add, Matrix.mul_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial] at hentry
  rw [hentry]
  simp [μ, PiLp.inner_apply, Real.inner_apply, PiLp.toLp_apply, mul_comm]
