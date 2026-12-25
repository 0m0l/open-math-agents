import OMAStatements.S_mo_304118
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_304118.main := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> norm_num [J]
    · intro A
      constructor
      · intro h
        have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
        have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
        simp only [Matrix.mul_apply, Fin.sum_univ_two, J, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h00 h01
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hd, ho⟩
        ext i j
        simp only [Matrix.mul_apply, Fin.sum_univ_two, J, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        fin_cases i <;> fin_cases j <;> simp_all <;> ring
    · let φ : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ :=
        { toFun := fun z ↦ !![z.re, -z.im; z.im, z.re]
          map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
          map_mul' := fun z w ↦ by
            ext i j
            rw [Matrix.mul_apply, Fin.sum_univ_two]
            fin_cases i <;> fin_cases j <;>
              simp [Complex.mul_re, Complex.mul_im] <;> ring
          map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
          map_add' := fun z w ↦ by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Complex.add_re, Complex.add_im] <;> ring }
      refine ⟨φ, fun z w h ↦ ?_, by ext i j; fin_cases i <;> fin_cases j <;> simp [φ, J]⟩
      have hre := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
      have him := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) h
      simp [φ] at hre him
      exact Complex.ext hre him
  · intro K EndE _ _ _ t i ht
    exact ⟨i.injective, fun f g h ↦ ht h⟩
  · intro p hp D hp2 hnd
    have hne0 : (D : ZMod p) ≠ 0 := by
      intro h0
      exact hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h0)
    have hvals := legendreSym.eq_one_or_neg_one p hne0
    have hsq := (legendreSym.eq_one_iff p hne0)
    exact ⟨hvals, hsq⟩
