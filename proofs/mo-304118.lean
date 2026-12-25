import OMAStatements.S_mo_304118

open OMA.S_mo_304118

theorem OMA.solution : type_of% @OMA.S_mo_304118.main := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  change (J ^ 2 = -1 ∧ _ ∧ ∃ φ : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ,
    Function.Injective φ ∧ φ Complex.I = J) ∧ _ ∧ _
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · ext r c
    fin_cases r <;> fin_cases c <;>
      norm_num [J, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · intro A
    constructor
    · intro h
      have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
      have h₂ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
      simp [J, Matrix.mul_apply, Fin.sum_univ_two] at h₁ h₂
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h₁, h₂⟩
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  · let φ : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ :=
      { toFun := fun z => !![z.re, -z.im; z.im, z.re]
        map_zero' := by
          ext r c
          fin_cases r <;> fin_cases c <;> simp
        map_one' := by
          ext r c
          fin_cases r <;> fin_cases c <;> norm_num [Matrix.one_apply]
        map_add' := by
          intro z w
          ext r c
          fin_cases r <;> fin_cases c <;> simp [Complex.add_re, Complex.add_im] <;> ring
        map_mul' := by
          intro z w
          ext r c
          fin_cases r <;> fin_cases c <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring }
    refine ⟨φ, ?_, ?_⟩
    · intro z w h
      apply Complex.ext
      · simpa [φ] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
      · simpa [φ] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) h
    · simp [φ, J]
  · intro K EndE _ _ _ t i ht
    exact ⟨i.injective, fun _ _ h => ht h⟩
  · intro p _ D hp hD
    have hne : (D : ZMod p) ≠ 0 := by
      simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hD
    exact ⟨legendreSym.eq_one_or_neg_one p hne, legendreSym.eq_one_iff p hne⟩
