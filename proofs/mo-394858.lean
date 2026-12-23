import OMAStatements.S_mo_394858
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394858.main) := by
  intro h
  have hlin : LinearIndependent ℚ ![(1 : ℝ), Real.sqrt 2] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_contra hne
    have ht : t ≠ 0 := by aesop
    apply irrational_sqrt_two
    refine ⟨-s / t, ?_⟩
    have h2 : (s : ℝ) + (t : ℝ) * Real.sqrt 2 = 0 := by aesop
    push_cast
    field_simp
    linarith
  have halg : ∀ i, IsAlgebraic ℚ (![(1 : ℝ), Real.sqrt 2] i) := by
    intro i
    fin_cases i
    · exact isAlgebraic_one
    · refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, ?_, ?_⟩
      · intro h0
        have := congrArg (Polynomial.coeff · 2) h0
        simp [Polynomial.coeff_X_pow] at this
      · simp
  have hfin := h 2 (by norm_num) ![(1 : ℝ), Real.sqrt 2] (1 / 2) hlin halg (by norm_num)
  apply Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational irrational_sqrt_two
  refine (hfin.image (fun r => r 1)).subset ?_
  intro x hx
  refine ⟨![1, x], ⟨x.den, ![(x.den : ℤ), x.num], x.den_pos, ?_⟩, rfl⟩
  have hexp : (1 + 1 / ((2 : ℕ) : ℝ) + 1 / 2 : ℝ) = (2 : ℕ) := by norm_num
  intro i
  fin_cases i
  · simp_all
  · refine ⟨?_, ?_⟩
    · simp [Rat.cast_def]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hexp, Real.rpow_natCast]
      grind
