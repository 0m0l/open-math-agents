import OMAStatements.S_mo_394858

open Polynomial (X C)

-- adapted from `isIntegral_sqrt_nat` in proofs/mo-86573.lean
private lemma sqrt_nat_integral (p : ℕ) : IsIntegral ℚ (Real.sqrt (p : ℝ)) := by
  refine ⟨X ^ 2 - C (p : ℚ), Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
  simp [Real.sq_sqrt (Nat.cast_nonneg p)]

/-- Dirichlet approximation to \(\sqrt{2}\), together with exact approximation to
\(1\), gives infinitely many pairs at exponent two. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394858.main) := by
  intro h
  let a : Fin 2 → ℝ := ![1, Real.sqrt 2]
  have ha : LinearIndependent ℚ a := by
    change LinearIndependent ℚ ![(1 : ℝ), Real.sqrt 2]
    rw [LinearIndependent.pair_iff' one_ne_zero]
    intro c hc
    exact irrational_sqrt_two.ne_rat c (by simpa [Rat.smul_def] using hc.symm)
  have halg (i : Fin 2) : IsAlgebraic ℚ (a i) := by
    fin_cases i
    · exact isAlgebraic_one
    · simpa [a] using (sqrt_nat_integral 2).isAlgebraic
  have hfinite := h 2 (by decide) a (1 / 2) ha halg (by norm_num)
  let f (r : ℚ) : Fin 2 → ℚ := ![1, r]
  have hf : Function.Injective f := by
    intro r s hrs
    simpa [f] using congrFun hrs 1
  have hi := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational irrational_sqrt_two
  refine (hi.image hf.injOn) (hfinite.subset ?_)
  rintro _ ⟨r, hr, rfl⟩
  have hr' : |Real.sqrt 2 - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2 := hr
  have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
  refine ⟨r.den, ![(r.den : ℤ), r.num], r.pos, ?_⟩
  have he : (1 + 1 / ((2 : ℕ) : ℝ) + 1 / 2 : ℝ) = 2 := by norm_num
  intro i
  rw [he, Real.rpow_two]
  fin_cases i
  · simp [a, f, hden]
  · exact ⟨Rat.cast_def r, hr'.le⟩
