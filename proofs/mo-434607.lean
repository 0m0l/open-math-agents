import OMAStatements.S_mo_434607
import Mathlib

open Filter OMA.S_mo_434607

private lemma det_fin4 (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.succAbove_zero, Fin.succAbove]
  have h1 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  have h2 : ((-1 : ℝ) ^ (2 : ℕ)) = 1 := by norm_num
  have h3 : ((-1 : ℝ) ^ (3 : ℕ)) = -1 := by norm_num
  simp [h1, h2, h3, Fin.castSucc, Fin.lt_def]; ring

theorem OMA.solution : type_of% @OMA.S_mo_434607.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Standard contact form on S^3
    intro x u v w
    refine ⟨?_, ?_⟩
    · intro hx
      simp only [dot4, Fin.sum_univ_four] at hx
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [dot4, Fin.sum_univ_four, alphaStdVec, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
      · simp only [dot4, Fin.sum_univ_four, alphaStdVec, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; linarith
      · simp only [alphaStd, alphaStdVec, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; linarith
      · intro hv
        simp only [dot4, Fin.sum_univ_four] at hv
        simp only [dalphaStd, alphaStdVec, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; linarith
    · rw [det_fin4]
      simp only [contactVol, alphaStd, dalphaStd, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring
  · -- (2) Reflection, swap, and Hopf S^1 symmetries
    intro x u v w θ
    have hrefl_mv : ∀ y : Fin 4 → ℝ, reflMat.mulVec y = ![y 0, y 1, y 2, -y 3] := by
      intro y; ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, reflMat]
    have hswap_mv : ∀ y : Fin 4 → ℝ, swapMat.mulVec y = ![y 2, y 3, y 0, y 1] := by
      intro y; ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, swapMat]
    have hhopf_mv : ∀ y : Fin 4 → ℝ, (hopfMat θ).mulVec y =
        ![Real.cos θ * y 0 - Real.sin θ * y 1,
          Real.sin θ * y 0 + Real.cos θ * y 1,
          Real.cos θ * y 2 - Real.sin θ * y 3,
          Real.sin θ * y 2 + Real.cos θ * y 3] := by
      intro y; ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hopfMat] <;> ring
    have htrig := Real.sin_sq_add_cos_sq θ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [det_fin4]; simp [reflMat]
    · simp [hrefl_mv, dot4, Fin.sum_univ_four]
    · rw [det_fin4]
      simp only [hrefl_mv, contactVol, alphaStd, dalphaStd, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring
    · rw [det_fin4]; simp [swapMat]
    · simp [hswap_mv, dot4, Fin.sum_univ_four]; ring
    · simp [hswap_mv, alphaStd]; ring
    · simp [hswap_mv, dalphaStd]; ring
    · rw [det_fin4]; simp only [hopfMat, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (Real.sin θ ^ 2 + Real.cos θ ^ 2 + 1) * htrig
    · simp only [hhopf_mv, dot4, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3) * htrig
    · simp only [hhopf_mv, alphaStd, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (-x 1 * u 0 + x 0 * u 1 - x 3 * u 2 + x 2 * u 3) * htrig
    · simp only [hhopf_mv, dalphaStd, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination 2 * (u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2) * htrig
    · intro j
      have hfn : (fun s => (hopfMat s).mulVec x j) = fun s =>
          ![Real.cos s * x 0 - Real.sin s * x 1,
            Real.sin s * x 0 + Real.cos s * x 1,
            Real.cos s * x 2 - Real.sin s * x 3,
            Real.sin s * x 2 + Real.cos s * x 3] j := by
        ext s; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hopfMat] <;> ring
      rw [hfn]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, alphaStdVec,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      · exact (((Real.hasDerivAt_cos 0).mul_const (x 0)).sub ((Real.hasDerivAt_sin 0).mul_const (x 1))).congr_deriv (by simp)
      · exact (((Real.hasDerivAt_sin 0).mul_const (x 0)).add ((Real.hasDerivAt_cos 0).mul_const (x 1))).congr_deriv (by simp)
      · exact (((Real.hasDerivAt_cos 0).mul_const (x 2)).sub ((Real.hasDerivAt_sin 0).mul_const (x 3))).congr_deriv (by simp)
      · exact (((Real.hasDerivAt_sin 0).mul_const (x 2)).add ((Real.hasDerivAt_cos 0).mul_const (x 3))).congr_deriv (by simp)
  · -- (3) Overtwisted contact form density in cylindrical coordinates
    intro r
    have hdens : ∀ ρ : ℝ, otVolDensity ρ = ρ + (1 / 2 : ℝ) * Real.sin (2 * ρ) := fun ρ => by
      simp only [otVolDensity, Real.sin_two_mul]
      linear_combination ρ * Real.sin_sq_add_cos_sq ρ
    have hsin_gt : ∀ u : ℝ, 0 < u → -u < Real.sin u := by
      intro u hu
      by_cases h1 : u ≤ 1
      · have hpos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu (by linarith [Real.two_le_pi])
        linarith
      · linarith [Real.neg_one_le_sin u]
    refine ⟨hdens r, ?_, ?_, by simp [Real.sin_pi], ?_⟩
    · intro hr; rw [hdens r]; linarith [hsin_gt (2 * r) (by linarith)]
    · have h1 : Tendsto (fun ρ : ℝ => Real.sin (2 * ρ) / (2 * ρ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hd : HasDerivAt (fun ρ : ℝ => Real.sin (2 * ρ)) 2 0 :=
          ((Real.hasDerivAt_sin (2 * 0)).comp 0 ((hasDerivAt_id' 0).const_mul 2)).congr_deriv (by simp)
        have hsl : Tendsto (fun ρ : ℝ => Real.sin (2 * ρ) / ρ) (nhdsWithin 0 {0}ᶜ) (nhds 2) := by
          simpa [Real.sin_zero, smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero
        have hm := hsl.mono_left (nhdsWithin_mono 0 fun ρ hρ => (Set.mem_Ioi.mp hρ).ne')
        have hdiv : Tendsto (fun ρ : ℝ => Real.sin (2 * ρ) / ρ / 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          convert hm.div_const 2 using 1; norm_num
        refine hdiv.congr' ?_
        filter_upwards with ρ; ring
      have hlim : Tendsto (fun ρ : ℝ => (1 / 2 : ℝ) + (1 / 2 : ℝ) * (Real.sin (2 * ρ) / (2 * ρ)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (h1.const_mul (1 / 2 : ℝ))
        convert h using 1; norm_num
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      have hne : ρ ≠ 0 := (Set.mem_Ioi.mp hρ).ne'
      rw [hdens ρ]; field_simp [hne]
    · intro hr hlt; exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hr hlt)
