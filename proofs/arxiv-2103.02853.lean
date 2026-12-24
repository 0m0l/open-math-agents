import OMAStatements.S_arxiv_2103_02853

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory OMA.S_arxiv_2103_02853

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_02853.main := by
  intro Ω _ μ _ d X α β N hα hβ hN h
  obtain ⟨hm, hb, h1, h2, h3⟩ := h
  have ht : 0 < tot α β := by
    unfold tot
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => (hα i).le) hβ
  have he : 0 < epsN α β N := by unfold epsN; positivity
  have bounded {F : Ω → ℝ} (hf : Measurable F) (hF : ∀ w, F w ∈ Set.Icc (0 : ℝ) 1) :
      Integrable F μ :=
    ((memLp_top_of_bound hf.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (hF w).1]
        exact (hF w).2)).mono_exponent (show (1 : ENNReal) ≤ ⊤ from le_top)).integrable le_rfl
  have hi (i) := bounded (hm i) (hb i)
  have hij (i j) : Integrable (fun w => X i w * X j w) μ :=
    bounded ((hm i).mul (hm j)) fun w =>
      ⟨mul_nonneg (hb i w).1 (hb j w).1,
        mul_le_one₀ (hb i w).2 (hb j w).1 (hb j w).2⟩
  have hijk (i j l) : Integrable (fun w => X i w * X j w * X l w) μ :=
    bounded (((hm i).mul (hm j)).mul (hm l)) fun w =>
      ⟨mul_nonneg (mul_nonneg (hb i w).1 (hb j w).1) (hb l w).1,
        mul_le_one₀ (mul_le_one₀ (hb i w).2 (hb j w).1 (hb j w).2) (hb l w).1 (hb l w).2⟩
  have mean (i) : ∫ w, X i w - rr α β i ∂μ = 0 := by
    rw [integral_sub (hi i) (integrable_const _), h1]
    simp [rr]
  have eps : epsN α β N = (1 / N) / tot α β := by rw [epsN, div_div]
  have second (i j) :
      ∫ w, (X i w - rr α β i) * (X j w - rr α β j) ∂μ =
        epsN α β N * rr α β i * ((if i = j then 1 else 0) - rr α β j) / (1 + epsN α β N) := by
    simp (disch := solve_by_elim [Integrable.sub, Integrable.mul_const, Integrable.const_mul,
      integrable_const]) only [sub_mul, mul_sub, integral_sub, integral_mul_const, integral_const_mul,
        integral_const, probReal_univ, one_smul]
    rw [h2, h1, h1, eps]
    unfold rr
    by_cases hEq : i = j
    all_goals
      simp only [hEq, if_true, if_false]
      field_simp [hN.ne', ht.ne', show tot α β + 1 / N ≠ 0 by positivity,
        show 1 + (1 / N) / tot α β ≠ 0 by positivity]
      ring
  refine ⟨second, ?_, ?_⟩
  · intro i j l
    have expand (w : Ω) :
        (X i w - rr α β i) * (X j w - rr α β j) * (X l w - rr α β l) =
          X i w * X j w * X l w - X i w * X j w * rr α β l -
          X i w * X l w * rr α β j - X j w * X l w * rr α β i +
          X i w * (rr α β j * rr α β l) + X j w * (rr α β i * rr α β l) +
          X l w * (rr α β i * rr α β j) - rr α β i * rr α β j * rr α β l := by ring
    have a := hijk i j l
    have b := (hij i j).mul_const (rr α β l)
    have c := (hij i l).mul_const (rr α β j)
    have d' := (hij j l).mul_const (rr α β i)
    have e := (hi i).mul_const (rr α β j * rr α β l)
    have f' := (hi j).mul_const (rr α β i * rr α β l)
    have g := (hi l).mul_const (rr α β i * rr α β j)
    have ab := a.sub b
    have abc := ab.sub c
    have abcd := abc.sub d'
    have abcde := abcd.add e
    have abcdef := abcde.add f'
    have abcdefg := abcdef.add g
    simp only [expand]
    have linear0 := integral_sub abcdefg (integrable_const (rr α β i * rr α β j * rr α β l))
    simp only [Pi.add_apply, Pi.sub_apply] at linear0
    rw [linear0]
    have linear1 := integral_add abcdef g
    simp only [Pi.add_apply, Pi.sub_apply] at linear1
    rw [linear1]
    have linear2 := integral_add abcde f'
    simp only [Pi.add_apply, Pi.sub_apply] at linear2
    rw [linear2]
    have linear3 := integral_add abcd e
    simp only [Pi.sub_apply] at linear3
    rw [linear3]
    have linear4 := integral_sub abc d'
    simp only [Pi.sub_apply] at linear4
    rw [linear4]
    have linear5 := integral_sub ab c
    simp only [Pi.sub_apply] at linear5
    rw [linear5]
    have linear6 := integral_sub a b
    rw [linear6]
    simp only [integral_mul_const, integral_const, probReal_univ, one_smul, h3, h2, h1, eps, rr]
    rw [show 2 / N = 2 * (1 / N) by ring]
    have hD1 : tot α β + 1 / N ≠ 0 := by positivity
    have hD2 : tot α β + 2 * (1 / N) ≠ 0 := by positivity
    by_cases hij' : i = j
    · subst j
      by_cases hil' : i = l
      · subst l
        simp
        field_simp [hN.ne', ht.ne', hD1, hD2]
        ring
      · simp [hil']
        field_simp [hN.ne', ht.ne', hD1, hD2]
        ring
    · by_cases hil' : i = l
      · subst l
        simp [hij', Ne.symm hij']
        field_simp [hN.ne', ht.ne', hD1, hD2]
        ring
      · by_cases hjl' : j = l
        · subst l
          simp [hij']
          field_simp [hN.ne', ht.ne', hD1, hD2]
          ring
        · simp [hij', hil', hjl']
          field_simp [hN.ne', ht.ne', hD1, hD2]
          ring
  · intro i E hE
    let f : Ω → ℝ := fun w => X i w - rr α β i
    have hf : Integrable f μ := (hi i).sub (integrable_const _)
    have hadd := integral_add_compl hE hf
    rw [show (∫ w, f w ∂μ) = 0 from mean i] at hadd
    have hcomp : (∫ w in E, f w ∂μ) = -(∫ w in Eᶜ, f w ∂μ) := by linarith
    have hr0 : 0 ≤ rr α β i := by exact (div_pos (hα i) ht).le
    have hr1 : rr α β i ≤ 1 := by
      apply (div_le_iff₀ ht).2
      unfold tot
      have hs : α i ≤ ∑ k : Fin d, α k :=
        Finset.single_le_sum (fun k _ => (hα k).le) (Finset.mem_univ i)
      linarith
    have hfbound (w) : ‖f w‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      dsimp [f]
      exact ⟨by linarith [(hb i w).1], by linarith [(hb i w).2]⟩
    have hfmem : MemLp f (ENNReal.ofReal 2) (μ.restrict Eᶜ) :=
      (memLp_top_of_bound hf.aestronglyMeasurable.restrict 1
        (Filter.Eventually.of_forall hfbound)).mono_exponent le_top
    have hsq : Integrable (fun w => f w ^ 2) μ := by
      have hp : Integrable (fun w => (X i w - rr α β i) * (X i w - rr α β i)) μ := by
        simp only [sub_mul, mul_sub]
        exact (((hij i i).sub ((hi i).const_mul _)).sub
          (((hi i).mul_const _).sub (integrable_const _)))
      simpa [pow_two, f] using hp
    have hvar : (∫ w, f w ^ 2 ∂μ) ≤ epsN α β N := by
      simp only [f, pow_two]
      rw [second]
      simp only [if_true, eq_self]
      apply (div_le_iff₀ (by positivity)).2
      have hr : rr α β i * (1 - rr α β i) ≤ 1 :=
        mul_le_one₀ hr1 (sub_nonneg.mpr hr1) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hr he.le]
    have hs := integral_mul_norm_le_Lp_mul_Lq
      (p := 2) (q := 2) (by norm_num [Real.holderConjugate_iff])
      hfmem (memLp_const (1 : ℝ))
    simp only [norm_one, integral_const, smul_eq_mul,
      Real.norm_eq_abs, Real.rpow_two, sq_abs, one_pow, mul_one, measureReal_restrict_apply_univ, ← Real.sqrt_eq_rpow] at hs
    rw [hcomp, abs_neg]
    refine abs_integral_le_integral_abs.trans (hs.trans ?_)
    gcongr
    exact (setIntegral_le_integral hsq (Filter.Eventually.of_forall fun w => sq_nonneg (f w))).trans hvar
