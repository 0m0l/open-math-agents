import OMAStatements.S_arxiv_2610_04944

open OMA.S_arxiv_2610_04944 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04944.main := by
  have hpos : ∀ u : ℝ, 0 < 1 + u ^ 2 := fun u => by positivity
  have hg : Continuous (fun u : ℝ => u ^ 2 * (u - 1) / (1 + u ^ 2)) :=
    ((continuous_id.pow 2).mul (continuous_id.sub continuous_const)).div
      (continuous_const.add (continuous_id.pow 2)) (fun u => (hpos u).ne')
  have hderiv : ∀ t, HasDerivAt potential (120 * (t ^ 2 * (t - 1) / (1 + t ^ 2))) t := by
    intro t
    exact ((hg.integral_hasStrictDerivAt 1 t).hasDerivAt).const_mul 120
  have hdp : deriv potential = fun t => 120 * (t ^ 2 * (t - 1) / (1 + t ^ 2)) :=
    funext fun t => (hderiv t).deriv
  have hdd : ∀ t : ℝ, HasDerivAt (deriv potential)
      (120 * (1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2)) t := by
    intro t
    rw [hdp]
    have h := ((((hasDerivAt_id t).pow 2).mul ((hasDerivAt_id t).sub_const 1)).div
      (((hasDerivAt_id t).pow 2).const_add 1) (hpos t).ne').const_mul 120
    refine h.congr_deriv ?_
    have := (hpos t).ne'
    simp only [id_eq, Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply,
      Nat.cast_ofNat]
    norm_num
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_, fun t => ⟨?_, hderiv t, hdd t, ?_⟩⟩
  · simp [potential]
  · unfold potential
    rw [intervalIntegral.integral_symm]
    have hmono : ∫ x in (0 : ℝ)..1, (x ^ 3 - x ^ 2) ≤
        ∫ x in (0 : ℝ)..1, x ^ 2 * (x - 1) / (1 + x ^ 2) := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (((continuous_id.pow 3).sub (continuous_id.pow 2)).intervalIntegrable _ _)
        (hg.intervalIntegrable _ _)
      intro x hx
      have h1 : x ^ 2 * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (by linarith [hx.2])
      show x ^ 3 - x ^ 2 ≤ x ^ 2 * (x - 1) / (1 + x ^ 2)
      rw [le_div_iff₀ (hpos x)]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ x ^ 4)
        (by linarith [hx.2] : x - 1 ≤ 0)]
    have hval : ∫ x in (0 : ℝ)..1, (x ^ 3 - x ^ 2) = -1 / 12 := by
      rw [intervalIntegral.integral_sub (f := fun x : ℝ => x ^ 3) (g := fun x : ℝ => x ^ 2)
        ((continuous_id.pow 3).intervalIntegrable _ _)
        ((continuous_id.pow 2).intervalIntegrable _ _), integral_pow, integral_pow]
      norm_num
    linarith
  · rw [hdp]; simp
  · rw [hdp]; simp
  · unfold potential
    rcases le_or_gt 1 t with h | h
    · have : 0 ≤ ∫ u in (1 : ℝ)..t, u ^ 2 * (u - 1) / (1 + u ^ 2) := by
        apply intervalIntegral.integral_nonneg h
        intro u hu
        have : 0 ≤ u - 1 := by linarith [hu.1]
        positivity
      linarith
    · rw [intervalIntegral.integral_symm]
      have : 0 ≤ ∫ u in t..1, -(u ^ 2 * (u - 1) / (1 + u ^ 2)) := by
        apply intervalIntegral.integral_nonneg h.le
        intro u hu
        have : u - 1 ≤ 0 := by linarith [hu.2]
        have : u ^ 2 * (u - 1) / (1 + u ^ 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) this)
            (hpos u).le
        linarith
      rw [intervalIntegral.integral_neg] at this
      linarith
  · rw [(hdd t).deriv]
    have hD : 0 < (1 + t ^ 2) ^ 2 := by positivity
    have hr1 : (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ hD]; nlinarith [sq_nonneg (t - 1), sq_nonneg t, sq_nonneg (t ^ 2)]
    have hr2 : -2 ≤ (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2 := by
      rw [le_div_iff₀ hD]; nlinarith [sq_nonneg (t + 1), sq_nonneg t, sq_nonneg (t ^ 2)]
    rw [abs_le]
    constructor <;> linarith
