import OMAStatements.S_mo_470318

open OMA.S_mo_470318 Filter Topology

namespace MO470318

noncomputable def hh (s u : ℝ) : ℝ := Real.exp (-u ^ 2 / (2 * s))

noncomputable def AA (s ε x : ℝ) : ℝ := ∫ y in (-ε)..ε, hh s (y - x)

lemma hh_cont (s : ℝ) : Continuous (hh s) := by
  unfold hh; fun_prop

lemma hh_pos (s u : ℝ) : 0 < hh s u := Real.exp_pos _

lemma AA_eq (s ε x : ℝ) : AA s ε x = ∫ u in (-ε - x)..(ε - x), hh s u := by
  unfold AA
  exact intervalIntegral.integral_comp_sub_right (hh s) x

lemma AA_pos (s ε x : ℝ) (hε : 0 < ε) : 0 < AA s ε x := by
  unfold AA
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact ((hh_cont s).comp (by fun_prop : Continuous fun y : ℝ => y - x)).intervalIntegrable _ _
  · intro y _; exact hh_pos s _
  · linarith

lemma AA_hasDeriv (s ε x : ℝ) :
    HasDerivAt (AA s ε) (hh s (-ε - x) - hh s (ε - x)) x := by
  have hP : ∀ v, HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, hh s t) (hh s v) v := fun v =>
    ((hh_cont s).integral_hasStrictDerivAt 0 v).hasDerivAt
  have h1 : HasDerivAt (fun z : ℝ => ∫ t in (0 : ℝ)..(ε - z), hh s t) (hh s (ε - x) * (-1)) x := by
    simpa using (hP (ε - x)).comp_const_sub ε x
  have h2 : HasDerivAt (fun z : ℝ => ∫ t in (0 : ℝ)..(-ε - z), hh s t) (hh s (-ε - x) * (-1)) x := by
    simpa using (hP (-ε - x)).comp_const_sub (-ε) x
  have h3 := h1.sub h2
  have hfun : AA s ε = fun z => (∫ t in (0 : ℝ)..(ε - z), hh s t) - ∫ t in (0 : ℝ)..(-ε - z), hh s t := by
    funext z
    rw [AA_eq]
    exact (intervalIntegral.integral_interval_sub_left ((hh_cont s).intervalIntegrable _ _)
      ((hh_cont s).intervalIntegrable _ _)).symm
  rw [hfun]
  refine h3.congr_deriv ?_
  ring

lemma first_moment (s ε x : ℝ) (hs : 0 < s) :
    ∫ y in (-ε)..ε, (y - x) * hh s (y - x) = s * (hh s (-ε - x) - hh s (ε - x)) := by
  have hd : ∀ y ∈ Set.uIcc (-ε) ε, HasDerivAt (fun y : ℝ => -s * hh s (y - x))
      ((y - x) * hh s (y - x)) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => -(y - x) ^ 2 / (2 * s)) (-(y - x) / s) y := by
      have := ((((hasDerivAt_id y).sub_const x).pow 2).neg).div_const (2 * s)
      refine this.congr_deriv ?_
      field_simp
      simp
    have h2 := h1.exp
    have h3 := h2.const_mul (-s)
    refine h3.congr_deriv ?_
    unfold hh
    field_simp
  have hint : IntervalIntegrable (fun y : ℝ => (y - x) * hh s (y - x)) MeasureTheory.volume (-ε) ε := by
    apply Continuous.intervalIntegrable
    unfold hh; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

noncomputable def DD (ε : ℝ) : ℝ := ∫ y in (-ε)..ε, Real.exp (-y ^ 2 / 2)

lemma DD_pos (ε : ℝ) (hε : 0 < ε) : 0 < DD ε := by
  unfold DD
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (by fun_prop : Continuous fun y : ℝ => Real.exp (-y ^ 2 / 2)).intervalIntegrable _ _
  · intro y _; exact Real.exp_pos _
  · linarith

lemma F_eq (ε x t : ℝ) : F ε x t = (1 / Real.sqrt (1 - t) * AA (1 - t) ε x) / DD ε := by
  unfold F AA hh DD
  rw [intervalIntegral.integral_const_mul]

lemma G_eq (ε x t : ℝ) (ht : t < 1) (hε : 0 < ε) :
    G ε x t = (hh (1 - t) (-ε - x) - hh (1 - t) (ε - x)) / AA (1 - t) ε x := by
  have hs : 0 < 1 - t := by linarith
  set K : ℝ := (1 / Real.sqrt (1 - t)) / DD ε with hK
  have hK0 : K ≠ 0 := by
    have := DD_pos ε hε
    have : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr hs
    positivity
  have hfun : (fun z => F ε z t) = fun z => K * AA (1 - t) ε z := by
    funext z
    rw [F_eq, hK]
    ring
  have hA := AA_pos (1 - t) ε x hε
  unfold G
  rw [hfun, deriv_const_mul _ (AA_hasDeriv (1 - t) ε x).differentiableAt, (AA_hasDeriv (1 - t) ε x).deriv,
    show F ε x t = K * AA (1 - t) ε x from congrFun hfun x]
  field_simp

lemma moment_bound (s ε x : ℝ) (hε : 0 < ε) :
    |∫ y in (-ε)..ε, y * hh s (y - x)| ≤ ε * AA s ε x := by
  have h1 : ‖∫ y in (-ε)..ε, y * hh s (y - x)‖ ≤ ∫ y in (-ε)..ε, ε * hh s (y - x) := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by linarith : -ε ≤ ε)
    · refine Filter.Eventually.of_forall ?_
      intro y hy
      rw [Set.mem_Ioc] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hh_pos s _)]
      apply mul_le_mul_of_nonneg_right _ (hh_pos s _).le
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    · apply Continuous.intervalIntegrable
      unfold hh; fun_prop
  rw [intervalIntegral.integral_const_mul] at h1
  simpa [AA] using h1

lemma drift_bound (ε x t : ℝ) (ht : t < 1) (hε : 0 < ε) :
    |G ε x t + x / (1 - t)| ≤ ε / (1 - t) := by
  have hs : 0 < 1 - t := by linarith
  have hA := AA_pos (1 - t) ε x hε
  have hfm := first_moment (1 - t) ε x hs
  have hsplit : ∫ y in (-ε)..ε, (y - x) * hh (1 - t) (y - x)
      = (∫ y in (-ε)..ε, y * hh (1 - t) (y - x)) - x * AA (1 - t) ε x := by
    have hi1 : IntervalIntegrable (fun y : ℝ => y * hh (1 - t) (y - x)) MeasureTheory.volume (-ε) ε := by
      apply Continuous.intervalIntegrable
      unfold hh; fun_prop
    have hi2 : IntervalIntegrable (fun y : ℝ => x * hh (1 - t) (y - x)) MeasureTheory.volume (-ε) ε := by
      apply Continuous.intervalIntegrable
      unfold hh; fun_prop
    have : (fun y : ℝ => (y - x) * hh (1 - t) (y - x))
        = fun y => y * hh (1 - t) (y - x) - x * hh (1 - t) (y - x) := by
      funext y; ring
    rw [this, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
    rfl
  have hG : G ε x t + x / (1 - t) =
      (∫ y in (-ε)..ε, y * hh (1 - t) (y - x)) / ((1 - t) * AA (1 - t) ε x) := by
    rw [G_eq ε x t ht hε]
    have hdiff : hh (1 - t) (-ε - x) - hh (1 - t) (ε - x) =
        ((∫ y in (-ε)..ε, y * hh (1 - t) (y - x)) - x * AA (1 - t) ε x) / (1 - t) := by
      rw [← hsplit, hfm]; field_simp
    rw [hdiff]
    field_simp
    ring
  rw [hG, abs_div, abs_of_pos (mul_pos hs hA), div_le_div_iff₀ (mul_pos hs hA) hs]
  have := moment_bound (1 - t) ε x hε
  nlinarith [mul_pos hs hA]

end MO470318

open MO470318 in
theorem OMA.solution : type_of% @OMA.S_mo_470318.main := by
  intro T hT
  refine ⟨fun ε hε x t _ htT => drift_bound ε x t (by linarith) hε, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hT1 : 0 < 1 - T := by linarith
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ * (1 - T) by positivity)] with ε hε p hp
  obtain ⟨hp0, hp1⟩ := hp
  have h1 := drift_bound ε p.1 p.2 (by linarith) hε.1
  have h2 : ε / (1 - p.2) ≤ ε / (1 - T) :=
    div_le_div_of_nonneg_left hε.1.le hT1 (by linarith)
  have h3 : ε / (1 - T) < δ := by
    rw [div_lt_iff₀ hT1]; linarith [hε.2]
  rw [Real.dist_eq]
  have : -p.1 / (1 - p.2) - G ε p.1 p.2 = -(G ε p.1 p.2 + p.1 / (1 - p.2)) := by ring
  rw [this, abs_neg]
  linarith
