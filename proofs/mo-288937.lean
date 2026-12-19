import OMAStatements.S_mo_288937
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_288937.main := by
  rintro ⟨f, a, -, hpos, hsm, -, -, hint⟩
  obtain ⟨z, hz1, hz2⟩ := hint ((1 / 4 : ℝ) : ℂ) (by rw [Complex.ofReal_re]; norm_num)
    (by rw [Complex.ofReal_re]; norm_num)
  have hfc : ContinuousOn f (Set.Ioi 0) := by
    have := (hsm 0).continuousOn
    exact this
  have key : ∀ x : ℝ, (f x : ℂ) * Complex.exp (((1 / 4 : ℝ) : ℂ) *
      ((∫ t in (1 : ℝ)..x, f t ^ 2 : ℝ) : ℂ)) =
      ((f x * Real.exp ((1 / 4 : ℝ) * ∫ t in (1 : ℝ)..x, f t ^ 2) : ℝ) : ℂ) := by
    intro x
    push_cast
    rfl
  simp only [key, intervalIntegral.integral_ofReal] at hz1 hz2
  have h1 := (Complex.continuous_re.tendsto z).comp hz1
  have h2 := (Complex.continuous_re.tendsto (-z)).comp hz2
  simp only [Function.comp_def, Complex.ofReal_re] at h1 h2
  have gpos : ∀ x : ℝ, 0 < x → 0 < f x * Real.exp ((1 / 4 : ℝ) * ∫ t in (1 : ℝ)..x, f t ^ 2) :=
    fun x hx => mul_pos (hpos x hx) (Real.exp_pos _)
  -- left side
  have hz_nonneg : 0 ≤ z.re := by
    refine ge_of_tendsto h1 ?_
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
    filter_upwards [hmem] with ε hε
    exact intervalIntegral.integral_nonneg hε.2.le
      (fun u hu => (gpos u (lt_of_lt_of_le hε.1 hu.1)).le)
  -- right side
  have gcont : ∀ R : ℝ, 1 ≤ R → ContinuousOn
      (fun x : ℝ => f x * Real.exp ((1 / 4 : ℝ) * ∫ t in (1 : ℝ)..x, f t ^ 2)) (Set.Icc 1 R) := by
    intro R hR
    have hsub : Set.Icc (1 : ℝ) R ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le one_pos hx.1
    have hf2 : ContinuousOn (fun t : ℝ => f t ^ 2) (Set.Icc 1 R) := (hfc.mono hsub).pow 2
    have hF : ContinuousOn (fun x : ℝ => ∫ t in (1 : ℝ)..x, f t ^ 2) (Set.Icc 1 R) := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
        (f := fun t : ℝ => f t ^ 2) (a := 1) (b := R)
        (by rw [Set.uIcc_of_le hR]; exact hf2.integrableOn_Icc)
      rwa [Set.uIcc_of_le hR] at this
    exact (hfc.mono hsub).mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hF))
  have gint : ∀ p q : ℝ, 1 ≤ p → p ≤ q → IntervalIntegrable
      (fun x : ℝ => f x * Real.exp ((1 / 4 : ℝ) * ∫ t in (1 : ℝ)..x, f t ^ 2))
      MeasureTheory.volume p q := by
    intro p q hp hpq
    exact ((gcont q (hp.trans hpq)).mono
      (Set.Icc_subset_Icc_left hp)).intervalIntegrable_of_Icc hpq
  have hc : 0 < ∫ x in (1 : ℝ)..2, f x * Real.exp ((1 / 4 : ℝ) * ∫ t in (1 : ℝ)..x, f t ^ 2) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (gint 1 2 le_rfl one_le_two)
      (fun x hx => gpos x (lt_trans one_pos hx.1)) one_lt_two
  have hz_neg : (∫ x in (1 : ℝ)..2, f x * Real.exp ((1 / 4 : ℝ) * ∫ t in (1 : ℝ)..x, f t ^ 2))
      ≤ (-z).re := by
    refine ge_of_tendsto h2 ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    rw [← intervalIntegral.integral_add_adjacent_intervals (gint 1 2 le_rfl one_le_two)
      (gint 2 R one_le_two hR)]
    have : 0 ≤ ∫ x in (2 : ℝ)..R, f x * Real.exp ((1 / 4 : ℝ) * ∫ t in (1 : ℝ)..x, f t ^ 2) :=
      intervalIntegral.integral_nonneg hR
        (fun u hu => (gpos u (lt_of_lt_of_le two_pos hu.1)).le)
    linarith
  rw [Complex.neg_re] at hz_neg
  linarith
