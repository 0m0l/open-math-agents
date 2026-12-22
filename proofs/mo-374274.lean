import OMAStatements.S_mo_374274
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem x214w7_p1 (R M : ℝ) (hR : 0 ≤ R) (φ : ℝ → ℝ)
    (h0 : ∀ x : ℝ, R < |x| → φ x = 0) (hb : ∀ x : ℝ, |φ x| ≤ M) :
    |∫ x : ℝ, φ x| ≤ 2 * R * M := by
  have he : ∫ x in Set.Icc (-R) R, φ x = ∫ x : ℝ, φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    apply h0
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rw [lt_abs]; rcases hx with h | h
    · right; linarith
    · left; exact h
  rw [← he, ← Real.norm_eq_abs]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (-R) R) (f := φ)
    (C := M) (by simp) (fun x _ => by rw [Real.norm_eq_abs]; exact hb x)
  rw [Real.volume_real_Icc_of_le (by linarith)] at this
  linarith

theorem x214w7_p2 (R : ℝ) (hR : 0 < R) (f : ℝ → ℝ) (hd : Differentiable ℝ f)
    (hc : Continuous (deriv f)) (h0 : ∀ x : ℝ, R ≤ |x| → f x = 0) :
    ∫ x : ℝ, deriv f x = 0 := by
  have hz : ∀ x : ℝ, R < |x| → deriv f x = 0 := by
    intro x hx
    have hev : f =ᶠ[nhds x] fun _ => (0:ℝ) := by
      have hopen : IsOpen {y : ℝ | R < |y|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact h0 y (le_of_lt hy)
    rw [hev.deriv_eq]; simp
  have he : ∫ x in Set.Icc (-R) R, deriv f x = ∫ x : ℝ, deriv f x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    apply hz
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rw [lt_abs]; rcases hx with h | h
    · right; linarith
    · left; exact h
  rw [← he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  rw [h0 R (by rw [abs_of_pos hR]), h0 (-R) (by rw [abs_neg, abs_of_pos hR])]
  simp

theorem x214w7_p3 (K : Set ℝ) (hK : IsCompact K) :
    ∃ (φ : ℝ → ℝ), Continuous φ ∧
        (∃ R : ℝ, ∀ x : ℝ, R < |x| → φ x = 0) ∧
        (∀ x ∈ K, φ x = 0) ∧
        (∫ x : ℝ, φ x) ≠ 0 := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  set c : ℝ := max r 0 + 2 with hcdef
  have hc2 : 2 ≤ c := by have := le_max_right r 0; linarith
  set φ : ℝ → ℝ := fun x => max 0 (1 - |x - c|) with hφ
  have hcont : Continuous φ :=
    continuous_const.max (continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const)))
  have hout : ∀ x : ℝ, c + 1 < |x| → φ x = 0 := by
    intro x hx
    simp only [hφ]
    apply max_eq_left
    have : |x| - |c| ≤ |x - c| := abs_sub_abs_le_abs_sub x c
    rw [abs_of_pos (by linarith : (0:ℝ) < c)] at this
    linarith
  refine ⟨φ, hcont, ⟨c + 1, hout⟩, ?_, ?_⟩
  · intro x hx
    have hx' := hr hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx'
    simp only [hφ]
    apply max_eq_left
    have : |c| - |x| ≤ |x - c| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub c x
    rw [abs_of_pos (by linarith : (0:ℝ) < c)] at this
    have := le_max_left r 0
    linarith
  · apply ne_of_gt
    have hsupp : HasCompactSupport φ := by
      apply HasCompactSupport.intro (isCompact_closedBall (0:ℝ) (c + 1))
      intro x hx
      apply hout
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
      exact hx
    have hint : Integrable φ := hcont.integrable_of_hasCompactSupport hsupp
    rw [integral_pos_iff_support_of_nonneg (show (0 : ℝ → ℝ) ≤ φ from fun x => le_max_left _ _) hint]
    apply hcont.isOpen_support.measure_pos (μ := volume)
    refine ⟨c, ?_⟩
    simp [hφ]

theorem OMA.solution : type_of% @OMA.S_mo_374274.main :=
  ⟨fun R M hR _ φ _ h0 hb => x214w7_p1 R M hR φ h0 hb, x214w7_p2, x214w7_p3⟩
