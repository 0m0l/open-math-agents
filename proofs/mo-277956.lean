import OMAStatements.S_mo_277956
import Mathlib

open Set Real OMA.S_mo_277956

private theorem integ {c : ℝ} (hc : 0 < c) :
    MeasureTheory.IntegrableOn (fun t : ℝ => exp (-t) / t) (Ioi c) := by
  refine ((integrableOn_exp_neg_Ioi c).div_const c).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have : t ≠ 0 := by have := mem_Ioi.1 ht; linarith
    exact ((continuous_exp.comp continuous_neg).continuousAt.div continuousAt_id this).continuousWithinAt
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall ?_)
    intro t ht
    have ht' : c < t := ht
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (exp_pos _) (by linarith))]
    exact div_le_div_of_nonneg_left (exp_pos _).le hc ht'.le

private theorem E1_eq {x : ℝ} (hx : 0 < x) : E1 x = E1 1 - ∫ t in (1 : ℝ)..x, exp (-t) / t := by
  unfold E1
  rw [← intervalIntegral.integral_interval_add_Ioi (integ hx) (integ one_pos),
    intervalIntegral.integral_symm]
  ring

private theorem E1_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt E1 (-(exp (-x) / x)) x := by
  have hcont : ContinuousOn (fun t : ℝ => exp (-t) / t) (Ioi 0) := by
    intro t ht
    have : t ≠ 0 := ne_of_gt ht
    exact ((continuous_exp.comp continuous_neg).continuousAt.div continuousAt_id this).continuousWithinAt
  have hii : IntervalIntegrable (fun t : ℝ => exp (-t) / t) MeasureTheory.volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    apply hcont.mono
    intro t ht
    rcases Set.mem_uIcc.1 ht with h | h
    · exact mem_Ioi.2 (by linarith [h.1])
    · exact mem_Ioi.2 (by linarith [h.1])
  have h := intervalIntegral.integral_hasDerivAt_right hii
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hcont.continuousAt (Ioi_mem_nhds hx))
  have h2 := (hasDerivAt_const x (E1 1)).sub h
  simp only [zero_sub] at h2
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact E1_eq hy

private theorem E1_le {x : ℝ} (hx : 0 < x) : E1 x ≤ exp (-x) / x := by
  unfold E1
  rw [← integral_exp_neg_Ioi x, ← MeasureTheory.integral_div]
  refine MeasureTheory.setIntegral_mono_on (integ hx) ((integrableOn_exp_neg_Ioi x).div_const x)
    measurableSet_Ioi ?_
  intro t ht
  exact div_le_div_of_nonneg_left (exp_pos _).le hx (le_of_lt ht)

private theorem hh {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => y * E1 y) (E1 x - exp (-x)) x := by
  refine ((hasDerivAt_id x).mul (E1_deriv hx)).congr_deriv ?_
  simp only [id_eq, one_mul]
  field_simp
  ring

private theorem hg {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => E1 y - exp (-y)) (-(exp (-x) / x) + exp (-x)) x := by
  refine ((E1_deriv hx).sub (HasDerivAt.exp (hasDerivAt_neg x))).congr_deriv ?_
  ring

private theorem gneg {x : ℝ} (hx : 1 < x) : E1 x - exp (-x) < 0 := by
  have h1 := E1_le (by linarith : (0 : ℝ) < x)
  have h2 : exp (-x) / x < exp (-x) := div_lt_self (exp_pos _) hx
  linarith

private theorem ganti : StrictAntiOn (fun y => E1 y - exp (-y)) (Ioc 0 1) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 1)
  · intro x hx
    exact (hg hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact (hg hx.1).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have : exp (-x) < exp (-x) / x := by
      rw [lt_div_iff₀ hx.1]
      nlinarith [exp_pos (-x), hx.2]
    linarith

private theorem le_one {x : ℝ} (hx : E1 x = exp (-x)) : x ≤ 1 := by
  by_contra h
  have := gneg (not_le.1 h)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_277956.main := by
  refine ⟨?_, ?_⟩
  · intro x₀ hx₀ h₀ x hx
    have h1 := le_one h₀
    have hmono : MonotoneOn (fun y => y * E1 y) (Ioc 0 x₀) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 x₀)
      · intro y hy
        exact (hh hy.1).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Ioc] at hy
        exact (hh hy.1).hasDerivWithinAt
      · intro y hy
        rw [interior_Ioc] at hy
        have := ganti ⟨hy.1, by linarith [hy.2]⟩ ⟨hx₀, h1⟩ hy.2
        simp only at this
        linarith
    have hanti : AntitoneOn (fun y => y * E1 y) (Ici x₀) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici x₀)
      · intro y hy
        exact (hh (lt_of_lt_of_le hx₀ hy)).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        exact (hh (lt_trans hx₀ hy)).hasDerivWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have hy' : x₀ < y := hy
        rcases le_or_gt y 1 with hy1 | hy1
        · have := ganti ⟨hx₀, h1⟩ ⟨lt_trans hx₀ hy', hy1⟩ hy'
          simp only at this
          linarith
        · exact (gneg hy1).le
    rcases le_or_gt x x₀ with hle | hlt
    · exact hmono ⟨hx, hle⟩ ⟨hx₀, le_rfl⟩ hle
    · exact hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hlt.le) hlt.le
  · intro x₀ x₁ hx₀ hx₁ h₀ h₁
    apply ganti.injOn ⟨hx₀, le_one h₀⟩ ⟨hx₁, le_one h₁⟩
    simp only [h₀, h₁, sub_self]
