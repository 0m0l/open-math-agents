import OMAStatements.S_mo_500643
import Mathlib

/-!
Use the indicator of the half-radius ball. At each point of the
quarter-radius ball the potential dominates the inverse square kernel
on that smaller ball. Radial integration gives the divergent power -1.
-/

open scoped ENNReal in
open OMA.S_mo_500643 MeasureTheory Metric in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500643.main) := by
  rintro ⟨C, hC, h⟩
  let B := ball (0 : Plane) (1/2)
  let D := ball (0 : Plane) (1/4)
  let f := B.indicator (fun _ => (1 : ℂ))
  have mb : MeasurableSet B := measurableSet_ball
  have fb : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have nb : volume B ≠ 0 := (measure_ball_pos volume _ (by norm_num : (0 : ℝ) < 1/2)).ne'
  have lp (p : ℝ≥0∞) := (memLp_indicator_const (μ := volume) p mb (1 : ℂ) (Or.inr fb)).2
  have bound (x : Plane) (hx : f x ≠ 0) : ‖x‖ ^ 2 ≤ 1/4 := by
    have e : x ∈ B := by
      by_contra hn
      exact hx (Set.indicator_of_notMem hn _)
    have l : ‖x‖ < 1/2 := by simpa [B, mem_ball] using e
    nlinarith [norm_nonneg x]
  have est := h f (measurable_const.indicator mb) (lp ⊤)
    (fun x y hx hy => by linarith [bound x hx, bound y hy])
  have fg : (fun x => ‖f x‖ ^ 3) = B.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ B <;> simp [f, hx]
  rw [fg] at est
  have fin := est.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC
    (ENNReal.pow_lt_top (lp 3)))
    (memLp_indicator_const (μ := volume) 3 mb (1 : ℝ) (Or.inr fb)).2)
  have sup : essSup (potential f) volume ≠ ⊤ := by
    intro e
    rw [e, eLpNorm_indicator_const mb one_ne_zero ENNReal.one_ne_top] at fin
    simp [nb] at fin
  have nd : volume D ≠ 0 := (measure_ball_pos volume _ (by norm_num : (0 : ℝ) < 1/4)).ne'
  apply nd
  apply measure_mono_null _ (ae_iff.mp (ENNReal.ae_le_essSup (μ := volume) (potential f)))
  intro x hx le
  have hx' : ‖x‖ < 1/4 := by simpa [D, mem_ball] using hx
  have hi : IntegrableOn (fun y : Plane => 1 / ‖y‖ ^ 2) D := by
    refine ⟨(measurable_const.div (measurable_id.norm.pow_const 2)).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun y => by positivity)).mpr ?_⟩
    apply lt_of_le_of_lt _ (lt_of_le_of_lt le (lt_top_iff_ne_top.mpr sup))
    unfold potential
    apply le_trans _ (setLIntegral_le_lintegral D _)
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet D)] with y hy
    have hy' : ‖y‖ < 1/4 := by simpa [D, mem_ball] using hy
    have xy : x - y ∈ B := by
      simp only [B, mem_ball, dist_zero_right]
      linarith [norm_sub_le x y]
    simp [f, xy]
  have hr := (integrableOn_fun_norm_addHaar (volume : Measure Plane)
    (f := fun t : ℝ => 1 / t ^ 2) (r := 1/4)).mp hi
  have bad : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Set.Ioo 0 (1/4)) := by
    apply hr.congr_fun _ measurableSet_Ioo
    intro t ht
    simp only [Plane, finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub,
      pow_one, smul_eq_mul, Real.rpow_neg_one]
    field_simp [ht.1.ne']
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1/4)).mp bad
  exact lt_irrefl _ this
