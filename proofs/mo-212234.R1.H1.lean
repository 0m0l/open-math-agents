import OMAReductions.R_mo_212234_R1

namespace Mo212234MomentQ30

open MeasureTheory Set OMA.S_mo_212234

theorem absInt (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) :
    ∫ u in a..b, |u| = (a ^ 2 + b ^ 2) / 2 := by
  have hi : ∀ p q : ℝ, IntervalIntegrable (fun u : ℝ => |u|) volume p q :=
    fun p q => continuous_abs.intervalIntegrable p q
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a 0) (hi 0 b)]
  have h1 : ∫ u in a..0, |u| = ∫ u in a..0, -u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le ha] at hu
    exact abs_of_nonpos hu.2
  have h2 : ∫ u in (0 : ℝ)..b, |u| = ∫ u in (0 : ℝ)..b, u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hb] at hu
    exact abs_of_nonneg hu.1
  rw [h1, h2, intervalIntegral.integral_neg, integral_id, integral_id]
  ring

theorem innerInt (c : ℝ) (hc1 : -(1 / 2) ≤ c) (hc2 : c ≤ 1 / 2) :
    ∫ x in (0 : ℝ)..1, |x - 1 / 2 + c| = 1 / 4 + c ^ 2 := by
  have he : (∫ x in (0 : ℝ)..1, |x - 1 / 2 + c|) = ∫ x in (0 : ℝ)..1, |x + (c - 1 / 2)| := by
    congr 1
    funext x
    congr 1
    ring
  rw [he, intervalIntegral.integral_comp_add_right (fun u : ℝ => |u|)]
  rw [absInt _ _ (by linarith) (by linarith)]
  ring

theorem moment : OMA.R_mo_212234_R1.H1 := by
  intro t ht
  obtain ⟨ht0, ht1⟩ := ht
  unfold affineMoment
  have hcongr : ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, |x - 1 / 2 + t * (y - 1 / 2)| =
      ∫ y in (0 : ℝ)..1, (1 / 4 + t ^ 2 * (y - 1 / 2) ^ 2) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    obtain ⟨hy0, hy1⟩ := hy
    simp only
    rw [innerInt (t * (y - 1 / 2)) (by nlinarith) (by nlinarith)]
    ring
  rw [hcongr]
  have hsq : ∫ y in (0 : ℝ)..1, (y - 1 / 2) ^ 2 = 1 / 12 := by
    rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ 2)]
    rw [integral_pow]
    norm_num
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hsq]
  norm_num
  ring

end Mo212234MomentQ30

theorem OMA.solution : OMA.R_mo_212234_R1.H1 :=
  Mo212234MomentQ30.moment
