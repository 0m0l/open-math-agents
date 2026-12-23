import OMAStatements.S_mo_451732
import Mathlib

-- Problem: mo-451732
-- Upstream: https://mathoverflow.net/questions/451732
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Filter Set
open scoped Topology


namespace OMA.Aux_mo_451732
open OMA.S_mo_451732 Real

lemma ranges (n : ℕ) {a : ℝ} (h : a ∈ Ioo 0 (angleEnd n)) :
    0 < a ∧ a ≤ (n + 1 : ℝ) * a ∧ (n + 1 : ℝ) * a + a < π := by
  obtain ⟨ha,hb⟩ := h
  unfold angleEnd at hb
  have := (lt_div_iff₀ (by positivity : (0 : ℝ) < n + 2)).mp hb
  exact ⟨ha, by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha.le], by linarith⟩

lemma sp {x : ℝ} (hx : 0 ≤ x) (hp : x < π) : 0 < sinc x := by
  rcases hx.eq_or_lt with rfl | h
  · simp
  rw [sinc_of_ne_zero h.ne']
  exact div_pos (sin_pos_of_pos_of_lt_pi h hp) h

lemma cover (n : ℕ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : ∃ a, IsAngle n x a := by
  have he : 0 < angleEnd n := by unfold angleEnd; positivity
  have hπ : (n + 2 : ℝ) * angleEnd n = π := by
    unfold angleEnd
    field_simp
  have hc : ContinuousOn (coordinate n) (Icc 0 (angleEnd n)) := by
    unfold coordinate
    apply ContinuousOn.div
    · exact (continuous_sinc.comp (continuous_const.mul continuous_id)).continuousOn.pow _
    · exact continuous_sinc.continuousOn.mul
        ((continuous_sinc.comp (continuous_const.mul continuous_id)).continuousOn.pow _)
    intro a ha
    have h₁ := mul_le_mul_of_nonneg_left ha.2 (by positivity : (0 : ℝ) ≤ n + 1)
    have h₂ : a ≤ (n + 1 : ℝ) * a := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha.1]
    exact (mul_pos (sp ha.1 (by linarith)) (pow_pos (sp (ha.1.trans h₂) (by linarith)) _)).ne'
  have h0 : coordinate n 0 = 1 := by simp [coordinate]
  have h1 : coordinate n (angleEnd n) = 0 := by
    simp [coordinate, hπ, sinc_of_ne_zero pi_pos.ne']
  obtain ⟨a,ha,heq⟩ := intermediate_value_Icc' he.le hc
    (show x ∈ Icc _ _ from ⟨h1.le.trans hx.1.le, hx.2.le.trans h0.ge⟩)
  refine ⟨a, ⟨ha.1.lt_of_ne ?_, ha.2.lt_of_ne ?_⟩, heq⟩
  · rintro rfl
    linarith [hx.2]
  · intro e
    rw [e,h1] at heq
    exact hx.1.ne heq

lemma bound (n : ℕ) (a : ℝ) (h : a ∈ Ioo 0 (angleEnd n)) :
    0 ≤ weight n a ∧ weight n a ≤ 2 / ((n : ℝ) + 2) := by
  obtain ⟨ha,hab,hp⟩ := ranges n h
  set b := (n + 1 : ℝ) * a
  have sa := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have sb := sin_pos_of_pos_of_lt_pi (ha.trans_le hab) (by linarith)
  have hs : sin a ≤ sin b := by
    rcases le_total b (π / 2) with hb | hb
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hb hab
    rw [← sin_pi_sub b]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  unfold weight
  rw [show (n + 2 : ℝ) * a = b + a by unfold b; ring]
  constructor
  · exact div_nonneg (mul_nonneg sa.le (sin_pos_of_pos_of_lt_pi (by linarith) hp).le)
      (mul_pos pi_pos sb).le
  have hu : sin (b + a) ≤ 2 * sin b := by
    rw [sin_add]
    nlinarith [mul_le_mul_of_nonneg_left (cos_le_one a) sb.le,
      mul_le_mul_of_nonneg_right (cos_le_one b) sa.le]
  have hv : sin a * (n + 2 : ℝ) ≤ π :=
    (mul_le_mul_of_nonneg_right (sin_le ha.le) (by positivity : (0 : ℝ) ≤ n + 2)).trans
      (by unfold b at hp; linarith)
  rw [div_le_div_iff₀ (mul_pos pi_pos sb) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ sin a * (n + 2 : ℝ) by positivity),
    mul_le_mul_of_nonneg_right hv sb.le]


lemma small (t : ℝ) : Tendsto (fun n : ℕ => plotAngle n t) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

lemma uniform : TendstoUniformly weightedDensity (fun _ => 0) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(small 2).eventually (gt_mem_nhds hε)] with n hn
  intro x
  rw [Real.dist_eq, zero_sub, abs_neg]
  unfold weightedDensity
  split
  · next h =>
      have hw := bound n _ (Classical.choose_spec h.2).1
      rw [abs_of_nonneg hw.1]
      exact hw.2.trans_lt hn
  · simpa

lemma power (t : ℝ) (ht : t ∈ Ioo 0 π) :
    Tendsto (fun n : ℕ => (sinc t / sinc (t - plotAngle n t)) ^ (n + 1))
      atTop (𝓝 (exp (t * cos t / sin t - 1))) := by
  have hp := ht.1
  have hs := sin_pos_of_pos_of_lt_pi hp ht.2
  have hd := ((hasDerivAt_sin t).log hs.ne').sub ((hasDerivAt_id' t).log hp.ne')
  have hn : Tendsto (fun n : ℕ => -plotAngle n t) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (small t).neg, Eventually.of_forall ?_⟩
    intro n
    exact neg_ne_zero.mpr (show plotAngle n t ≠ 0 by unfold plotAngle; positivity)
  have hb : Tendsto (fun n : ℕ => t - plotAngle n t) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub (small t)
  have h := (hb.mul (hd.tendsto_slope_zero.comp hn)).rexp
  rw [show t * (cos t / sin t - 1 / t) = t * cos t / sin t - 1 by field_simp] at h
  apply h.congr'
  filter_upwards [hb.eventually (Ioo_mem_nhds hp ht.2)] with n hm
  set a := plotAngle n t
  have ha : 0 < a := by unfold a plotAngle; positivity
  have he : t - a = (n + 1 : ℝ) * a := by unfold a plotAngle; field_simp; ring
  have hsb := sin_pos_of_pos_of_lt_pi hm.1 hm.2
  simp only [Function.comp_apply, Pi.sub_apply, smul_eq_mul, ← sub_eq_add_neg]
  rw [← exp_log (div_pos (sp hp.le ht.2) (sp hm.1.le hm.2)), ← exp_nat_mul]
  congr 1
  rw [log_div (sp hp.le ht.2).ne' (sp hm.1.le hm.2).ne',
    sinc_of_ne_zero hp.ne', sinc_of_ne_zero hm.1.ne',
    log_div hs.ne' hp.ne', log_div hsb.ne' hm.1.ne']
  push_cast
  rw [show plotAngle n t = a from rfl]
  rw [← mul_assoc, he]
  field_simp
  ring


lemma plots (t : ℝ) (ht : t ∈ Ioo 0 π) :
    Tendsto (fun n : ℕ => (coordinate n (plotAngle n t), plotScale n * weight n (plotAngle n t)))
        atTop (𝓝 (sinc t * exp (t * cos t / sin t - 1), exp 1 * t / π)) := by
  have hp := ht.1
  have hs := sin_pos_of_pos_of_lt_pi hp ht.2
  have ha : Tendsto (fun n : ℕ => sinc (plotAngle n t)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_sinc.tendsto 0).comp (small t)
  have he (n : ℕ) : (n + 2 : ℝ) * plotAngle n t = t := by unfold plotAngle; field_simp
  have hf (n : ℕ) : (n + 1 : ℝ) * plotAngle n t = t - plotAngle n t := by
    linarith [he n]
  apply Tendsto.prodMk_nhds
  · have h := ((tendsto_const_nhds (x := sinc t)).mul (power t ht)).div ha one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards with n
    unfold coordinate
    rw [Pi.div_apply, he, hf, div_pow, pow_succ (sinc t) (n + 1)]
    ring
  · have hb : Tendsto (fun n : ℕ => sin (t - plotAngle n t)) atTop (𝓝 (sin t)) := by
      exact (continuous_sin.tendsto t).comp (show Tendsto (fun n : ℕ => t - plotAngle n t) atTop (𝓝 t) by simpa using (tendsto_const_nhds (x := t)).sub (small t))
    have hc : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1)) atTop (𝓝 (exp 1)) := by
      simpa [Function.comp_def] using (Real.tendsto_one_add_div_pow_exp 1).comp (tendsto_add_atTop_nat 1)
    have h := (((hc.mul ha).mul (tendsto_const_nhds (x := t))).mul
      (tendsto_const_nhds (x := sin t))).div ((tendsto_const_nhds (x := π)).mul hb)
        (mul_pos pi_pos hs).ne'
    rw [mul_one, mul_div_mul_right _ _ hs.ne'] at h
    apply h.congr'
    filter_upwards with n
    unfold plotScale weight
    have hpos : 0 < plotAngle n t := by unfold plotAngle; positivity
    rw [Pi.div_apply, he, hf, sinc_of_ne_zero hpos.ne']
    have eq : t / plotAngle n t = (n + 2 : ℝ) := (div_eq_iff hpos.ne').mpr (he n).symm
    rw [← eq]
    ring

end OMA.Aux_mo_451732

open OMA.Aux_mo_451732

theorem OMA.solution : type_of% @OMA.S_mo_451732.main := by
  exact ⟨cover, bound, uniform, plots⟩
