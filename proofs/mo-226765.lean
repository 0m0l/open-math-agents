import OMAStatements.S_mo_226765
import Mathlib
open Filter MeasureTheory Topology Set
theorem OMA.solution : type_of% @OMA.S_mo_226765.main := by
  let b : ContDiffBump (1/2 : ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  have hs {y : ℝ} (hy : b y ≠ 0) : 1/4 < y ∧ y < 3/4 := by
    have h := Function.mem_support.2 hy
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h
    change -(1/4 : ℝ) < y - 1/2 ∧ y - 1/2 < 1/4 at h
    constructor <;> linarith
  have hd (m : ℕ) {y : ℝ} (hy : y ∉ Icc (1/4 : ℝ) (3/4)) : iteratedDeriv m (b : ℝ → ℝ) y = 0 := by
    simpa [iteratedDeriv_const] using ((show (b : ℝ → ℝ) =ᶠ[𝓝 y] fun _ => 0 from (isClosed_Icc.isOpen_compl.eventually_mem hy).mono fun t ht => by_contra fun hn => ht ⟨(hs hn).1.le, (hs hn).2.le⟩).iteratedDeriv m).eq_of_nhds
  have hZ (n : ℤ) : b n = 0 := by_contra fun hn => by
    obtain ⟨h1, h2⟩ := hs hn
    have : (0 : ℝ) < n := by linarith
    have : (n : ℝ) < 1 := by linarith
    norm_cast at *; omega
  have hp : 0 < ∫ t : ℝ, b t := b.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero b.hasCompactSupport (fun _ => b.nonneg) (by rw [b.one_of_mem_closedBall (x := 1/2) (by simpa using b.rIn_pos.le)]; norm_num)
  refine ⟨fun z _ => b z, fun _ => b.contDiff, fun m => ?_, fun m x => ⟨tendsto_const_nhds.congr' ((eventually_gt_atTop (3/4 : ℝ)).mono fun z hz => by simp [hd m fun h => hz.not_ge h.2]), tendsto_const_nhds.congr' ((eventually_lt_atBot (1/4 : ℝ)).mono fun z hz => by simp [hd m fun h => hz.not_ge h.1])⟩, fun x => by simp [hZ], fun x => intervalIntegral_tendsto_integral (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport) tendsto_neg_atTop_atBot tendsto_id, fun x => ⟨by simpa [hZ] using hp.ne, ?_⟩⟩
  · obtain ⟨C, hC⟩ := ((b.contDiff (n := m)).continuous_iteratedDeriv m le_rfl).bounded_above_of_compact_support (HasCompactSupport.intro isCompact_Icc fun y hy => hd m hy)
    exact ⟨C, fun _ z => by simpa using hC z⟩
  have hi : (∫ t in (0:ℝ)..1, b t) = ∫ t : ℝ, b t := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by_contra fun hn => hy ⟨by linarith [hs hn], by linarith [hs hn]⟩
  simp only [show b 0 = 0 by simpa using hZ 0, show b 1 = 0 by simpa using hZ 1, hd _ (y := 0) (by norm_num), hd _ (y := 1) (by norm_num), sub_self, mul_zero, Finset.sum_const_zero, zero_div, add_zero, hi]
  exact fun hh => hp.ne' (tendsto_nhds_unique tendsto_const_nhds hh)
