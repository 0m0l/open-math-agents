import OMAStatements.S_mo_449468
import Mathlib
open MeasureTheory Filter Set Topology
open OMA.S_mo_449468
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449468.main) := by
  intro h
  let F := fun (c t : ℝ) => (∫ _x in (fun x : Phase 1 1 => c * ‖x‖^2) ⁻¹' Icc c (c+t), (1:ℝ) ∂volume) / t
  have allc (c : ℝ) (hc : 0 < c) : Tendsto (F c) (𝓝[>] 0) (𝓝 1) := by
    obtain ⟨μ, hp, _, hm⟩ := h 1 1 one_pos one_pos (fun x => c * ‖x‖^2) c (contDiff_const.mul (contDiff_id.norm_sq ℝ))
      ⟨EuclideanSpace.single 0 1, by simp⟩ (fun x hx hz => by
        have := congrArg (· x) (((hasFDerivAt_id x).norm_sq.const_mul c).fderiv.symm.trans hz)
        simp [real_inner_self_eq_norm_sq] at this
        aesop)
      ⟨c, hc, (isCompact_closedBall (0 : Phase 1 1) 2).of_isClosed_subset (isClosed_Icc.preimage (by fun_prop)) fun x hx => by
        rw [mem_closedBall_zero_iff]
        have : ‖x‖^2 ≤ 2 := le_of_mul_le_mul_left (by linarith [hx.2]) hc
        nlinarith [norm_nonneg x]⟩
    simpa [F] using hm (fun _ => 1) continuous_const ⟨1, by simp⟩
  have he (t : ℝ) : F 1 t = 2 * F 2 (2*t) := by
    have hs : ((fun x : Phase 1 1 => (1:ℝ) * ‖x‖^2) ⁻¹' Icc 1 (1+t)) = ((fun x : Phase 1 1 => 2 * ‖x‖^2) ⁻¹' Icc 2 (2+2*t)) := by
      ext x
      simp only [mem_preimage, mem_Icc]
      grind
    simp only [F]
    rw [hs]
    ring_nf
  have h3 : Tendsto (F 1) (𝓝[>] 0) (𝓝 (2*1)) := by
    rw [funext he]
    exact tendsto_const_nhds.mul ((allc 2 two_pos).comp (tendsto_iff_comap.2 (comap_mulLeft_nhdsGT_zero two_pos).ge))
  have := tendsto_nhds_unique (allc 1 one_pos) h3
  norm_num at this
