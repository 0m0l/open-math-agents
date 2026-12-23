-- Upstream: statements/mo-177149.lean (declaration OMA.S_mo_177149.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_177149
import Mathlib

open OMA.S_mo_177149

theorem OMA.solution : type_of% @OMA.S_mo_177149.main := by
  intro E _ _
  have key : ∀ P : E →L[ℝ] E, P.comp P = P → P ≠ 0 → (1 : ℝ) ≤ ‖P‖ := by
    intro P hP h0
    have hpos : 0 < ‖P‖ := norm_pos_iff.mpr h0
    have : ‖P‖ ≤ ‖P‖ * ‖P‖ := by
      calc ‖P‖ = ‖P.comp P‖ := by rw [hP]
        _ ≤ ‖P‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le _ _
    nlinarith
  refine ⟨key, fun P hP => ?_, fun P B hP hne hB => ?_⟩
  · intro Q
    have hQ : Q.comp Q = Q := by
      ext x
      have := congrArg (fun L : E →L[ℝ] E => L x) hP
      simp only [Q, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.id_apply, map_sub] at this ⊢
      rw [this]; abel
    refine ⟨hQ, fun hne => key Q hQ ?_⟩
    intro h0
    apply hne
    have : ContinuousLinearMap.id ℝ E - P = 0 := h0
    exact (sub_eq_zero.mp this).symm
  · obtain ⟨m, hm⟩ := hne
    exact (key (P m) (hP m) hm).trans (hB m)
