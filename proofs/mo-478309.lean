import OMAStatements.S_mo_478309
import Mathlib
open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_478309.main := by
  intro A B P _ _ _ _ _ F g hF hg h0 η hη
  refine ⟨?_, fun a r hr ha => ?_⟩
  · obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := fun s (p : A × B) => dist (F (p.1, p.2, s)) (g p.1) < η) fun p _ => (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa [h0] using hη))
    exact ⟨d / 2, by positivity, fun a b s hs => hd' (by simpa [Real.dist_eq] using (by linarith : |s| < d)) (a, b) trivial⟩
  filter_upwards [(isCompact_univ.prod isCompact_Icc).eventually_forall_of_forall_eventually (x₀ := a) (P := fun a' (p : B × ℝ) => dist (F (a', p.1, p.2)) (g a') < η) fun p hp => (isOpen_lt (by fun_prop) continuous_const).mem_nhds (ha p.1 p.2 (abs_le.2 hp.2))] with a' h b s hs
  exact h (b, s) ⟨trivial, abs_le.1 (by linarith)⟩
