import OMAStatements.S_mo_444314
import Mathlib

open OMA.S_mo_444314 Filter
open scoped NNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_444314.main := by
  intro X _ exterior R neck u z C hLip hC hdeep
  have disks : ∀ r : ℝ, ∀ᶠ i in atTop,
      r < (C i : ℝ) ∧
      r < Metric.infDist (u i (z i)) (exterior i) ∧
      Set.MapsTo (rescale (u i) (z i) (C i))
        (Metric.closedBall 0 r) (exterior i)ᶜ := by
    intro r
    filter_upwards [hC.eventually (eventually_gt_atTop r),
      hdeep.eventually (eventually_gt_atTop r)] with i hc hd
    refine ⟨hc, hd, ?_⟩
    intro w hw
    have hw' : ‖w‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hw
    have pos : 0 < (C i : ℝ) := lt_of_le_of_lt (norm_nonneg w) (hw'.trans_lt hc)
    let v := z i + w / ((C i : ℝ) : ℂ)
    have hv : dist v (z i) = ‖w‖ / (C i : ℝ) := by
      rw [dist_eq_norm]
      dsimp [v]
      rw [add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_of_nonneg pos.le]
    have inside : v ∈ Metric.closedBall (z i) 1 := by
      rw [Metric.mem_closedBall, hv, div_le_iff₀ pos, one_mul]
      exact hw'.trans hc.le
    -- The rescaling cancels the Lipschitz constant on this disk.
    change u i v ∉ exterior i
    intro hout
    apply hd.not_ge
    calc
      Metric.infDist (u i (z i)) (exterior i) ≤ dist (u i (z i)) (u i v) :=
        Metric.infDist_le_dist_of_mem hout
      _ ≤ (C i : ℝ) * dist (z i) v :=
        (hLip i).dist_le_mul _ (Metric.mem_closedBall_self zero_le_one) _ inside
      _ = ‖w‖ := by rw [dist_comm, hv, mul_div_cancel₀ _ pos.ne']
      _ ≤ r := hw'
  refine ⟨disks, ?_⟩
  intro a bubble hlim
  rintro _ ⟨w, rfl⟩
  apply isClosed_range_inl.mem_of_tendsto (hlim w)
  filter_upwards [disks ‖w‖] with i hi
  have hw := hi.2.2 (show w ∈ Metric.closedBall 0 ‖w‖ by
    simp only [Metric.mem_closedBall, dist_zero_right, le_refl])
  rw [splitView, dif_pos hw]
  exact ⟨_, rfl⟩
