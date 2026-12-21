import OMAStatements.S_mo_444314

open OMA.S_mo_444314
open Filter
open scoped NNReal Topology

namespace OMA.P_mo_444314

lemma rescaled_distance {X : Type} [MetricSpace X] {u : ℂ → X} {z w : ℂ}
    {C : ℝ≥0} (hLip : LipschitzOnWith C u (Metric.closedBall z 1))
    (hC : 0 < (C : ℝ)) (hw : ‖w‖ ≤ (C : ℝ)) :
    dist (u z) (rescale u z C w) ≤ ‖w‖ := by
  let p := z + w / ((C : ℝ) : ℂ)
  have hp : dist p z = ‖w‖ / (C : ℝ) := by
    dsimp [p]
    rw [dist_eq_norm, add_sub_cancel_left, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hC.le]
  have hz : z ∈ Metric.closedBall z 1 := Metric.mem_closedBall_self zero_le_one
  have hp' : p ∈ Metric.closedBall z 1 := by
    rw [Metric.mem_closedBall, hp, div_le_iff₀ hC, one_mul]
    exact hw
  change dist (u z) (u p) ≤ ‖w‖
  calc
    dist (u z) (u p) ≤ (C : ℝ) * dist z p := hLip.dist_le_mul z hz p hp'
    _ = ‖w‖ := by rw [dist_comm z p, hp, mul_div_cancel₀ _ hC.ne']

end OMA.P_mo_444314

theorem OMA.solution : type_of% @OMA.S_mo_444314.main := by
  intro X _ exterior R neck u z C hLip hC hdeep
  have hstay : ∀ r : ℝ, ∀ᶠ i in atTop,
      r < (C i : ℝ) ∧
      r < Metric.infDist (u i (z i)) (exterior i) ∧
      Set.MapsTo (rescale (u i) (z i) (C i))
        (Metric.closedBall 0 r) (exterior i)ᶜ := by
    intro r
    filter_upwards [hC.eventually_gt_atTop r, hC.eventually_gt_atTop 0,
      hdeep.eventually_gt_atTop r] with i hCr hCpos hdr
    refine ⟨hCr, hdr, ?_⟩
    intro w hw
    have hwr : ‖w‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hw
    change rescale (u i) (z i) (C i) w ∉ exterior i
    intro hout
    have hdist := OMA.P_mo_444314.rescaled_distance (hLip i) hCpos (hwr.trans hCr.le)
    exact (not_lt_of_ge ((Metric.infDist_le_dist_of_mem hout).trans (hdist.trans hwr))) hdr
  refine ⟨hstay, ?_⟩
  intro a bubble hlim _ hy
  obtain ⟨w, rfl⟩ := hy
  refine isClosed_range_inl.mem_of_tendsto (hlim w) ?_
  filter_upwards [hstay ‖w‖] with i hi
  have hw : w ∈ Metric.closedBall (0 : ℂ) ‖w‖ := by
    simp only [Metric.mem_closedBall, dist_zero_right, le_refl]
  have hneck := hi.2.2 hw
  unfold splitView
  rw [dif_pos hneck]
  exact Set.mem_range_self _
