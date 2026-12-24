import OMAStatements.S_mo_511033

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_511033.main := by
  intro E F _ _ _ _ _ _ _ _ b P Q hP hQ h
  refine continuous_iff_continuousAt.mpr fun p => ?_
  change Tendsto (fun q : E × F => b q.1 q.2) (𝓝 p) (𝓝 (b p.1 p.2))
  rw [tendsto_iff_dist_tendsto_zero]
  let g (q : E × F) := P (q.1 - p.1) * Q q.2 + P p.1 * Q (q.2 - p.2)
  have hg : Continuous g :=
    ((hP.comp (continuous_fst.sub continuous_const)).mul (hQ.comp continuous_snd)).add
      (continuous_const.mul (hQ.comp (continuous_snd.sub continuous_const)))
  have hg0 : g p = 0 := by simp [g]
  refine squeeze_zero (g := g) (fun q => dist_nonneg) (fun q => ?_) ?_
  · rw [dist_eq_norm]
    have he : b q.1 q.2 - b p.1 p.2 =
        b (q.1 - p.1) q.2 + b p.1 (q.2 - p.2) := by
      simp only [map_sub, LinearMap.sub_apply]
      abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (h (q.1 - p.1) q.2) (h p.1 (q.2 - p.2)))
  · rw [← hg0]
    exact hg.continuousAt
