import OMAStatements.S_mo_286677
-- P: b x x = 0 for all x makes b antisymmetric (polarization). Then br x y = 2 b x y gives the first forward
-- direction, and for the second backward direction br = 0 feeds the first backward direction, so b is both
-- symmetric and antisymmetric, hence zero.
theorem OMA.solution : type_of% @OMA.S_mo_286677.main := by
  intro L _ _ br b h hb
  have P (h0 : ∀ x, b x x = 0) x y : b y x = -b x y := by simpa [h0, add_eq_zero_iff_eq_neg'] using h0 (x + y)
  refine (fun H => ⟨H, fun h0 x y => by simp [← hb, h0], fun hc x y => ?_⟩) ⟨fun h0 x y z => ?_, fun hc x => ?_⟩
  · simpa [← hb, P (H.2 (by simp [hc])) x y, ← two_smul ℝ] using hc x y
  · simp [← hb, P h0 x y, P h0 x z, inner_add_left, inner_add_right]
    linarith [h x y z]
  · have := hc x (b x x) x
    simp [← hb, inner_sub_left] at this
    exact real_inner_self_nonpos.1 (by linarith [h x (b x x) x, h (b x x) x x, real_inner_comm x (b (b x x) x)])
