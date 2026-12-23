import OMAReductions.R_mo_179898_R1

open OMA.S_mo_179898

/-- Stereographic projections from a point `p` of the four-sphere and from its antipode `-p` are two
Euclidean charts whose sources `{p}ᶜ` and `{-p}ᶜ` cover the sphere, since `p ≠ -p`. -/
theorem OMA.solution : OMA.R_mo_179898_R1.H1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩
  obtain ⟨p, hp⟩ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  let v : FourSphere := ⟨p, hp⟩
  let w : FourSphere := ⟨-p, by simpa using hp⟩
  refine ⟨stereographic' 4 v, stereographic' 4 w, fun x => ?_⟩
  rw [stereographic'_source, stereographic'_source]
  by_contra h
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_or, not_not] at h
  obtain ⟨h1, h2⟩ := h
  have hpp : p = -p := congrArg Subtype.val (h1.symm.trans h2)
  have hsum : p + p = 0 := by
    nth_rewrite 2 [hpp]
    exact add_neg_cancel p
  have h2p : (2 : ℝ) • p = 0 := by rw [two_smul]; exact hsum
  have hp0 : p = 0 := (smul_eq_zero.mp h2p).resolve_left two_ne_zero
  have hp1 : ‖p‖ = 1 := by simpa using hp
  rw [hp0, norm_zero] at hp1
  exact zero_ne_one hp1
