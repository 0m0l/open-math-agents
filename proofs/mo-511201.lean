import OMAStatements.S_mo_511201

theorem OMA.solution : type_of% @OMA.S_mo_511201.main := by
  intro d hd V hV adj h_irrefl h_no_hemisphere
  obtain ⟨v, hv, hv_max⟩ := V.exists_max_image (fun x => ‖x‖ ^ 2) hV
  by_cases hv0 : v = 0
  · let w : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have hw : w ≠ 0 := by
      intro h
      have h0 : w ⟨0, hd⟩ = 0 := by simp [h]
      simp [w, EuclideanSpace.single_apply] at h0
    obtain ⟨u, hu, hadj, _⟩ := h_no_hemisphere v hv w hw
    have huv : u ≠ v := fun h => h_irrefl v (h ▸ hadj)
    have hu_pos : 0 < ‖u‖ ^ 2 := by
      rw [hv0] at huv
      exact sq_pos_of_pos (norm_pos_iff.mpr huv)
    have hle := hv_max u hu
    rw [hv0, norm_zero, zero_pow two_ne_zero] at hle
    linarith
  · obtain ⟨u, hu, hadj, hinner⟩ := h_no_hemisphere v hv v hv0
    have huv : u ≠ v := fun h => h_irrefl v (h ▸ hadj)
    have hdiff_pos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
    have hnorm : ‖u‖ ^ 2 = ‖v‖ ^ 2 + 2 * inner ℝ (u - v) v + ‖u - v‖ ^ 2 := by
      have hu_eq : u = (u - v) + v := by abel
      conv_lhs => rw [hu_eq]
      rw [norm_add_sq_real]
      ring
    have hle := hv_max u hu
    linarith
