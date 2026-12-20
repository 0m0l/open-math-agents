import OMAStatements.S_mo_427152

open OMA.S_mo_427152

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427152.main) := by
  intro h
  have hc (c : ℝ) : CircleSmooth 1 (fun _ => c) := ⟨contDiff_const, fun _ => rfl⟩
  have hiff := h 1 zero_lt_one (fun _ => 0) (fun _ => -1) (fun _ => 1)
    (hc _) (hc _) (hc _) (fun _ => by norm_num)
  obtain ⟨v, ⟨hv_smooth, hv_per⟩, hv_eq⟩ :=
    hiff.mp ⟨fun _ => -1, hc _, by simp⟩
  have hv'_diff := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hv_smooth).2).1
  have hper1 : deriv v 1 = deriv v 0 := by
    simpa [funext hv_per] using (deriv_comp_add_const v 1 0).symm
  obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope (deriv v) zero_lt_one
    hv'_diff.continuous.continuousOn hv'_diff.differentiableOn
  rw [hv_eq c, hper1] at hc
  norm_num at hc
