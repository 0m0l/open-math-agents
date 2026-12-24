import OMAStatements.S_mo_483487

/-!
Source: https://mathoverflow.net/questions/483487
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Compose a given identification with the antipodal homeomorphism; equality of the two would give a
point of the unit sphere equal to its own negative, hence zero.
-/

open OMA.S_mo_483487

theorem OMA.solution : type_of% @OMA.S_mo_483487.main := by
  intro n T _ hne hsub
  obtain ⟨e⟩ := hne
  have hpt : ∃ x : EuclideanSpace ℝ (Fin (n + 1)),
      x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    exact (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin (n + 1))))
      (r := 1)).mpr zero_le_one
  obtain ⟨x, hx⟩ := hpt
  have h := hsub.elim e (e.trans (Homeomorph.neg (StdSphere n)))
  have h2 : (⟨x, hx⟩ : StdSphere n) = -(⟨x, hx⟩ : StdSphere n) := by
    have h3 := congrArg (fun f : T ≃ₜ StdSphere n => f (e.symm ⟨x, hx⟩)) h
    simpa using h3
  have h4 : x = -x := congrArg Subtype.val h2
  have h6 : x + x = 0 := by
    calc x + x = x + -x := by rw [← h4]
      _ = 0 := add_neg_cancel x
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have h7 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    exact h6
  have h8 := congrArg norm h7
  rw [norm_smul, hx1, norm_zero] at h8
  norm_num at h8
