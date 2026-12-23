import OMAStatements.S_mo_328482

open OMA.S_mo_328482

theorem OMA.solution : type_of% @OMA.S_mo_328482.main := by
  intro X _ _ _ f g m hL hC _ _ _ _ _
  obtain ⟨K, hK⟩ := hL
  have hsub : Subsingleton X := by
    by_contra h
    rw [not_subsingleton_iff_nontrivial] at h
    obtain ⟨R, hR⟩ := hC ((K : ℝ) + 1)
    obtain ⟨z, hz⟩ := NormedSpace.exists_lt_norm ℝ (X × X) (max R (|f 0|))
    have h1 := hR z (le_trans (le_max_left _ _) hz.le)
    have h2 : dist (f z) (f 0) ≤ (K : ℝ) * dist z 0 := hK.dist_le_mul z 0
    rw [dist_zero_right, Real.dist_eq] at h2
    have h3 : f z - f 0 ≤ |f z - f 0| := le_abs_self _
    have h4 : f 0 ≤ |f 0| := le_abs_self _
    have h5 : |f 0| < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hz
    nlinarith
  refine ⟨hsub, 0, fun x y => ?_⟩
  rw [Subsingleton.elim x y, edist_self]
  exact zero_le
