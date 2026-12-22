import OMAStatements.S_mo_180750

theorem OMA.solution : type_of% @OMA.S_mo_180750.main := by
  intro V _ _ d u w φ
  let z : V := ∑ i : Fin d, star (φ (u i)) • u i
  have hinner : ∀ v : V, inner ℂ z v = φ v := by
    intro v
    calc inner ℂ z v
        = ∑ i : Fin d, inner ℂ (star (φ (u i)) • u i) v := by
          simp [z, sum_inner]
      _ = ∑ i : Fin d, φ (u i) * inner ℂ (u i) v := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_smul_left]
          simp
      _ = ∑ i : Fin d, inner ℂ (u i) v * φ (u i) := by
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = φ (∑ i : Fin d, inner ℂ (u i) v • u i) := by
          simp [map_sum, map_smul, smul_eq_mul]
      _ = φ v := by
          rw [u.sum_repr' v]
  have hu : ∑ i : Fin d, ‖φ (u i)‖ ^ 2 = ‖z‖ ^ 2 := by
    simpa [← hinner] using u.sum_sq_norm_inner_left z
  have hw : ∑ j : Fin d, ‖φ (w j)‖ ^ 2 = ‖z‖ ^ 2 := by
    simpa [← hinner] using w.sum_sq_norm_inner_left z
  exact hu.trans hw.symm
