import OMAStatements.S_mo_76450

theorem OMA.solution : type_of% @OMA.S_mo_76450.main := by
  rintro p k s t r hp _ _ ht hr hrP ⟨v, hv⟩
  have hP : (0 : ℤ) < p ^ k := pow_pos (mod_cast hp.pos) _
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hC : ((s : ℝ) / t - r) / (p : ℝ) ^ k = (v : ℝ) / t := by
    have : (s : ℝ) - t * r = (p : ℝ) ^ k * v := by exact_mod_cast hv
    have : (0 : ℝ) < p ^ k := by exact_mod_cast hP
    field_simp; linarith
  simp only [hv, Int.mul_ediv_cancel_left _ hP.ne', hC, Int.ceil_eq_iff, lt_div_iff₀ htR,
    div_le_iff₀ htR]
  refine ⟨?_, fun hs htd => ?_⟩
  · have := Int.mul_ediv_add_emod (-v) t
    have := Int.emod_nonneg (-v) ht.ne'
    have := Int.emod_lt_of_pos (-v) ht
    have hq : (v + (-v) % t) / t = -((-v) / t) := by
      rw [show v + (-v) % t = t * -((-v) / t) by linarith, Int.mul_ediv_cancel_left _ ht.ne']
    rw [hq]; constructor <;> (norm_cast; nlinarith)
  · have := abs_lt.1 hs
    have : v ≠ -t := fun h => htd ⟨r - p ^ k, by nlinarith⟩
    exact ⟨by norm_num; exact_mod_cast lt_of_le_of_ne (by nlinarith : -t ≤ v) this.symm,
      by norm_cast; nlinarith⟩
