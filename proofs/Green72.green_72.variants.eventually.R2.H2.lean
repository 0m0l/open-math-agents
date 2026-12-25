import OMAReductions.R_Green72_green_72_variants_eventually_R2

/-! Three collinear points are translates of one of them along a common direction, so the
two difference vectors from the first point have vanishing cross product. -/

theorem OMA.solution : OMA.R_Green72_green_72_variants_eventually_R2.H2 := by
  intro a b c hcol
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem
    (p₀ := (((a.1 : ℝ), (a.2 : ℝ)) : ℝ × ℝ)) (by simp)).mp hcol
  obtain ⟨r, hr⟩ := hv ((b.1 : ℝ), (b.2 : ℝ)) (by simp)
  obtain ⟨u, hu⟩ := hv ((c.1 : ℝ), (c.2 : ℝ)) (by simp)
  have hr1 : (b.1 : ℝ) = r * v.1 + a.1 := by simpa using congrArg Prod.fst hr
  have hr2 : (b.2 : ℝ) = r * v.2 + a.2 := by simpa using congrArg Prod.snd hr
  have hu1 : (c.1 : ℝ) = u * v.1 + a.1 := by simpa using congrArg Prod.fst hu
  have hu2 : (c.2 : ℝ) = u * v.2 + a.2 := by simpa using congrArg Prod.snd hu
  have hreal : ((b.1 : ℝ) - a.1) * ((c.2 : ℝ) - a.2) = ((c.1 : ℝ) - a.1) * ((b.2 : ℝ) - a.2) := by
    rw [hr1, hr2, hu1, hu2]
    ring
  exact_mod_cast hreal
