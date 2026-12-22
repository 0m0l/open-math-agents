import OMAReductions.R_oeis_a275489_R1

-- Credit: @Deldor14

theorem OMA.solution : OMA.R_oeis_a275489_R1.H1 := by
  intro n hn
  refine ⟨1, ?_⟩
  rintro L ⟨r, s, h⟩
  by_contra! hL
  obtain ⟨i, hi⟩ := h s (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  obtain ⟨j, hj⟩ := h (s + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  -- Both witnesses must be the sole possible index, of modulus three.
  have he : j = i := Fin.ext (by omega)
  subst j
  have hm : 2 * (i.val : ℤ) + 3 = 3 := by omega
  rw [hm] at hi hj
  change s % 3 = r i % 3 at hi
  change (s + 1) % 3 = r i % 3 at hj
  omega
