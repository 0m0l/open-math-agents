import OMAReductions.R_Erdos654_erdos_654_variants_erdos_pach_R1

-- Step Erdos654.erdos_654.variants.erdos_pach.R1.H2: a perpendicular bisector in the plane is a line (direction of finrank 1), so three points of A on it would be collinear.

theorem OMA.solution : OMA.R_Erdos654_erdos_654_variants_erdos_pach_R1.H2 := by
  intro A hA y z hyz
  by_contra hc
  rw [not_le] at hc
  obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 hc
  simp only [Finset.mem_filter] at ha hb hc'
  have hL : Collinear ℝ (AffineSubspace.perpBisector y z : Set (EuclideanSpace ℝ (Fin 2))) := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
    rw [collinear_iff_finrank_le_one, ← AffineSubspace.direction_eq_vectorSpan,
      AffineSubspace.direction_perpBisector, Submodule.finrank_orthogonal_span_singleton (n := 1)]
    simpa [vsub_eq_sub, sub_eq_zero] using hyz.symm
  have h3 : Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := hL.subset (by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ha.2
    · exact hb.2
    · exact hc'.2)
  exact hA (by simpa using ha.1) (by simpa using hb.1) (by simpa using hc'.1) hab hbc hac h3
