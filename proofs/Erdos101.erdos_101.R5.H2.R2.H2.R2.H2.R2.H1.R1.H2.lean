import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H2_R2_H2_R2_H1_R1

-- Credit: @NathanNT
open EuclideanGeometry

-- For a marked point on a secant, at least one endpoint differs from it.
-- Thus the pencil through each marked point needs at most one line per point of S.
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R2_H2_R2_H1_R1.H2 := by
  classical
  intro S T B h
  let joinPoints : ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun z => line[ℝ, z.1, z.2]
  have sub : B ⊆ (T ×ˢ S).image joinPoints := by
    intro L hL
    obtain ⟨x, hx, y, hy, hxy, rfl, p, hp, hpL⟩ := h L hL
    by_cases hpy : p = y
    · have hpx : p ≠ x := hpy.symm ▸ hxy.symm
      exact Finset.mem_image.mpr ⟨(p, x), Finset.mem_product.mpr ⟨hp, hx⟩,
        affineSpan_pair_eq_of_mem_of_mem_of_ne hpL (left_mem_affineSpan_pair ℝ x y) hpx⟩
    · exact Finset.mem_image.mpr ⟨(p, y), Finset.mem_product.mpr ⟨hp, hy⟩,
        affineSpan_pair_eq_of_left_mem_of_ne hpL hpy⟩
  calc
    B.card ≤ ((T ×ˢ S).image joinPoints).card := Finset.card_le_card sub
    _ ≤ (T ×ˢ S).card := Finset.card_image_le
    _ = T.card * S.card := Finset.card_product _ _
