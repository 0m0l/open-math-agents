import OMAReductions.R_Erdos101_erdos_101_R12_H2_R3_H2_R3_H2_R1

-- Credit: @longvvy

/-! A smallest vertex set supporting enough quadruples has the required minimum degree. -/

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R3_H2_R3_H2_R1.H1 := by
  intro δ hδ U Q hU hQ hd
  let verts (q : ℝ² × ℝ² × ℝ² × ℝ²) : Finset ℝ² := {q.1, q.2.1, q.2.2.1, q.2.2.2}
  let S := U.powerset.filter fun V => ∃ T ⊆ Q, T.Nonempty ∧
    (∀ q ∈ T, verts q ⊆ V) ∧ δ * U.card * V.card ≤ (T.card : ℝ)
  have hstart : U ∈ S := by
    have hpos : (0 : ℝ) < Q.card := lt_of_lt_of_le (by positivity) hd
    exact mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl U), Q, Subset.refl Q,
      card_pos.mp (by exact_mod_cast hpos), hQ, by rwa [pow_two, ← mul_assoc] at hd⟩
  obtain ⟨V, hV, hmin⟩ := exists_min_image S card ⟨U, hstart⟩
  obtain ⟨hVU, T, hT, hne, hsupp, hsize⟩ := mem_filter.mp hV
  refine ⟨T, hT, hne, ?_⟩
  rintro x _ ⟨q, hq⟩
  obtain ⟨hqt, hx⟩ := mem_filter.mp hq
  have hxV := hsupp q hqt hx
  let incident := fun r => x ∈ verts r
  let R := T.filter fun r => ¬ incident r
  by_contra! hlow
  have hcount : ((T.filter incident).card : ℝ) + R.card = T.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := T) incident
  have hrest : δ * U.card * (V.erase x).card < (R.card : ℝ) := by
    rw [← card_erase_add_one hxV, Nat.cast_add, Nat.cast_one] at hsize
    change ((T.filter incident).card : ℝ) < δ * U.card at hlow
    linarith only [hsize, hcount, hlow]
  have hpos : (0 : ℝ) < R.card := lt_of_le_of_lt (by positivity) hrest
  apply (card_erase_lt_of_mem hxV).not_ge
  apply hmin
  refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x V).trans (mem_powerset.mp hVU)),
    R, (filter_subset _ _).trans hT, card_pos.mp (by exact_mod_cast hpos), ?_, hrest.le⟩
  intro r hr y hy
  obtain ⟨hrt, havoid⟩ := mem_filter.mp hr
  exact mem_erase.mpr ⟨fun he => havoid (show x ∈ verts r from he ▸ hy), hsupp r hrt hy⟩
