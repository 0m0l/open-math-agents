import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1

-- Credit: @dogaozden

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1.H1
  intro s hs T B hT U hU h3 hcov hle
  constructor
  · obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, -⟩ := hcov p hp
    have hcard : ({a, b, c, d} : Finset ℝ²).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_pair_eq_two_iff.mpr hcd]
      · simp [hbc, hbd]
      · simp [hab, hac, had]
    exact hcard ▸ Finset.card_le_card fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rcases Nat.eq_zero_or_pos (linesWithPointsFor 4 (U : Set ℝ²)).ncard with h0 | h0
    · rw [h0, mul_zero] at h3
      have : 0 < T.card ^ 2 := pow_pos hT 2
      omega
    · exact h0
