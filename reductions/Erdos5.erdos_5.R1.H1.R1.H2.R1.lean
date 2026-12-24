import OMAReductions.R_Erdos5_erdos_5_R1_H1_R1

open Filter Set

namespace OMA.R_Erdos5_erdos_5_R1_H1_R1_H2_R1

/-- Nonnegativity passes to finite cluster points. -/
def H1 : Prop :=
  Erdos5.limitPointSet ⊆ Ici (0 : ℝ)

theorem nonnegative : H1 := Erdos5.limitPointSet_subset_Ici

/-- The four-point difference principle restricted to short arithmetic
progressions with entries 0, d, 2d, 3d. -/
def H2 : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1 / 4 →
    d ∈ Erdos5.limitPointSet ∨ 2 * d ∈ Erdos5.limitPointSet ∨
      3 * d ∈ Erdos5.limitPointSet

/-- Approximate subtraction at small scales. For a positive limit point b
it suffices to have arbitrarily small cutoffs r for which every positive
limit point t below r gives recurrent gaps at distance t to 2t below b. -/
def H3 : Prop :=
  ∀ b : ℝ, b ∈ Erdos5.limitPointSet → 0 < b →
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, t ∈ Erdos5.limitPointSet → 0 < t → t < r →
      ∃ᶠ n : ℕ in atTop, Erdos5.normalizedGap n ∈ Icc (b - 2 * t) (b - t)

theorem main : H1 → H2 → H3 → OMA.R_Erdos5_erdos_5_R1_H1_R1.H2 := by
  intro hnonneg hap hsub a b ha hb hab hwidth
  have ha0 : 0 ≤ a := hnonneg ha
  obtain ⟨r, hr, hrec⟩ := hsub b hb (ha0.trans_lt hab)
  let d : ℝ := min r (b - a) / 8
  have hd : 0 < d := div_pos (lt_min hr (sub_pos.mpr hab)) (by norm_num)
  have hdr : 8 * d ≤ r := by
    unfold d
    linarith [min_le_left r (b - a)]
  have hdw : 8 * d ≤ b - a := by
    unfold d
    linarith [min_le_right r (b - a)]
  have small : ∃ t ∈ Erdos5.limitPointSet, 0 < t ∧ t ≤ 3 * d := by
    rcases hap d hd (by linarith) with h | h | h
    · exact ⟨d, h, hd, by linarith⟩
    · exact ⟨2 * d, h, by linarith, by linarith⟩
    · exact ⟨3 * d, h, by linarith, le_rfl⟩
  obtain ⟨t, ht, ht0, ht3⟩ := small
  obtain ⟨c, ⟨hc₁, hc₂⟩, hc⟩ :=
    isCompact_Icc.exists_mapClusterPt_of_frequently (hrec t ht ht0 (by linarith))
  exact ⟨c, hc, by linarith, by linarith⟩

end OMA.R_Erdos5_erdos_5_R1_H1_R1_H2_R1
