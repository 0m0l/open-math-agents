import OMAReductions.R_mo_83550_R2_H1_R1

theorem OMA.solution : OMA.R_mo_83550_R2_H1_R1.H2 := by
  intro N
  induction N with
  | zero => exact ⟨1, zero_lt_one, by omega⟩
  | succ N ih =>
    obtain ⟨c, hc, hb⟩ := ih
    let x : ℝ := ((N+1 : ℕ) : ℝ) / Real.pi
    have hx : Irrational x := by
      exact irrational_natCast_div_iff.mpr ⟨Nat.succ_ne_zero N, irrational_pi⟩
    have hd : 0 < |x - (round x : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (hx.ne_int _))
    refine ⟨min c |x - (round x : ℝ)|, lt_min hc hd, ?_⟩
    intro n hn hle
    rcases lt_or_eq_of_le hle with h | h
    · exact (min_le_left _ _).trans (hb n hn (by omega))
    · subst n
      exact min_le_right _ _
