import OMAReductions.R_Erdos972_erdos_972_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos972_erdos_972_R1_H2_R1.H1 := by
  intro α hα hi K hK
  have irr : Irrational α := by
    rintro ⟨r, rfl⟩
    apply hi r.num r.den r.pos
    exact_mod_cast Rat.mul_den_eq_num r
  intro hfin
  -- Including both endpoints forces any closer approximation into the interval.
  obtain ⟨r, _, hmin⟩ := Set.exists_min_image _ (fun q : ℚ => |α - (q : ℝ)|)
    ((hfin.insert (K : ℚ)).insert 1) ⟨1, Set.mem_insert _ _⟩
  obtain ⟨s, hs, hlt⟩ := Real.exists_rat_abs_sub_lt_and_lt_of_irrational irr r
  have hl := hlt.trans_le (hmin 1 (by simp))
  have hu := hlt.trans_le (hmin K (by simp))
  rw [Rat.cast_one, abs_of_pos (sub_pos.mpr hα)] at hl
  rw [Rat.cast_natCast, abs_of_neg (sub_neg.mpr hK)] at hu
  have lo : (1 : ℝ) < s := by linarith [(abs_lt.mp hl).2]
  have up : (s : ℝ) < K := by linarith [(abs_lt.mp hu).1]
  exact hlt.not_ge (hmin s (Or.inr (Or.inr ⟨by exact_mod_cast lo, by exact_mod_cast up, hs⟩)))
