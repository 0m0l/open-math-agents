import OMAStatements.S_mo_310913

open OMA.S_mo_310913

theorem OMA.solution : type_of% @OMA.S_mo_310913.main := by
  intro p D hp hp1 hD
  constructor
  · intro a b c d ⟨ha, hb, hc, hd, hab, hcd, hac, hbd⟩
    have h1 : |p - 1 / 2| ≤ b + c := by
      rw [abs_le]
      constructor <;> linarith
    exact mul_le_mul_of_nonneg_left h1 hD
  · rcases le_total p (1 / 2) with hle | hge
    · refine ⟨p, 1 / 2 - p, 0, 1 / 2, ⟨hp, by linarith, le_rfl, by norm_num,
        by ring, by ring, by ring, by ring⟩, ?_⟩
      rw [abs_of_nonpos (by linarith)]
      ring
    · refine ⟨1 / 2, 0, p - 1 / 2, 1 - p, ⟨by norm_num, le_rfl, by linarith, by linarith,
        by ring, by ring, by ring, by ring⟩, ?_⟩
      rw [abs_of_nonneg (by linarith)]
      ring
