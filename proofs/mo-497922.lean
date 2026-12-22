import OMAStatements.S_mo_497922

namespace OMA.X_mo_497922

open OMA.S_mo_497922

theorem key (a : Edges) (h : extremal ((1 : ℤ), (0 : ℤ)) ((1 : ℤ), (2 : ℤ)) a) : segment a := by
  obtain ⟨⟨hnn, h1, h2⟩, hne, hext⟩ := h
  simp only [Int.cast_one, Int.cast_zero, Int.cast_ofNat, mul_one, mul_zero, sub_zero] at h1 h2
  have e13 : a 1 = a 3 := by linarith
  have e02 : a 0 = a 2 := by linarith
  have hb : nef ((1 : ℤ), (0 : ℤ)) ((1 : ℤ), (2 : ℤ)) ![a 0, 0, a 2, 0] := by
    refine ⟨?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [hnn 0, hnn 2]
    · simp; linarith
    · simp
  have hc : nef ((1 : ℤ), (0 : ℤ)) ((1 : ℤ), (2 : ℤ)) ![0, a 1, 0, a 3] := by
    refine ⟨?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [hnn 1, hnn 3]
    · simp; linarith
    · simp; linarith
  have hsum : ![a 0, 0, a 2, 0] + ![0, a 1, 0, a 3] = a := by
    funext i; fin_cases i <;> simp
  obtain ⟨t, _, ht⟩ := hext _ _ hb hc hsum
  have t0 := congrFun ht 0
  have t1 := congrFun ht 1
  simp at t0 t1
  by_cases ha1 : a 1 = 0
  · right
    have ha3 : a 3 = 0 := by linarith
    have ha0 : a 0 ≠ 0 := by
      intro ha0
      apply hne
      funext i; fin_cases i <;> simp [ha0, ha1, ha3] <;> linarith
    have := hnn 0
    refine ⟨ha1, ha3, lt_of_le_of_ne this (Ne.symm ha0), ?_⟩
    rw [← e02]; exact lt_of_le_of_ne this (Ne.symm ha0)
  · left
    have htz : t = 0 := by
      rcases t1 with h | h
      · exact h
      · exact absurd h ha1
    rw [htz, zero_mul] at t0
    have := hnn 1
    refine ⟨t0, by linarith, lt_of_le_of_ne this (Ne.symm ha1), ?_⟩
    rw [← e13]; exact lt_of_le_of_ne this (Ne.symm ha1)

end OMA.X_mo_497922

theorem OMA.solution : type_of% @OMA.S_mo_497922.main := by
  refine ⟨((1 : ℤ), (0 : ℤ)), ((1 : ℤ), (2 : ℤ)), ?_, ?_, ?_, ?_, ?_⟩
  · show Nat.Coprime 1 0; decide
  · show Nat.Coprime 1 2; decide
  · show (0 : ℤ) < 1 * 2 - 0 * 1; decide
  · show (1 * 2 - 0 * 1 : ℤ).natAbs ≠ 1; decide
  · exact fun a h => OMA.X_mo_497922.key a h
