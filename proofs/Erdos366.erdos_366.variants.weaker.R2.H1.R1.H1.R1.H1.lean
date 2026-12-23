import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R1_H1_R1.H1 := by
  intro K u n hK hu h2 h
  obtain ⟨v, rfl⟩ := h2
  set X := K * (2 * v) ^ 3 with hX
  have hX16 : 16 ≤ X := by
    have : 1 ≤ v := by omega
    have : 1 ≤ v ^ 3 := Nat.one_le_pow _ _ this
    rw [hX]; nlinarith
  have hX' : K * (2 * v) ^ 3 = X := rfl
  have hk : 27 * K ^ 2 * (2 * v) ^ 6 = 27 * X ^ 2 := by rw [hX]; ring
  rw [hk] at h
  obtain ⟨Y, hY⟩ : ∃ Y, X = Y + 2 := ⟨X - 2, by omega⟩
  rw [hY, Nat.add_sub_cancel] at h
  have hY0 : 0 < Y := by omega
  have key : (2 * n + 1) ^ 2 = 4 * (Y + 2) + 1 := by
    have : Y ^ 2 * (2 * n + 1) ^ 2 = Y ^ 2 * (4 * (Y + 2) + 1) := by nlinarith
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hn : n ^ 2 + n = X := by nlinarith
  have : (K * n) ^ 2 + K * (K * n) = K ^ 2 * (n ^ 2 + n) := by ring
  rw [this, hn, hX]; ring
