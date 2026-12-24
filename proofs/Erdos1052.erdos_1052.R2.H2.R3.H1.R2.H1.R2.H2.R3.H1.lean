import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H2_R3

-- Shorter proof: ported from the twin step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R2.H1 (identical hypothesis statement).
/-! Modulo-three dichotomy. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H2_R3.H1 := by
  intro p e
  refine ⟨fun ⟨h, ho⟩ => ?_, ?_⟩
  · simpa using (by omega : 3 ∣ 1+p).trans (ho.nat_add_dvd_pow_add_pow 1 p)
  · rintro (h | ⟨h, r, rfl⟩) <;>
      simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h, ← two_mul, pow_mul]
