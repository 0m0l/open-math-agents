import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4

-- H3 of @parker-spec's reduction https://github.com/lefttosolve2/open-math-agents/pull/104070
-- After dividing by p, the cofactor is a single digit whose double carries.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4.H3 := by
  intro p m hp hd hsq hlow
  have hq : m / p < p :=
    (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_two] using hsq)
  have hh : p + 1 ≤ 2 * (m / p) := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    calc
      p * (p + 1) ≤ 2 * m := hlow
      _ = 2 * (p * (m / p)) := by rw [Nat.mul_div_cancel' hd]
      _ = p * (2 * (m / p)) := by ac_rfl
  have hc : p ≤ m / p + m / p := by omega
  simpa only [Nat.centralBinom, two_mul] using hp.dvd_choose_add hq hq hc
