import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Trim part 3 in each long pair to reach exactly half the vertices. -/

open Set (Icc univ)
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro s B h Q geometry pos cuts
  let w (i : ℕ) := (h-s i)/s 3
  have interval (i : ℕ) (hi : i < 2) : w i ∈ Icc 0 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr (geometry i hi).1) pos.le
    · apply (div_le_iff₀ pos).2
      have hh := (geometry i hi).2
      simp only [one_mul]
      linarith only [hh]
  have half (i : ℕ) : h = s i + s 3*w i := by
    dsimp [w]
    rw [mul_comm (s 3), div_mul_cancel₀ _ pos.ne']
    ring
  have cut0 := cuts 1 0 0 (w 0) (by simp) (by simp) (by simp) (interval 0 (by decide)) (by
    simpa using (half 0).le)
  have cut1 := cuts 0 1 0 (w 1) (by simp) (by simp) (by simp) (interval 1 (by decide)) (by
    simpa using (half 1).le)
  simp only [mul_one, mul_zero, zero_mul, zero_add, add_zero] at cut0 cut1
  have cost : B 0 3*w 0+B 1 3*w 1 = ((h-s 0)*B 0 3+(h-s 1)*B 1 3)/s 3 := by
    dsimp [w]
    ring
  linarith only [cut0, cut1, cost]
