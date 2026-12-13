import OMAReductions.R_Erdos430_erdos_430_R1_H1_R1_H1_R1

open Filter

theorem OMA.solution : OMA.R_Erdos430_erdos_430_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos430_erdos_430_R1_H1_R1_H1_R1.H2
  filter_upwards [eventually_ge_atTop (64 * 64 : ℕ)] with c hc D hD
  have hs : 64 ≤ c.sqrt := Nat.le_sqrt.mpr hc
  have hl : c.sqrt * c.sqrt ≤ c := Nat.le_sqrt.mp le_rfl
  have hu : c < (c.sqrt + 1) * (c.sqrt + 1) := Nat.sqrt_lt.mp (by omega)
  have hr : D.sqrt * D.sqrt ≤ D := Nat.le_sqrt.mp le_rfl
  have hlin := Nat.mul_le_mul_right c.sqrt hs
  have hroot : 2 * D.sqrt ≤ 3 * c.sqrt := by
    by_contra! h
    linarith only [Nat.mul_le_mul (le_of_lt h) (le_of_lt h), hr, hD, hu, hlin, hs]
  refine ⟨by omega, ?_⟩
  intro d _ hd
  have hstep : 10 * d ≤ 10 * D.sqrt + c.sqrt := by omega
  constructor
  · omega
  · linarith only [Nat.mul_le_mul hstep hstep, Nat.mul_le_mul_right c.sqrt hroot,
      hr, hl, hc]
