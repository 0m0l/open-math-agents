import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R4
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R2.H2.R4.H1: a rational-function identity from the three ratio constraints.

/-!
From `t i (1 - s i) = h s i (1 - t i)` we get `t 0 / (1 - t 0) = h s 0 / (1 - s 0)` and
`h = t 2 (1 - s 2) / (s 2 (1 - t 2))`; eliminating `h` between the constraints for `i = 1, 2`
gives `(1 - t 1) s 1 (t 2 - s 2) + (s 1 - t 1) s 2 (1 - t 2) = 0`, which is the claim after
clearing denominators.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R4.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R4.H1
  intro t s h hne hrel
  obtain ⟨t0, t0', s0, s0', ts0⟩ := hne 0
  obtain ⟨t1, t1', s1, s1', ts1⟩ := hne 1
  obtain ⟨t2, t2', s2, s2', ts2⟩ := hne 2
  have h0 := hrel 0
  have h1 := hrel 1
  have h2 := hrel 2
  have a0 : 1 - t 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm t0')
  have b0 : 1 - s 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm s0')
  have a2 : 1 - t 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm t2')
  have c2 : t 2 - s 2 ≠ 0 := sub_ne_zero.mpr ts2
  have e0 : t 0 / (1 - t 0) = h * (s 0 / (1 - s 0)) := by
    rw [div_eq_iff a0]
    field_simp
    linear_combination h0
  have e2 : h = t 2 * (1 - s 2) / (s 2 * (1 - t 2)) := by
    rw [eq_div_iff (mul_ne_zero s2 a2)]
    linear_combination -h2
  have key : (1 - t 1) * s 1 * (t 2 - s 2) + (s 1 - t 1) * s 2 * (1 - t 2) = 0 := by
    linear_combination (-(s 2 * (1 - t 2))) * h1 + (s 1 * (1 - t 1)) * h2
  rw [e0, e2]
  rw [← sub_eq_zero]
  have hd : (1 - t 1) * (t 2 * (1 - s 2) / (s 2 * (1 - t 2)) * (s 0 / (1 - s 0))) / t 2
      - -(s 0 / (1 - s 0) * ((s 1 - t 1) / s 1) * ((1 - s 2) / (t 2 - s 2)))
      = s 0 * (1 - s 2) / ((1 - s 0) * s 1 * s 2 * (1 - t 2) * (t 2 - s 2))
        * ((1 - t 1) * s 1 * (t 2 - s 2) + (s 1 - t 1) * s 2 * (1 - t 2)) := by
    field_simp
    ring
  rw [hd, key, mul_zero]
