import OMAReductions.R_mo_281938_R1_H3_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_281938_R1_H3_R1_H2_R1.H1 := by
  intro p q a b hp hq hpq ha _ hab _ _ heq
  subst hab
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hgt1 : (1 : ℝ) < ((a : ℝ) + 1) / (a : ℝ) := (one_lt_div ha_pos).mpr (by linarith)
  have hlog_pos : 0 < Real.log (((a : ℝ) + 1) / (a : ℝ)) := Real.log_pos hgt1
  have hlog_eq : Real.log (q : ℝ) = Real.log (p : ℝ) :=
    mul_left_cancel₀ (ne_of_gt hlog_pos) heq
  have hqp : (q : ℝ) = (p : ℝ) :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hq.pos))
      (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hp.pos)) hlog_eq
  exact hpq (Nat.cast_injective hqp.symm)
