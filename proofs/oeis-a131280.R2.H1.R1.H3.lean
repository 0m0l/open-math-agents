import OMAReductions.R_oeis_a131280_R2_H1_R1
import Mathlib

-- Credit: @pankajarm. Exact finite orthogonality, with no modular aliasing.

theorem OMA.solution : OMA.R_oeis_a131280_R2_H1_R1.H3 := by
  intro N n s hn hs z hz
  have swap (t : ℕ) : (z^t)^(N-n) * (z^t)^s = (z^(N-n+s))^t := by
    rw [← pow_add, ← pow_mul, mul_comm t, pow_mul]
  simp_rw [swap]
  by_cases h : s = n
  · rw [if_pos h, h, Nat.sub_add_cancel hn.le, hz.pow_eq_one]
    simp
  · have hne : z^(N-n+s) ≠ 1 := by
      intro he
      have hd := (hz.pow_eq_one_iff_dvd _).mp he
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have := Nat.le_of_dvd (by omega) hd
        omega
      · have hd' := Nat.dvd_sub hd (dvd_refl N)
        have := Nat.le_of_dvd (by omega) hd'
        omega
    rw [if_neg h, geom_sum_eq hne, ← pow_mul, mul_comm (N-n+s), pow_mul,
      hz.pow_eq_one, one_pow, sub_self, zero_div]
