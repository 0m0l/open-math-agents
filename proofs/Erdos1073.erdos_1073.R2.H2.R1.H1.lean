import OMAReductions.R_Erdos1073_erdos_1073_R2_H2_R1

open Nat

theorem OMA.solution : OMA.R_Erdos1073_erdos_1073_R2_H2_R1.H1 := by
  intro u n hc he
  obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.not_prime_iff_exists_mul_eq hc.1).mp hc.2
  have dv := Nat.modEq_zero_iff_dvd.mp he
  have large (d : ℕ) (hd : 1 < d) (h : d ∣ n ! + 1) : n < d := by
    by_contra! hle
    have hf := Nat.dvd_factorial (by omega : 0 < d) hle
    exact hd.ne' (Nat.dvd_one.mp ((Nat.dvd_add_iff_right hf).mpr h))
  have ia : 1 < a := by
    by_contra! h
    exact hb.not_ge ((Nat.mul_le_mul_right b h).trans_eq (one_mul b))
  have ib : 1 < b := by
    by_contra! h
    exact ha.not_ge ((Nat.mul_le_mul_left a h).trans_eq (mul_one a))
  have na := large a ia (dvd_trans (dvd_mul_right a b) dv)
  have nb := large b ib (dvd_trans (dvd_mul_left b a) dv)
  exact ⟨by rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt na nb,
    a, b, na, nb, ia, ib, rfl, dv⟩
