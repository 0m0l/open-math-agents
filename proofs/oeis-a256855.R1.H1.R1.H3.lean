import OMAReductions.R_oeis_a256855_R1_H1_R1
import Mathlib

-- Credit: @pankajarm
-- Sun's A256855 (https://oeis.org/A256855), first representation in @kernl's reduction.
-- If u < v, rotate the pair by multiplying u+iv by a-ib. Both av and bu are
-- bounded by bv, so the imaginary part in absolute value is at most au+bv.

theorem OMA.solution : OMA.R_oeis_a256855_R1_H1_R1.H3 := by
  intro d a b hd hab hb hle u v w hu hw
  have odd : d*w % 2 = 1 := by rw [Nat.mul_mod, hd, hw]
  by_cases h : v ≤ u
  · refine ⟨d*u, d*v, d*w, by ring, dvd_mul_of_dvd_right hu d, odd, ?_⟩
    exact (Nat.mul_le_mul_left d h).trans (Nat.le_succ _)
  have div : 3 ∣ a*u + b*v :=
    dvd_add (dvd_mul_of_dvd_right hu a) (dvd_mul_of_dvd_left hb v)
  have h₁ : a*v ≤ b*v := Nat.mul_le_mul_right v hle
  have h₂ : b*u ≤ b*v := Nat.mul_le_mul_left b (by omega)
  rcases le_total (a*v) (b*u) with h₃ | h₃
  · refine ⟨a*u + b*v, b*u - a*v, d*w, ?_, div, odd, by omega⟩
    rw [mul_pow d w 2, hab]
    apply Int.natCast_inj.mp
    push_cast [Nat.cast_sub h₃]
    ring
  · refine ⟨a*u + b*v, a*v - b*u, d*w, ?_, div, odd, by omega⟩
    rw [mul_pow d w 2, hab]
    apply Int.natCast_inj.mp
    push_cast [Nat.cast_sub h₃]
    ring
