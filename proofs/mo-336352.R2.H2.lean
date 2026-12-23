import OMAReductions.R_mo_336352_R2
import Mathlib

theorem OMA.solution : OMA.R_mo_336352_R2.H2 := by
  intro n b d hb hd hdn hdb
  obtain ⟨c, hc⟩ := hdn
  obtain ⟨a, ha⟩ := hdb
  have hb1 : 1 ≤ 4 * b - 1 := by omega
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, mul_zero] at ha; omega
    · exact h
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, mul_zero] at hc; omega
    · exact h
  refine ⟨a, c, by exact_mod_cast ha0, by exact_mod_cast hc0, ?_⟩
  have hb4 : ((4 * b - 1 : ℕ) : ℤ) = 4 * (b : ℤ) - 1 := by push_cast [show 1 ≤ 4 * b by omega]; ring
  have ha' : (d : ℤ) + b = (4 * (b : ℤ) - 1) * a := by rw [← hb4]; exact_mod_cast ha
  have hc' : (n : ℤ) ^ 2 + b = d * c := by exact_mod_cast hc
  have hd' : (d : ℤ) = 4 * a * b - a - b := by linear_combination ha'
  rw [← hd']
  linear_combination hc'
