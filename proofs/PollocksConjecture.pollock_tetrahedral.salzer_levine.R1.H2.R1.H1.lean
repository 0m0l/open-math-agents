import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R1
import Mathlib

namespace OMAFaddatPollock

theorem six_dvd (x : ℕ) : 6 ∣ x * (x + 1) * (x + 2) := by
  have h : ∀ y : ZMod 6, y * (y + 1) * (y + 2) = 0 := by decide
  have := h (x : ZMod 6)
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact this

theorem tet (x : ℕ) : ∃ t, x * (x + 1) * (x + 2) = 6 * t ∧ PollocksConjecture.tetrahedral x = t := by
  obtain ⟨t, ht⟩ := six_dvd x
  refine ⟨t, ht, ?_⟩
  unfold PollocksConjecture.tetrahedral
  rw [ht, Nat.mul_div_cancel_left t (by norm_num)]

end OMAFaddatPollock

open OMAFaddatPollock in
theorem OMA.solution : OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R1.H1 := by
  intro hyp N hN
  by_contra hgt
  push Not at hgt
  obtain ⟨a, b, c, d, _, _, _, he⟩ := hyp N hgt
  obtain ⟨ta, ha, ha'⟩ := tet a
  obtain ⟨tb, hb, hb'⟩ := tet b
  obtain ⟨tc, hc, hc'⟩ := tet c
  obtain ⟨td, hd, hd'⟩ := tet d
  apply hN ![a, b, c, d]
  simp [Fin.sum_univ_four, ha', hb', hc', hd']
  rw [ha, hb, hc, hd] at he
  omega
