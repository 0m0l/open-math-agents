import OMAReductions.R_oeis_a069803_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a069803_R1_H2_R1.H1 := by
  intro p _ hp5 hp6 _ _ _ _ _ ⟨k, hk⟩ _
  have d1 : (Nat.digits 10 p).length = (Nat.digits 10 (p / 10)).length + 1 := by
    rw [Nat.digits_def' (by norm_num) (by omega)]; rfl
  have d2 : (Nat.digits 10 (p / 10)).length = (Nat.digits 10 (p / 100)).length + 1 := by
    have : (p / 10) / 10 = p / 100 := by omega
    rw [Nat.digits_def' (by norm_num) (by omega), List.length_cons, this]
  have d3 : (Nat.digits 10 (p / 100)).length = (Nat.digits 10 (p / 1000)).length + 1 := by
    have : (p / 100) / 10 = p / 1000 := by omega
    rw [Nat.digits_def' (by norm_num) (by omega), List.length_cons, this]
  have d4 : (Nat.digits 10 (p / 1000)).length = (Nat.digits 10 (p / 10000)).length + 1 := by
    have : (p / 1000) / 10 = p / 10000 := by omega
    rw [Nat.digits_def' (by norm_num) (by omega), List.length_cons, this]
  have d5 : (Nat.digits 10 (p / 10000)).length = (Nat.digits 10 (p / 100000)).length + 1 := by
    have : (p / 10000) / 10 = p / 100000 := by omega
    rw [Nat.digits_def' (by norm_num) (by omega), List.length_cons, this]
  have d6 : (Nat.digits 10 (p / 100000)).length = 1 := by
    have hz : (p / 100000) / 10 = 0 := by omega
    rw [Nat.digits_def' (by norm_num) (by omega), List.length_cons, hz, Nat.digits_zero,
      List.length_nil]
  omega
