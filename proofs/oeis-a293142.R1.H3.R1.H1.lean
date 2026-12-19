import OMAReductions.R_oeis_a293142_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a293142_R1_H3_R1.H1 := by
  unfold OMA.R_oeis_a293142_R1_H3_R1.H1 OMA.S_oeis_a293142.S OMA.S_oeis_a293142.IsCircPrime
  have hd : Nat.digits 5 3121 = [1, 4, 4, 4, 4] := by norm_num
  refine ⟨by norm_num, ?_, ?_⟩
  · intro i hi
    rw [hd] at hi ⊢
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> norm_num [List.rotate, Nat.ofDigits]
  · rw [hd]
    simp
