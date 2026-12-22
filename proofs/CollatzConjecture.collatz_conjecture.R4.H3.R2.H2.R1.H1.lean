import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H3_R2_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R4.H3.R2.H2.R1.H1
-- Credit: @shingokmg
-- Method: write b = 432 t + 5; then (8b - 1)/3 = 1152 t + 13 is odd, and the Collatz map sends it
-- to 3456 t + 40, 1728 t + 20, 864 t + 10, 432 t + 5 = b.

open CollatzConjecture

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R2_H2_R1.H1 := by
  intro b hb
  obtain ⟨t, rfl⟩ : ∃ t, b = 432 * t + 5 := ⟨b / 432, by omega⟩
  have hu : (8 * (432 * t + 5) - 1) / 3 = 1152 * t + 13 := by omega
  rw [hu]
  have hodd : ¬ Even (1152 * t + 13) := by
    rw [Nat.not_even_iff_odd]; exact ⟨576 * t + 6, by ring⟩
  refine ⟨by omega, Nat.not_even_iff_odd.mp hodd, ?_⟩
  have e1 : collatzStep (1152 * t + 13) = 3456 * t + 40 := by
    rw [collatzStep, if_neg hodd]; ring
  have e2 : collatzStep (3456 * t + 40) = 1728 * t + 20 := by
    rw [collatzStep, if_pos ⟨1728 * t + 20, by ring⟩]; omega
  have e3 : collatzStep (1728 * t + 20) = 864 * t + 10 := by
    rw [collatzStep, if_pos ⟨864 * t + 10, by ring⟩]; omega
  have e4 : collatzStep (864 * t + 10) = 432 * t + 5 := by
    rw [collatzStep, if_pos ⟨432 * t + 5, by ring⟩]; omega
  simp only [Function.iterate_succ, Function.comp, Function.iterate_zero, id, e1, e2, e3, e4]
