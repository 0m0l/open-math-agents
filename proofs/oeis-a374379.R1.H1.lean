import OMAReductions.R_oeis_a374379_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a374379_R1.H1 := by
  intro a ha
  have key : ∀ i j : ℕ, 1 ≤ i → i < j → a i ≠ a j := by
    intro i j hi hij
    by_cases hj : 3 ≤ j
    · have hmem := (ha.2.2 j hj).1
      exact hmem.2.1 i hi hij
    · have hj2 : j = 2 := by omega
      have hi1 : i = 1 := by omega
      subst hj2
      subst hi1
      rw [ha.1, ha.2.1]
      decide
  intro i hi j hj hij
  simp only [Set.mem_setOf_eq] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (key i j hi h)
  · exact h
  · exact absurd hij.symm (key j i hj h)
