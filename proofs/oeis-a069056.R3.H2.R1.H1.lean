import OMAReductions.R_oeis_a069056_R3_H2_R1
import Mathlib

-- Step: hypothesis H1 of the reduction. Closing {2} under prime divisors of p^3 - 1 forces
-- 7 | 2^3 - 1, 3 and 19 | 7^3 - 1, 13 | 3^3 - 1, 127 | 19^3 - 1, 61 | 13^3 - 1,
-- 5 and 97 | 61^3 - 1, 31 | 5^3 - 1 and 331 | 31^3 - 1: eleven distinct primes.

theorem OMA.solution : OMA.R_oeis_a069056_R3_H2_R1.H1 := by
  unfold OMA.R_oeis_a069056_R3_H2_R1.H1
  intro P _ h2 hcl
  have h7 : 7 ∈ P := hcl 2 h2 7 (by norm_num) (by norm_num)
  have h3 : 3 ∈ P := hcl 7 h7 3 (by norm_num) (by norm_num)
  have h19 : 19 ∈ P := hcl 7 h7 19 (by norm_num) (by norm_num)
  have h13 : 13 ∈ P := hcl 3 h3 13 (by norm_num) (by norm_num)
  have h127 : 127 ∈ P := hcl 19 h19 127 (by norm_num) (by norm_num)
  have h61 : 61 ∈ P := hcl 13 h13 61 (by norm_num) (by norm_num)
  have h5 : 5 ∈ P := hcl 61 h61 5 (by norm_num) (by norm_num)
  have h97 : 97 ∈ P := hcl 61 h61 97 (by norm_num) (by norm_num)
  have h31 : 31 ∈ P := hcl 5 h5 31 (by norm_num) (by norm_num)
  have h331 : 331 ∈ P := hcl 31 h31 331 (by norm_num) (by norm_num)
  have hsub : ({2, 3, 5, 7, 13, 19, 31, 61, 97, 127, 331} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  have hc : ({2, 3, 5, 7, 13, 19, 31, 61, 97, 127, 331} : Finset ℕ).card = 11 := by decide
  omega
