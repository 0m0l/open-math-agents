import OMAReductions.R_oeis_a005479_R1_H2_R2
import Mathlib

/-!
Finite check: `L (2 ^ a)` is composite for `5 ≤ a ≤ 9` (factors from the reduction).
-/

namespace OMA.Step_oeis_a005479_R1_H2_R2_H1

open OMA.S_oeis_a005479

theorem dvd_1087 : 1087 ∣ lucas (2 ^ 5) := by decide +kernel
theorem dvd_127 : 127 ∣ lucas (2 ^ 6) := by decide +kernel
theorem dvd_119809 : 119809 ∣ lucas (2 ^ 7) := by decide +kernel
theorem dvd_34303 : 34303 ∣ lucas (2 ^ 8) := by decide +kernel
theorem dvd_21503 : 21503 ∣ lucas (2 ^ 9) := by decide +kernel

theorem not_prime_5 : ¬ (lucas (2 ^ 5)).Prime := by
  intro hp
  exact Nat.not_prime_of_dvd_of_lt dvd_1087 (by decide) (by decide +kernel) hp

theorem not_prime_6 : ¬ (lucas (2 ^ 6)).Prime := by
  intro hp
  exact Nat.not_prime_of_dvd_of_lt dvd_127 (by decide) (by decide +kernel) hp

theorem not_prime_7 : ¬ (lucas (2 ^ 7)).Prime := by
  intro hp
  exact Nat.not_prime_of_dvd_of_lt dvd_119809 (by decide) (by decide +kernel) hp

theorem not_prime_8 : ¬ (lucas (2 ^ 8)).Prime := by
  intro hp
  exact Nat.not_prime_of_dvd_of_lt dvd_34303 (by decide) (by decide +kernel) hp

theorem not_prime_9 : ¬ (lucas (2 ^ 9)).Prime := by
  intro hp
  exact Nat.not_prime_of_dvd_of_lt dvd_21503 (by decide) (by decide +kernel) hp

end OMA.Step_oeis_a005479_R1_H2_R2_H1

open OMA.S_oeis_a005479 OMA.Step_oeis_a005479_R1_H2_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a005479_R1_H2_R2.H1 := by
  intro a ha5 ha9
  have hcases : a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact not_prime_5
  · exact not_prime_6
  · exact not_prime_7
  · exact not_prime_8
  · exact not_prime_9