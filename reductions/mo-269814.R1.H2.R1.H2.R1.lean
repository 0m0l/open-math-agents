import OMAReductions.R_mo_269814_R1_H2_R1
import Mathlib

/-!
Split tail 200 < n at n = 500.
-/

namespace OMA.R_mo_269814_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → 200 < n → n ≤ 500 → Even n → (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x.totient + y.totient)

def H2 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → 500 < n → Even n → (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x.totient + y.totient)

theorem main : H1 → H2 → OMA.R_mo_269814_R1_H2_R1.H2 := by
  intro h1 h2 n hm hn he
  by_cases hle : n ≤ 500
  · exact h1 n hm hn hle he
  · exact h2 n hm (by omega) he

end OMA.R_mo_269814_R1_H2_R1_H2_R1
