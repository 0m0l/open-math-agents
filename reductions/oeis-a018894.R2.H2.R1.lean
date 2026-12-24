import OMAReductions.R_oeis_a018894_R2

/-!
Split tail 1 < t at t = 300.
-/

namespace OMA.R_oeis_a018894_R2_H2_R1

open ArithmeticFunction
open OMA.S_oeis_a018894

def H1 : Prop :=
  ∀ t : ℕ, IsRecord t → 1 < t → t ≤ 300 → ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ ∀ r : ℕ, IsRecord r → r < t/p → p ∣ r → ratio r < ratio (t/p)

def H2 : Prop :=
  ∀ t : ℕ, IsRecord t → 300 < t → ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ ∀ r : ℕ, IsRecord r → r < t/p → p ∣ r → ratio r < ratio (t/p)

theorem main : H1 → H2 → OMA.R_oeis_a018894_R2.H2 := by
  intro h1 h2 t hr ht
  by_cases hle : t ≤ 300
  · exact h1 t hr ht hle
  · exact h2 t hr (by omega)

end OMA.R_oeis_a018894_R2_H2_R1
