import OMAReductions.R_oeis_a087670_R1
import Mathlib.Data.Nat.ModEq

/-! For a prime denominator which has not already canceled, the first
canceling multiplication is exactly a zero in the second base-d digit.
Separate the base-three orbit problem from larger odd prime bases. -/
namespace OMA.R_oeis_a087670_R1_H1_R1
open OMA.S_oeis_a087670

def H1 : Prop := ∀ u : ℕ, ¬ 3∣u →
  (∃ n k : ℕ, 0<n ∧ b n k = (u:ℚ)/3) →
  ∃ t : ℕ, (((fun v : ℕ => v*(v/3))^[t] u)/3)%3=0

def H2 : Prop := ∀ d u : ℕ, 5≤d → Odd d → d.Prime → ¬ d∣u →
  (∃ n k : ℕ, 0<n ∧ b n k = (u:ℚ)/d) →
  ∃ t : ℕ, (((fun v : ℕ => v*(v/d))^[t] u)/d)%d=0

theorem main : H1 → H2 → OMA.R_oeis_a087670_R1.H1 := by
  intro baseThree larger d u odd prime reach
  by_cases already : d∣u
  · exact ⟨0,already⟩
  have digit : ∃ t : ℕ, (((fun v : ℕ => v*(v/d))^[t] u)/d)%d=0 := by
    by_cases three : d=3
    · subst d
      exact baseThree u already reach
    · have minimum := prime.two_le
      obtain ⟨a,ha⟩ := odd
      exact larger d u (by omega) ⟨a,ha⟩ prime already reach
  obtain ⟨t,ht⟩ := digit
  refine ⟨t+1,?_⟩
  rw [Function.iterate_succ_apply']
  exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero ht) _

end OMA.R_oeis_a087670_R1_H1_R1
