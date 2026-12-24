import OMAReductions.R_oeis_a282561_R1_H2_R1
import Mathlib

-- Credit: @pankajarm

open OMA.S_oeis_a282561

theorem OMA.solution : OMA.R_oeis_a282561_R1_H2_R1.H1 := by
  rintro m x y z w ⟨hs, ⟨k, hk⟩, _⟩
  -- An odd square is 1 mod 8, so the number of odd terms can be neither 1–3 nor 4.
  have sq (a : ℕ) : a ^ 2 % 8 = 1 ∨ 4 ∣ a ^ 2 ∧ 2 ∣ a := by
    by_cases he : 2 ∣ a
    · exact .inr ⟨pow_dvd_pow_of_dvd he 2, he⟩
    left
    rw [Nat.pow_mod a 2 8]
    have ha := Nat.mod_lt a (by decide : 0 < 8)
    interval_cases h : a % 8 <;> norm_num <;> omega
  have h : 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w := by
    have hx := sq x
    have hy := sq y
    have hz := sq z
    have hw := sq w
    omega
  -- As 2x − y is an even square, it vanishes mod 4, forcing 4 ∣ y.
  have hy : 4 ∣ y := by
    have hr : k * k % 4 = 0 ∨ k * k % 4 = 1 := by
      rw [Int.mul_emod]
      have h₁ : 0 ≤ k % 4 := by omega
      have h₂ : k % 4 < 4 := by omega
      interval_cases k % 4 <;> norm_num
    omega
  -- Each remaining even square is either 0 or 4 mod 16. Three 4's cannot reach 16.
  have evenSq (a : ℕ) (ha : 2 ∣ a) : (a ^ 2 % 16 = 0 ∧ 4 ∣ a) ∨ a ^ 2 % 16 = 4 := by
    rw [Nat.pow_mod a 2 16]
    have hb := Nat.mod_lt a (by decide : 0 < 16)
    interval_cases h' : a % 16 <;> norm_num <;> omega
  have hy' : 16 ∣ y ^ 2 := by
    exact pow_dvd_pow_of_dvd hy 2
  have hx := evenSq x h.1
  have hz := evenSq z h.2.2.1
  have hw := evenSq w h.2.2.2
  omega
