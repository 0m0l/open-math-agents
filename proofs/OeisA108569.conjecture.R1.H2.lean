import OMAReductions.R_OeisA108569_conjecture_R1
open Nat in
theorem OMA.solution : OMA.R_OeisA108569_conjecture_R1.H2 := by
  rintro n - ho ⟨h0, hA⟩ ⟨p, hp, k, rfl⟩
  rw [show p ^ 3 * k = p * (p ^ 2 * k) by ring] at *
  have := hp.two_le
  have t (m) (h : p ∣ m) : φ (p * m) = p * φ m := totient_mul_of_prime_of_dvd hp h
  have g : p ∣ p ^ 2 * k := Dvd.intro (p * k) (by ring)
  have d : p ∣ φ (p ^ 2 * k) := by rw [pow_two, mul_assoc, t _ (dvd_mul_right ..)]; exact dvd_mul_right ..
  rw [t _ g, ← mul_add, t _ (dvd_add g d)] at hA
  have m := pos_of_mul_pos_right h0 p.zero_le
  exact ⟨_, by linarith [le_of_dvd m g], lt_mul_of_one_lt_left m (by omega), (Nat.odd_mul.1 ho).2, m, Nat.eq_of_mul_eq_mul_left hp.pos hA⟩
