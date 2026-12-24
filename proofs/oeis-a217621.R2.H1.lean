import OMAReductions.R_oeis_a217621_R2

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_oeis_a217621_R2.H1 := by
  intro n hp
  by_contra hn
  have hr : n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hs : n ^ 2 % 3 = 1 := by
    rw [pow_two, Nat.mul_mod]
    rcases hr with h | h <;> simp [h]
  have hf : OMA.S_oeis_a217621.f n % 3 = 0 := by
    unfold OMA.S_oeis_a217621.f
    simp [Nat.add_mod, Nat.mul_mod, hs]
  have hd : 3 ∣ OMA.S_oeis_a217621.f n := Nat.dvd_of_mod_eq_zero hf
  have he : 3 = OMA.S_oeis_a217621.f n :=
    (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
  have hl : 43 ≤ OMA.S_oeis_a217621.f n := by
    unfold OMA.S_oeis_a217621.f
    omega
  omega
