import OMAReductions.R_oeis_a293482_R1

open OMA.S_oeis_a293482

theorem F (e : ℕ) : a (5 ^ e) = (5 ^ e).totient / (5 ^ e).totient.gcd 5 := by
  have := ZMod.isCyclic_units_of_prime_pow 5 (by norm_num) (by decide) e
  have := IsCyclic.card_powMonoidHom_range (ZMod (5 ^ e))ˣ 5
  rwa [Nat.card_eq_fintype_card (α := (ZMod (5 ^ e))ˣ), ZMod.card_units_eq_totient] at this

theorem OMA.solution : OMA.R_oeis_a293482_R1.H2 := ⟨by simpa [Nat.totient_prime (by norm_num : (5).Prime)] using F 1, fun e he => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [F, Nat.totient_prime_pow_succ (by norm_num), Nat.gcd_eq_right (dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _)]
  simp [pow_succ]
  omega⟩
