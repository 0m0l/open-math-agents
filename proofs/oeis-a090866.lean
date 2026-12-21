import OMAStatements.S_oeis_a090866
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a090866.main := by
  refine fun h => h.mono ?_
  rintro p ⟨hp, hp4, hq⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = 4 * q + 1 := ⟨p / 4, by omega⟩
  simp only [show (4 * q + 1 - 1) / 4 = q by omega] at hq
  have : Fact _ := ⟨hp⟩
  have := hq.two_le
  have : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by rintro rfl; norm_num at hp)
  have hns : ¬IsSquare (2 : ZMod (4 * q + 1)) := by rw [ZMod.exists_sq_eq_two_iff (by omega)]; omega
  have h2 : (2 : ZMod (4 * q + 1)) ≠ 0 := fun h => hns (by rw [h]; simp)
  refine ⟨hp, orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one h2) fun r hr hd => ?_⟩
  rw [show 4 * q + 1 - 1 = 4 * q by omega] at hd ⊢
  rcases (Nat.Prime.dvd_mul hr).1 hd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow (n := 2) h)]
    exact fun h => hns ((ZMod.euler_criterion _ h2).2 (by rwa [show (4 * q + 1) / 2 = 4 * q / 2 by omega]))
  · rw [(Nat.prime_dvd_prime_iff_eq hr hq).1 h, Nat.mul_div_cancel _ (by omega)]
    intro h
    have : ((15 : ℕ) : ZMod (4 * q + 1)) = 0 := by push_cast; linear_combination h
    have h := (ZMod.natCast_eq_zero_iff _ _).1 this
    have : q ≤ 3 := by have := Nat.le_of_dvd (by norm_num) h; omega
    interval_cases q <;> omega
