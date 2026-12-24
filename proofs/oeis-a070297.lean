import OMAStatements.S_oeis_a070297

open OMA.S_oeis_a070297 Finset

theorem T : ∀ b < 29, ∀ a < 29, unrelated (a * b) ≠ 2 ∧ unrelated (a * b) ≠ 13 := by decide +kernel

theorem U (a b) (_ : b < a * b) (_ : 28 < b) : 14 ≤ unrelated (a * b) := by
  have : 1 < a := by nlinarith
  have : #(Ico (b - 14) b) ≤ unrelated (a * b) := card_le_card_of_injOn (a * ·) (fun j h => by
    have := @Nat.eq_of_dvd_of_lt_two_mul b j
    have : 0 < a := by omega
    simp_all [Nat.gcd_mul_left, Nat.mul_dvd_mul_iff_left, Nat.one_le_iff_ne_zero]
    grind) (by simp [Set.InjOn]; grind)
  grind [Nat.card_Ico]

theorem OMA.solution : type_of% @OMA.S_oeis_a070297.main := forall_and.1 fun m => by
  by_cases p : m.Prime
  · have : unrelated m = 0 := card_eq_zero.2 (by grind [Nat.coprime_of_lt_prime, Nat.gcd_comm])
    omega
  by_cases h : m < 29
  · simpa using T 1 (by simp) m h
  obtain ⟨a, b, _, _, rfl⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).1 p
  have := T
  have := U
  grind
