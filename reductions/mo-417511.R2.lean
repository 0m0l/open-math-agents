import OMAStatements.S_mo_417511

/-!
Credit: @bigdegenenergy.

An even composite cannot set a strict totient record: Bertrand's postulate gives
an earlier prime whose totient is at least half the composite. The odd case
only asks for an earlier integer, not necessarily a prime.
-/

namespace OMA.R_mo_417511_R2

/-- An even composite has an earlier prime with at least as large a totient. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → ¬ n.Prime →
    ∃ q : ℕ, q.Prime ∧ q < n ∧ n.totient ≤ q.totient

/-- An odd composite has an earlier positive integer with at least as large a totient. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ¬ n.Prime →
    ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ n.totient ≤ m.totient

private lemma totient_two_mul_le (k : ℕ) : (2 * k).totient ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k = 0
    · simp [hk]
    by_cases hd : 2 ∣ k
    · obtain ⟨j, rfl⟩ := hd
      rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two ⟨j, rfl⟩]
      have hj : j < 2 * j := by omega
      have hj' := ih j hj
      omega
    · simpa [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two hd] using Nat.totient_le k

theorem even_case : H1 := by
  intro n hn he hnp
  obtain ⟨k, hk⟩ := he
  have heq : n = 2 * k := by omega
  have hk2 : 2 ≤ k := by
    by_contra! h
    have : n = 2 := by omega
    exact hnp (this.symm ▸ Nat.prime_two)
  obtain ⟨q, hq, hkq, hqn⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  have hlt : q < n := by
    rcases hq.eq_two_or_odd with h | h <;> omega
  refine ⟨q, hq, hlt, ?_⟩
  rw [heq, Nat.totient_prime hq]
  exact (totient_two_mul_le k).trans (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_mo_417511.main := by
  intro h1 h2 n hn hrecord
  by_contra hnp
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨q, hq, hlt, hle⟩ := h1 n hn he hnp
    exact (not_lt_of_ge hle) (hrecord q (by have := hq.two_le; omega) hlt)
  · obtain ⟨m, hm, hlt, hle⟩ := h2 n hn ho hnp
    exact (not_lt_of_ge hle) (hrecord m hm hlt)

end OMA.R_mo_417511_R2
