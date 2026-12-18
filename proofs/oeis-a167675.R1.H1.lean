import OMAReductions.R_oeis_a167675_R1

/- A167675, reduction #104434 and first H1 proof #172773.
For a prime p, the divisor 1 supplies residue 1. Equality of the
two residue sets is therefore decided by membership of 2 alone.
For odd p the full set of orderly moduli consists of the nonunit
positive divisors of p-2. It is a singleton precisely at an upper twin prime. -/

open OMA.S_oeis_a167675

private theorem moduli {p k : ℕ} (hp : p.Prime) (odd : Odd p) :
    Orderly p k ↔ k ≠ 1 ∧ k ∣ p - 2 := by
  obtain ⟨j, hj⟩ := odd
  have hp2 := hp.two_le
  have hk0 : k ∣ p - 2 → k ≠ 0 := by rintro h rfl; simp_all; omega
  have hk2 : k ∣ p - 2 → k ≠ 2 := by rintro ⟨v,h⟩ rfl; omega
  rw [Orderly, hp.divisors, Finset.card_pair hp.ne_one.symm,
    show Finset.Icc 1 2 = ({1,2} : Finset ℕ) by decide]
  by_cases hk : 2 < k
  · rw [and_iff_right (show k ≠ 1 by omega)]
    simp only [hk, true_and, Finset.image_insert, Finset.image_singleton,
      Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (show 1 < k by omega),
      ← Nat.modEq_iff_dvd' hp2]
    change ({1,p % k} : Finset ℕ) = {1,2} ↔ 2 % k = p % k
    rw [Nat.mod_eq_of_lt hk]
    constructor
    · intro h
      have : 2 ∈ ({1,p % k} : Finset ℕ) := h ▸ (by simp)
      simpa using this
    · rintro h
      rw [← h]
  · simp only [hk, false_and, false_iff, not_and]
    grind

private theorem unique_modulus {p : ℕ} (hp : p.Prime) (odd : Odd p) :
    (∃! k, Orderly p k) ↔ (p - 2).Prime := by
  simp_rw [moduli hp odd]
  constructor
  · rintro ⟨k, ⟨hk, hd⟩, hu⟩
    have hp2 := hp.two_le
    obtain ⟨j, hj⟩ := odd
    have hle := Nat.le_of_dvd (show 0 < p - 2 by omega) hd
    have hk0 : k ≠ 0 := by rintro rfl; have := Nat.eq_zero_of_zero_dvd hd; omega
    refine Nat.prime_def_lt.mpr ⟨by omega, fun m hm hmd => ?_⟩
    by_contra hn
    have := hu _ ⟨hn, hmd⟩
    have := hu _ ⟨(by omega : p - 2 ≠ 1), dvd_rfl⟩
    omega
  · intro h
    exact ⟨_, ⟨h.ne_one, dvd_rfl⟩, fun k hk => ((Nat.dvd_prime h).mp hk.2).resolve_left hk.1⟩

theorem OMA.solution : OMA.R_oeis_a167675_R1.H1 := by
  intro n hn ha
  obtain he | he := Set.eq_empty_or_nonempty {p : ℕ | p.Prime ∧ (p-2).divisors.card = n}
  · exact (ha (by simp [a, he])).elim
  obtain ⟨hp, hc⟩ : (a n).Prime ∧ (a n - 2).divisors.card = n := Nat.sInf_mem he
  have hz : a n - 2 ≠ 0 := by rintro h; rw [h] at hc; simp at hc; omega
  have odd := hp.odd_of_ne_two (by omega)
  have hs : {k | Orderly (a n) k} = ↑((a n - 2).divisors.erase 1) := by
    ext k
    simp [moduli hp odd, Nat.mem_divisors, hz, and_comm]
  exact ⟨hp.one_le, by rw [hs, Set.ncard_coe_finset, Finset.card_erase_of_mem
    (Nat.one_mem_divisors.mpr hz), hc]⟩
