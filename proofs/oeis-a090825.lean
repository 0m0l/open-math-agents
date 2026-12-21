import OMAStatements.S_oeis_a090825

open OMA.S_oeis_a090825 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a090825.main) := by
  intro h
  obtain ⟨z, hz⟩ := h 833 (by norm_num) (by norm_num) fun p hp hd => by
    change p ∣ 7 * 7 * 17 at hd
    have eq : p = 7 ∨ p = 17 := by
      simpa only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7),
        Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17), or_self] using hd
    rcases eq with rfl | rfl <;> norm_num [InA053176]
  obtain ⟨t, ht⟩ := Bernoulli.vonStaudt_clausen 833
  rw [show (Finset.range 1668).filter (fun p => p.Prime ∧ (p - 1) ∣ 1666) = {2, 3, 239, 1667} by
    have candidates : ∀ d ∈ (1666 : ℕ).divisors, (d + 1).Prime → d ∈ ({1, 2, 238, 1666} : Finset ℕ) := by
      decide +kernel
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, hp, hd⟩ => ?_, by rintro (rfl | rfl | rfl | rfl) <;> norm_num⟩
    have h := candidates (p - 1) (by simp [hd]) (by simpa [Nat.sub_add_cancel hp.one_le] using hp)
    simp at h
    omega] at ht
  have e : ((3 * 1667 * (3 ^ 833 + 1) * (t * 2390478 - 2003501) : ℤ) : ℚ) =
      (2 * 833 * 2390478 * z : ℤ) := by
    push_cast
    rw [ht, ← hz]
    norm_num [F]
    ring
  have := congrArg (Int.cast : ℤ → ZMod 239) (Int.cast_injective e)
  push_cast at this
  reduce_mod_char at this
  exact absurd this (by decide)
