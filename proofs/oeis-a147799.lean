import OMAStatements.S_oeis_a147799

open UniqueFactorizationMonoid

theorem OMA.solution : type_of% @OMA.S_oeis_a147799.main := by
  intro n hn
  have hne : {r : ℕ | ∃ m : ℕ, Nat.Coprime m 7 ∧ m < 7 ^ n ∧
      radical (m * (7 ^ n - m)) = r}.Nonempty :=
    ⟨_, 1, by norm_num, Nat.one_lt_pow (by omega) (by norm_num), rfl⟩
  obtain ⟨m, hm, hlt, hr⟩ := Nat.sInf_mem hne
  unfold OMA.S_oeis_a147799.a
  rw [← hr]
  have h0 : m * (7 ^ n - m) ≠ 0 := mul_ne_zero (by rintro rfl; norm_num at hm) (by omega)
  have h2 : 2 ∣ m * (7 ^ n - m) := by
    rw [← even_iff_two_dvd, ← Nat.not_odd_iff_even, Nat.odd_mul]
    exact fun h => (Nat.not_odd_iff_even.2 ((Odd.pow (by decide)).tsub_odd h.1)) h.2
  exact even_iff_two_dvd.mpr
    ((dvd_radical_iff_of_irreducible Nat.prime_two.prime.irreducible h0).mpr h2)
