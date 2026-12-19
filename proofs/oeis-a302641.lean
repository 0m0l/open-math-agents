import OMAStatements.S_oeis_a302641

theorem bn {p : ℕ} {m : ℤ} (hp : p.Prime) (hm : p % 8 = 5 ∨ p % 8 = 7) (h1 : (p : ℤ) ∣ m)
    (h2 : ¬ (p : ℤ) ^ 2 ∣ m) (x y : ℤ) : m ≠ x ^ 2 + 2 * y ^ 2 := by
  rintro rfl
  have := Fact.mk hp
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h1
  push_cast at h
  have hy : (y : ZMod p) = 0 := by
    by_contra hne
    have := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).1 ⟨x / y, by field_simp; linear_combination -h⟩
    omega
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by simpa [hy] using h : (x : ZMod p) = 0)
  obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hy
  exact h2 ⟨u ^ 2 + 2 * v ^ 2, by rw [hu, hv]; ring⟩

def cs : List ℕ := [5, 13, 23, 37, 47, 53, 61, 71, 109, 181, 277, 311, 373, 389, 701, 797, 853, 1061, 1093, 1117, 1213, 6053, 8293, 15287, 18661, 19853, 23869, 36781, 43319, 51239, 57269, 60029, 91583, 112621, 229309, 233183, 317591, 2649397, 8204087, 169389023, 2828803631]

theorem p0 : Nat.Prime 2828803631 :=
  lucas_primality _ 17 (by reduce_mod_char) fun q hq hd => by
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff (L := [2, 5, 31, 61, 227, 659]) hq.prime).1 hd
    fin_cases hr <;> rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hqr] <;>
      reduce_mod_char <;> decide

theorem pr : ∀ p ∈ cs, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) := fun p h => by
  fin_cases h <;> exact ⟨by first | exact p0 | norm_num, by decide⟩

theorem tb : ∀ k : Fin 64, ∃ p ∈ cs, (p : ℤ) ∣ 5884015571 ^ 2 - 3 * 2 ^ (k : ℕ) ∧
    ¬ (p : ℤ) ^ 2 ∣ 5884015571 ^ 2 - 3 * 2 ^ (k : ℕ) := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a302641.main) := fun h => by
  obtain ⟨k, x, y, e⟩ := h 5884015571 (by norm_num)
  push_cast at e
  have hk : k < 64 := by
    by_contra! h'
    have := pow_le_pow_right₀ (one_le_two (α := ℤ)) h'
    linarith [sq_nonneg x, sq_nonneg y]
  obtain ⟨p, hp, h1, h2⟩ := tb ⟨k, hk⟩
  exact bn (pr p hp).1 (pr p hp).2 h1 h2 x y e
