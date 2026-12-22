import OMAStatements.S_oeis_a301452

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

def cs : List ℕ := [7, 13, 23, 31, 37, 47, 61, 71, 103, 109, 157, 191, 223, 239, 263, 349, 479, 541, 661, 823, 887, 1439, 1559, 2111, 3373, 6911, 7477, 9127, 9199, 11447, 14029, 17519, 18301, 23629, 28559, 37663, 67399, 100799, 247759, 381373, 386047, 533399, 2100559, 2639999, 5849413, 9034511, 188429623, 1237480423]

theorem p0 : Nat.Prime 1237480423 :=
  lucas_primality _ 3 (by reduce_mod_char) fun q hq hd => by
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff (L := [2, 3, 17, 347, 34963]) hq.prime).1 hd
    fin_cases hr <;> rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hqr] <;>
      reduce_mod_char <;> decide

theorem pr : ∀ p ∈ cs, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) := fun p h => by
  fin_cases h <;> exact ⟨by first | exact p0 | norm_num, by decide⟩

theorem tb : ∀ (i : Fin 2) (k : Fin 38), (i : ℕ) = k ∨ ∃ p ∈ cs,
    (p : ℤ) ∣ 386749710995 ^ 2 - (2 + (i : ℕ)) * 4 ^ (k : ℕ) ∧
    ¬ (p : ℤ) ^ 2 ∣ 386749710995 ^ 2 - (2 + (i : ℕ)) * 4 ^ (k : ℕ) := by decide +kernel

theorem sp : ∀ (i : Fin 2) (a b : ZMod 8),
    (2 + ((i : ℕ) : ZMod 8)) * 4 ^ (i : ℕ) + a ^ 2 + 2 * b ^ 2 ≠ 1 := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301452.main) := fun h => by
  obtain ⟨m, k, x, y, hm, e⟩ := h 386749710995 (by norm_num)
  obtain ⟨i, rfl⟩ : ∃ i : Fin 2, m = 2 + i := by
    rcases hm with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have hk : k < 38 := by
    by_contra! h'
    have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) h'
    have := Nat.mul_le_mul_right (4 ^ k) (show 2 ≤ 2 + (i : ℕ) by omega)
    omega
  have e' := congrArg (Nat.cast : ℕ → ℤ) e
  obtain rfl | ⟨p, hp, h1, h2⟩ := tb i ⟨k, hk⟩
  · have := congrArg (Nat.cast : ℕ → ZMod 8) e
    push_cast at this
    exact sp i x y (this.trans (by reduce_mod_char))
  · push_cast at e'
    exact bn (pr p hp).1 (pr p hp).2 h1 h2 x y (by linarith)
