import OMAReductions.R_oeis_a253176_R1

-- Credit: @kimihiro64
/-!
The five remaining inputs coprime to three admit an exact joint filter of period
36. The seven primes 5, 7, 13, 19, 37, 73 and 109 divide neither candidate for
any genuine twin-prime witness. Of the 180 input/residue pairs, just 42 pass
all seven tests. This extends the method of the disjoint R1.H1 reduction
without importing that reduction.
-/

namespace OMA.R_oeis_a253176_R1_H2_R1

private theorem center_period (n k p : ℕ) (h : 2 ^ 36 ≡ 1 [MOD p]) :
    3 * n * 2 ^ k ≡ 3 * n * 2 ^ (k % 36) [MOD p] := by
  have hh := (Nat.ModEq.refl (3 * n * 2 ^ (k % 36))).mul (h.pow (k / 36))
  simpa only [one_pow, mul_one, mul_assoc, ← pow_mul, ← pow_add, Nat.mod_add_div] using hh

private theorem avoid_residues {c p : ℕ} (hp : p.Prime) (hb : p + 1 < c)
    (hplus : (c + 1).Prime) (hminus : (c - 1).Prime) :
    c % p ≠ 1 ∧ c % p ≠ p - 1 := by
  constructor
  · intro hh
    have hm : 1 ≡ c [MOD p] := by
      change 1 % p = c % p
      rw [hh, Nat.mod_eq_of_lt hp.one_lt]
    have hd : p ∣ c - 1 := hm.dvd'
    exact (ne_of_lt (by omega : p < c - 1))
      ((Nat.dvd_prime hminus).mp hd |>.resolve_left hp.ne_one)
  · intro hh
    have hm : c ≡ p - 1 [MOD p] := by
      change c % p = (p - 1) % p
      rw [hh, Nat.mod_eq_of_lt (by have := hp.pos; omega : p - 1 < p)]
    have hd : p ∣ c + 1 := by
      have hz := hm.add_right 1
      rw [show p - 1 + 1 = p by have := hp.pos; omega] at hz
      exact Nat.dvd_iff_mod_eq_zero.mpr (by simpa [Nat.ModEq] using hz)
    exact (ne_of_lt (by omega : p < c + 1))
      ((Nat.dvd_prime hplus).mp hd |>.resolve_left hp.ne_one)


private def testPrimes : Finset ℕ := {5, 7, 13, 19, 37, 73, 109}

private theorem testPrime_data {p : ℕ} (hp : p ∈ testPrimes) :
    p.Prime ∧ p ≤ 109 ∧ 2 ^ 36 ≡ 1 [MOD p] := by
  have hs : p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 19 ∨ p = 37 ∨ p = 73 ∨ p = 109 := by
    simpa [testPrimes] using hp
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- The finite residue filter excludes either sign at once. -/
private def allowed (n : ℕ) : Finset ℕ :=
  (Finset.range 36).filter fun r =>
    ∀ p ∈ testPrimes, (3 * n * 2 ^ r) % p ≠ 1 ∧ (3 * n * 2 ^ r) % p ≠ p - 1

theorem allowed_37 : allowed 37 = {11, 29} := by decide +kernel
theorem allowed_41 : allowed 41 = {0, 2, 6, 12, 14, 18, 20, 24, 30, 32} := by decide +kernel
theorem allowed_53 : allowed 53 = {1, 7, 9, 13, 15, 19, 25, 27, 31, 33} := by decide +kernel
theorem allowed_61 : allowed 61 = {2, 4, 8, 14, 16, 20, 22, 26, 32, 34} := by decide +kernel
theorem allowed_73 : allowed 73 = {3, 7, 9, 13, 15, 21, 25, 27, 31, 33} := by decide +kernel

/-- A genuine pair of primes larger than all test primes survives the sieve. -/
theorem twin_exponent_restriction {n k : ℕ} (hn : 37 ≤ n)
    (hp : (3 * n * 2 ^ k + 1).Prime) (hm : (3 * n * 2 ^ k - 1).Prime) :
    k % 36 ∈ allowed n := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
  intro p hpr
  obtain ⟨hprime, hsmall, hperiod⟩ := testPrime_data hpr
  have hpow : 1 ≤ (2 : ℕ) ^ k := Nat.succ_le_of_lt (pow_pos (by decide) k)
  have hb : 3 * n ≤ 3 * n * 2 ^ k := by
    simpa only [mul_one] using Nat.mul_le_mul_left (3 * n) hpow
  have h := avoid_residues hprime (by omega) hp hm
  have e := center_period n k p hperiod
  unfold Nat.ModEq at e
  simpa only [e] using h

private def Witness (n : ℕ) : Prop :=
  ∃ k : ℕ, k % 36 ∈ allowed n ∧ (3 * n * 2 ^ k + 1).Prime ∧ (3 * n * 2 ^ k - 1).Prime

def H1 : Prop :=
  (∃ k : ℕ, k % 36 ∈ ({11, 29} : Finset ℕ) ∧
    (3 * 37 * 2 ^ k + 1).Prime ∧ (3 * 37 * 2 ^ k - 1).Prime)

def H2 : Prop :=
  (∃ k : ℕ, k % 36 ∈ ({0, 2, 6, 12, 14, 18, 20, 24, 30, 32} : Finset ℕ) ∧
    (3 * 41 * 2 ^ k + 1).Prime ∧ (3 * 41 * 2 ^ k - 1).Prime) ∧
  (∃ k : ℕ, k % 36 ∈ ({1, 7, 9, 13, 15, 19, 25, 27, 31, 33} : Finset ℕ) ∧
    (3 * 53 * 2 ^ k + 1).Prime ∧ (3 * 53 * 2 ^ k - 1).Prime) ∧
  (∃ k : ℕ, k % 36 ∈ ({2, 4, 8, 14, 16, 20, 22, 26, 32, 34} : Finset ℕ) ∧
    (3 * 61 * 2 ^ k + 1).Prime ∧ (3 * 61 * 2 ^ k - 1).Prime) ∧
  (∃ k : ℕ, k % 36 ∈ ({3, 7, 9, 13, 15, 21, 25, 27, 31, 33} : Finset ℕ) ∧
    (3 * 73 * 2 ^ k + 1).Prime ∧ (3 * 73 * 2 ^ k - 1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a253176_R1.H2 := by
  rintro h37 ⟨h41, h53, h61, h73⟩ n hn
  have hs : n = 37 ∨ n = 41 ∨ n = 53 ∨ n = 61 ∨ n = 73 := by simpa using hn
  have unpack (m : ℕ) (h : Witness m) :
      ∃ k : ℕ, (3 * m * 2 ^ k + 1).Prime ∧ (3 * m * 2 ^ k - 1).Prime := by
    obtain ⟨k, _, hk⟩ := h
    exact ⟨k, hk⟩
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact unpack 37 (by simpa only [H1, Witness, allowed_37] using h37)
  · exact unpack 41 (by simpa only [Witness, allowed_41] using h41)
  · exact unpack 53 (by simpa only [Witness, allowed_53] using h53)
  · exact unpack 61 (by simpa only [Witness, allowed_61] using h61)
  · exact unpack 73 (by simpa only [Witness, allowed_73] using h73)

theorem exact_characterization : OMA.R_oeis_a253176_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    have find (n : ℕ) (hn : n ∈ ({37, 41, 53, 61, 73} : Finset ℕ)) (hb : 37 ≤ n) :
        Witness n := by
      obtain ⟨k, hp, hm⟩ := h n hn
      exact ⟨k, twin_exponent_restriction hb hp hm, hp, hm⟩
    exact ⟨by simpa only [H1, Witness, allowed_37] using find 37 (by decide) (by decide),
      by simpa only [Witness, allowed_41] using find 41 (by decide) (by decide),
      by simpa only [Witness, allowed_53] using find 53 (by decide) (by decide),
      by simpa only [Witness, allowed_61] using find 61 (by decide) (by decide),
      by simpa only [Witness, allowed_73] using find 73 (by decide) (by decide)⟩
  · rintro ⟨h1, h2⟩
    exact main h1 h2

end OMA.R_oeis_a253176_R1_H2_R1