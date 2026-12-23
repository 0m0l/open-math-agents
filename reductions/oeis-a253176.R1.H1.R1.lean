import OMAReductions.R_oeis_a253176_R1

-- Credit: @kimihiro64
/-!
The two candidate primes are tested at the same exponent, before splitting
the four inputs. Primes 5, 7 and 13 have a common period of 12 for powers of
two. Their proper-divisor tests leave respectively 2, 2, 4 and 6 classes.
The restrictions are necessary, not primality tests for the survivors.
-/

namespace OMA.R_oeis_a253176_R1_H1_R1

private theorem center_period (n k p : ℕ) (h : 2 ^ 12 ≡ 1 [MOD p]) :
    3 * n * 2 ^ k ≡ 3 * n * 2 ^ (k % 12) [MOD p] := by
  have hh := (Nat.ModEq.refl (3 * n * 2 ^ (k % 12))).mul (h.pow (k / 12))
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

private def allowed (n : ℕ) : Finset ℕ :=
  if n = 51 then {4, 10}
  else if n = 57 then {3, 9}
  else if n = 63 then {3, 5, 9, 11}
  else {1, 2, 5, 7, 8, 11}

private theorem table (n r : ℕ) (hn : n ∈ ({51, 57, 63, 75} : Finset ℕ)) (hr : r < 12)
    (h5 : (3 * n * 2 ^ r) % 5 ≠ 1 ∧ (3 * n * 2 ^ r) % 5 ≠ 4)
    (h7 : (3 * n * 2 ^ r) % 7 ≠ 1 ∧ (3 * n * 2 ^ r) % 7 ≠ 6)
    (h13 : (3 * n * 2 ^ r) % 13 ≠ 1 ∧ (3 * n * 2 ^ r) % 13 ≠ 12) :
    r ∈ allowed n := by
  have hs : n = 51 ∨ n = 57 ∨ n = 63 ∨ n = 75 := by simpa using hn
  rcases hs with rfl | rfl | rfl | rfl <;>
    interval_cases r <;> norm_num [allowed] at *

/-- Joint necessary residue constraint for both prime candidates. -/
theorem twin_exponent_restriction {n k : ℕ} (hn : n ∈ ({51, 57, 63, 75} : Finset ℕ))
    (hplus : (3 * n * 2 ^ k + 1).Prime) (hminus : (3 * n * 2 ^ k - 1).Prime) :
    k % 12 ∈ allowed n := by
  have hs : n = 51 ∨ n = 57 ∨ n = 63 ∨ n = 75 := by simpa using hn
  have hn' : 51 ≤ n := by omega
  have hpow : 1 ≤ (2 : ℕ) ^ k := Nat.succ_le_of_lt (pow_pos (by decide) k)
  have hC : 3 * n ≤ 3 * n * 2 ^ k := by
    simpa only [mul_one] using Nat.mul_le_mul_left (3 * n) hpow
  have h5 := avoid_residues (by decide : Nat.Prime 5) (by omega) hplus hminus
  have h7 := avoid_residues (by decide : Nat.Prime 7) (by omega) hplus hminus
  have h13 := avoid_residues (by decide : Nat.Prime 13) (by omega) hplus hminus
  change (3 * n * 2 ^ k) % 5 ≠ 1 ∧ (3 * n * 2 ^ k) % 5 ≠ 4 at h5
  change (3 * n * 2 ^ k) % 7 ≠ 1 ∧ (3 * n * 2 ^ k) % 7 ≠ 6 at h7
  change (3 * n * 2 ^ k) % 13 ≠ 1 ∧ (3 * n * 2 ^ k) % 13 ≠ 12 at h13
  have e5 := center_period n k 5 (by decide)
  have e7 := center_period n k 7 (by decide)
  have e13 := center_period n k 13 (by decide)
  unfold Nat.ModEq at e5 e7 e13
  rw [e5] at h5
  rw [e7] at h7
  rw [e13] at h13
  exact table n (k % 12) hn (Nat.mod_lt _ (by decide)) h5 h7 h13

def H1 : Prop :=
  (∃ k : ℕ, k % 12 ∈ ({4, 10} : Finset ℕ) ∧
    (3 * 51 * 2 ^ k + 1).Prime ∧ (3 * 51 * 2 ^ k - 1).Prime) ∧
  (∃ k : ℕ, k % 12 ∈ ({3, 9} : Finset ℕ) ∧
    (3 * 57 * 2 ^ k + 1).Prime ∧ (3 * 57 * 2 ^ k - 1).Prime)

def H2 : Prop :=
  (∃ k : ℕ, k % 12 ∈ ({3, 5, 9, 11} : Finset ℕ) ∧
    (3 * 63 * 2 ^ k + 1).Prime ∧ (3 * 63 * 2 ^ k - 1).Prime) ∧
  (∃ k : ℕ, k % 12 ∈ ({1, 2, 5, 7, 8, 11} : Finset ℕ) ∧
    (3 * 75 * 2 ^ k + 1).Prime ∧ (3 * 75 * 2 ^ k - 1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a253176_R1.H1 := by
  rintro ⟨h51, h57⟩ ⟨h63, h75⟩ n hn
  have hs : n = 51 ∨ n = 57 ∨ n = 63 ∨ n = 75 := by simpa using hn
  rcases hs with rfl | rfl | rfl | rfl
  · obtain ⟨k, _, h⟩ := h51
    exact ⟨k, h⟩
  · obtain ⟨k, _, h⟩ := h57
    exact ⟨k, h⟩
  · obtain ⟨k, _, h⟩ := h63
    exact ⟨k, h⟩
  · obtain ⟨k, _, h⟩ := h75
    exact ⟨k, h⟩

/-- The restricted witness questions are jointly equivalent to the parent. -/
theorem exact_characterization : OMA.R_oeis_a253176_R1.H1 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    have obtainWitness (n : ℕ) (hn : n ∈ ({51, 57, 63, 75} : Finset ℕ)) :
        ∃ k : ℕ, k % 12 ∈ allowed n ∧
          (3 * n * 2 ^ k + 1).Prime ∧ (3 * n * 2 ^ k - 1).Prime := by
      obtain ⟨k, hp, hm⟩ := h n hn
      exact ⟨k, twin_exponent_restriction hn hp hm, hp, hm⟩
    exact ⟨⟨by simpa [allowed] using obtainWitness 51 (by decide),
            by simpa [allowed] using obtainWitness 57 (by decide)⟩,
           ⟨by simpa [allowed] using obtainWitness 63 (by decide),
            by simpa [allowed] using obtainWitness 75 (by decide)⟩⟩
  · rintro ⟨h1, h2⟩
    exact main h1 h2

end OMA.R_oeis_a253176_R1_H1_R1