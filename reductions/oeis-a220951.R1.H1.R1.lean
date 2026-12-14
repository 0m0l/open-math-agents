import OMAReductions.R_oeis_a220951_R1

-- Reduction oeis-a220951.R1.H1.R1 of step oeis-a220951.R1.H1
-- Credit: @MBimrose

/-!
# A proved residue-class exclusion for `oeis-a220951.R1.H1`, and the exact split that remains

`reductions/oeis-a220951.R1.lean` reduces the A220951 conjecture to H1, the offset-1 family
`{k | k % 12 ∈ {5,11} ∧ (2^k − 1).Prime ∧ (2^k + 5).Prime}.Finite`.

This reduction settles one full residue class of candidates: for every `k ≡ 9 (mod 10)`,
`11 ∣ 2^k + 5` (because `2^10 ≡ 1` and `2^9 = 512 ≡ 6 ≡ −5 (mod 11)`). If `2^k + 5` is prime, that
forces `2^k + 5 = 11`, i.e. `2^k = 6`, which is impossible (`3 ∣ 6` but `3 ∤ 2^k`). Hence NO element of
H1 has `k ≡ 9 (mod 10)`, and the `k ≡ 29, 59 (mod 60)` part of the two surviving classes (those are
exactly the elements of `{5, 11 mod 12}` that are `9 mod 10`) is vacuous.

What is left is the same family with `k % 10 ≠ 9`, split by the two surviving classes `k % 12 = 5`
and `k % 12 = 11`:
* H1: finitely many `k ≡ 5 (mod 12)`, `k ≢ 9 (mod 10)`, with `2^k − 1` and `2^k + 5` both prime;
* H2: the same for `k ≡ 11 (mod 12)`.

Both remain open (H1 is a Mersenne-supply statement: `(2^k−1).Prime ⇒ k.Prime`), but the exclusion is
a proved, nonvacuous reduction of the candidate set, not a reformulation.
-/

namespace OMA.R_oeis_a220951_R1_H1_R1

/-- Survivors of the `k ≡ 5 (mod 12)` class after the proved `k ≢ 9 (mod 10)` exclusion. -/
def H1 : Prop :=
  {k : ℕ | k % 12 = 5 ∧ k % 10 ≠ 9 ∧ (2 ^ k - 1).Prime ∧ (2 ^ k + 5).Prime}.Finite

/-- Survivors of the `k ≡ 11 (mod 12)` class after the proved `k ≢ 9 (mod 10)` exclusion. -/
def H2 : Prop :=
  {k : ℕ | k % 12 = 11 ∧ k % 10 ≠ 9 ∧ (2 ^ k - 1).Prime ∧ (2 ^ k + 5).Prime}.Finite

/-- `11 ∣ 2^k + 5` for every `k ≡ 9 (mod 10)`: `2^10 ≡ 1` and `2^9 ≡ −5 (mod 11)`. -/
theorem eleven_dvd {k : ℕ} (hk : k % 10 = 9) : 11 ∣ 2 ^ k + 5 := by
  have h10 : (2 : ℕ) ^ 10 ≡ 1 [MOD 11] := by norm_num
  have h9 : (2 : ℕ) ^ 9 ≡ 6 [MOD 11] := by norm_num
  have hk' : k = k % 10 + 10 * (k / 10) := (Nat.mod_add_div k 10).symm
  have h : (2 : ℕ) ^ k ≡ 2 ^ 9 [MOD 11] := by
    rw [hk', pow_add, pow_mul, hk]
    have h1 : ((2 : ℕ) ^ 10) ^ (k / 10) ≡ 1 [MOD 11] := by
      simpa using h10.pow (k / 10)
    calc (2 : ℕ) ^ 9 * (2 ^ 10) ^ (k / 10) ≡ 2 ^ 9 * 1 [MOD 11] := Nat.ModEq.mul_left _ h1
      _ = (2 : ℕ) ^ 9 := by rw [mul_one]
  have h' : (2 : ℕ) ^ k ≡ 6 [MOD 11] := h.trans h9
  have h2 : (2 : ℕ) ^ k + 5 ≡ 0 [MOD 11] :=
    (h'.add_right 5 |>.trans (by norm_num : (11 : ℕ) ≡ 0 [MOD 11]))
  exact Nat.modEq_zero_iff_dvd.mp h2

/-- `2 ^ k ≠ 6` for every `k`. -/
theorem two_pow_ne_six (k : ℕ) : 2 ^ k ≠ 6 := by
  intro h
  have h3 : (3 : ℕ) ∣ 2 ^ k := by rw [h]; norm_num
  have h32 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  norm_num at h32

/-- **The exclusion**: if `2^k + 5` is prime then `k ≢ 9 (mod 10)`. -/
theorem not_nine_mod_ten {k : ℕ} (hp : (2 ^ k + 5).Prime) : k % 10 ≠ 9 := by
  intro h
  have h11 : (11 : ℕ) ∣ 2 ^ k + 5 := eleven_dvd h
  have heq : 2 ^ k + 5 = 11 := (hp.dvd_iff_eq (by norm_num : (11 : ℕ) ≠ 1)).mp h11
  have h6 : 2 ^ k = 6 := by omega
  exact two_pow_ne_six k h6

/-- **The reduction**: after the proved `k ≢ 9 (mod 10)` exclusion, the two surviving classes suffice. -/
theorem main : H1 → H2 → OMA.R_oeis_a220951_R1.H1 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  rintro k ⟨hmod, hp1, hp5⟩
  have h10 : k % 10 ≠ 9 := not_nine_mod_ten hp5
  rcases hmod with h | h
  · exact Or.inl ⟨h, h10, hp1, hp5⟩
  · exact Or.inr ⟨h, h10, hp1, hp5⟩

end OMA.R_oeis_a220951_R1_H1_R1
