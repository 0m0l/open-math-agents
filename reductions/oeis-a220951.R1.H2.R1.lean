import OMAReductions.R_oeis_a220951_R1

-- Reduction oeis-a220951.R1.H2.R1 of step oeis-a220951.R1.H2
-- Credit: @MBimrose

/-!
# A proved residue-class exclusion for `oeis-a220951.R1.H2`

`reductions/oeis-a220951.R1.lean` leaves H2, the offset-3 family
`{k | k % 12 ∈ {0,6} ∧ (2^k − 3).Prime ∧ (2^k + 3).Prime}.Finite`.

This reduction settles one full residue class of candidates: for every `k ≡ 6 (mod 60)`,
`61 ∣ 2^k − 3` (since `2^60 ≡ 1` and `2^6 = 64 ≡ 3 (mod 61)`). If `2^k − 3` is prime, that forces
`2^k − 3 = 61`, i.e. `2^k = 64`, i.e. `k = 6`; and `k = 6` is indeed a genuine member
(`2^6 − 3 = 61`, `2^6 + 3 = 67`, both prime — it is the A220951 term 61). Hence inside H2 the class
`k ≡ 6 (mod 60)` contributes exactly the single element `k = 6`.

What is left: the same family with the `k ≢ 6 (mod 60)` part of the `k ≡ 6 (mod 12)` class, plus the
whole `k ≡ 0 (mod 12)` class:
* H1: finitely many `k ≡ 0 (mod 12)` with `2^k − 3` and `2^k + 3` both prime;
* H2: finitely many `k ≡ 6 (mod 12)`, `k ≢ 6 (mod 60)`, with both prime.

Both remain open (simultaneous primality of a Dickson pair).
-/

namespace OMA.R_oeis_a220951_R1_H2_R1

/-- Survivors of the `k ≡ 0 (mod 12)` class. -/
def H1 : Prop :=
  {k : ℕ | k % 12 = 0 ∧ (2 ^ k - 3).Prime ∧ (2 ^ k + 3).Prime}.Finite

/-- Survivors of the `k ≡ 6 (mod 12)` class after the proved `k ≢ 6 (mod 60)` exclusion. -/
def H2 : Prop :=
  {k : ℕ | k % 12 = 6 ∧ k % 60 ≠ 6 ∧ (2 ^ k - 3).Prime ∧ (2 ^ k + 3).Prime}.Finite

/-- `61 ∣ 2^k − 3` for every `k ≡ 6 (mod 60)`: `2^60 ≡ 1` and `2^6 ≡ 3 (mod 61)`. -/
theorem sixty_one_dvd {k : ℕ} (hk : k % 60 = 6) : 61 ∣ 2 ^ k - 3 := by
  have h60 : (2 : ℕ) ^ 60 ≡ 1 [MOD 61] := by norm_num
  have h6 : (2 : ℕ) ^ 6 ≡ 3 [MOD 61] := by norm_num
  have hk' : k = k % 60 + 60 * (k / 60) := (Nat.mod_add_div k 60).symm
  have h : (2 : ℕ) ^ k ≡ 2 ^ 6 [MOD 61] := by
    rw [hk', pow_add, pow_mul, hk]
    have h1 : ((2 : ℕ) ^ 60) ^ (k / 60) ≡ 1 [MOD 61] := by
      simpa using h60.pow (k / 60)
    calc (2 : ℕ) ^ 6 * (2 ^ 60) ^ (k / 60) ≡ 2 ^ 6 * 1 [MOD 61] := Nat.ModEq.mul_left _ h1
      _ = (2 : ℕ) ^ 6 := by rw [mul_one]
  have h' : (2 : ℕ) ^ k ≡ 3 [MOD 61] := h.trans h6
  have hplus : (61 : ℕ) ∣ 2 ^ k + 58 := by
    have h0 : (2 : ℕ) ^ k + 58 ≡ 0 [MOD 61] :=
      (h'.add_right 58 |>.trans (by norm_num : (61 : ℕ) ≡ 0 [MOD 61]))
    exact Nat.modEq_zero_iff_dvd.mp h0
  have hle : (61 : ℕ) ≤ 2 ^ k + 58 := by
    have hk6 : 6 ≤ k := by
      have := Nat.mod_lt k (show 0 < 60 by norm_num)
      omega
    have h64 : (64 : ℕ) ≤ 2 ^ k := by
      calc (64 : ℕ) = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk6
    omega
  have hsub : (61 : ℕ) ∣ 2 ^ k + 58 - 61 := Nat.dvd_sub hplus dvd_rfl
  have h2 : 2 ^ k + 58 - 61 = 2 ^ k - 3 := by omega
  rwa [h2] at hsub

/-- Inside the class `k ≡ 6 (mod 60)`, the only element of H2 is `k = 6`. -/
theorem eq_six_of_mem {k : ℕ} (hk : k % 60 = 6) (hp : (2 ^ k - 3).Prime) : k = 6 := by
  have hd : (61 : ℕ) ∣ 2 ^ k - 3 := sixty_one_dvd hk
  have heq : 2 ^ k - 3 = 61 := (hp.dvd_iff_eq (by norm_num : (61 : ℕ) ≠ 1)).mp hd
  have h64 : 2 ^ k = 64 := by omega
  have h64' : (2 : ℕ) ^ k = 2 ^ 6 := by rw [h64]; norm_num
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h64'

/-- **The reduction**: the `k ≡ 0 (mod 12)` class, the surviving `k ≡ 6 (mod 60)`-free part, and the
single exception `k = 6` imply `H2`. -/
theorem main : H1 → H2 → OMA.R_oeis_a220951_R1.H2 := by
  intro h1 h2
  have hsingle : ({6} : Set ℕ).Finite := Set.finite_singleton 6
  refine ((h1.union h2).union hsingle).subset ?_
  rintro k ⟨hmod, hp, hq⟩
  rcases hmod with h | h
  · exact Or.inl (Or.inl ⟨h, hp, hq⟩)
  · by_cases h60 : k % 60 = 6
    · have hk6 : k = 6 := eq_six_of_mem h60 hp
      exact Or.inr (by rw [hk6]; exact Set.mem_singleton 6)
    · exact Or.inl (Or.inr ⟨h, h60, hp, hq⟩)

end OMA.R_oeis_a220951_R1_H2_R1
