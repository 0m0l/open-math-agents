import OMAReductions.R_oeis_a222227_R1

/-!
# Reduction oeis-a222227.R1.H2.R1: a seven-prime sieve on `2^k - 3` and `2^k + 13`

The step `H2` asks that only finitely many `k ≡ 2, 8, 10 (mod 12)` make both `2^k - 3` and
`2^k + 13` prime. The order of `2` modulo `p` is given in brackets.

* `11` [10]: `11 ∣ 2^k - 3` when `k % 10 = 8`, `11 ∣ 2^k + 13` when `k % 10 = 6`.
* `17` [8]: `17 ∣ 2^k + 13` when `k % 8 = 2`.
* `19` [18]: `19 ∣ 2^k + 13` when `k % 18 = 14`.
* `37` [36]: `37 ∣ 2^k - 3` when `k % 36 = 26`.
* `61` [60]: `61 ∣ 2^k + 13` when `k % 60 = 10`.
* `29` [28]: `29 ∣ 2^k + 13` when `k % 28 = 4`.

For even `k` the `11`-conditions read `k % 5 ∈ {1, 3}`. In the class `k ≡ 2 (mod 12)` the
primes `19, 37` force `k ≡ 2 (mod 9)`; in `k ≡ 8 (mod 12)` the primes `19, 29` give
`k % 9 ≠ 5`, `k % 7 ≠ 4`; in `k ≡ 10 (mod 12)` the prime `61` gives `k % 5 ≠ 0`.
About `79%` of the exponents in these classes are eliminated. The exponents `k ≤ 6` are
set aside.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a222227_R1_H2_R1

/-- Exponents `k ≡ 2 (mod 12)` passing the sieve. -/
def H1 : Prop :=
  {k : ℕ | (k % 12 = 2 ∧ k % 5 ≠ 1 ∧ k % 5 ≠ 3 ∧ k % 8 ≠ 2 ∧ k % 9 = 2) ∧
    (2 ^ k - 3).Prime ∧ (2 ^ k + 13).Prime}.Finite

/-- Exponents `k ≡ 8 (mod 12)` passing the sieve. -/
def H2 : Prop :=
  {k : ℕ | (k % 12 = 8 ∧ k % 5 ≠ 1 ∧ k % 5 ≠ 3 ∧ k % 9 ≠ 5 ∧ k % 7 ≠ 4) ∧
    (2 ^ k - 3).Prime ∧ (2 ^ k + 13).Prime}.Finite

/-- Exponents `k ≡ 10 (mod 12)` passing the sieve. -/
def H3 : Prop :=
  {k : ℕ | (k % 12 = 10 ∧ (k % 5 = 2 ∨ k % 5 = 4) ∧ k % 8 ≠ 2) ∧
    (2 ^ k - 3).Prime ∧ (2 ^ k + 13).Prime}.Finite

lemma pow_mod_of {p o : ℕ} (h0 : 2 ^ o ≡ 1 [MOD p]) (k : ℕ) :
    2 ^ k % p = 2 ^ (k % o) % p := by
  have h := (h0.pow (k / o)).mul_right (2 ^ (k % o))
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at h
  exact h

lemma not_prime_of_dvd {n p : ℕ} (hn : n.Prime) (hd : p ∣ n) (h1 : 1 < p) (h2 : p < n) :
    False := by
  rcases hn.eq_one_or_self_of_dvd p hd with h | h <;> omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a222227_R1.H2 := by
  intro h1 h2 h3
  refine ((Set.finite_le_nat 6).union (h1.union (h2.union h3))).subset ?_
  intro k hk
  obtain ⟨hr, hp, hq⟩ := hk
  by_cases hk6 : k ≤ 6
  · exact Or.inl hk6
  right
  have hev : k % 2 = 0 := by rcases hr with h | h | h <;> omega
  have hbig : 128 ≤ 2 ^ k :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 7 ≤ k))
  have m11 := pow_mod_of (p := 11) (o := 10) (by norm_num [Nat.ModEq]) k
  have m17 := pow_mod_of (p := 17) (o := 8) (by norm_num [Nat.ModEq]) k
  have m19 := pow_mod_of (p := 19) (o := 18) (by norm_num [Nat.ModEq]) k
  have m37 := pow_mod_of (p := 37) (o := 36) (by norm_num [Nat.ModEq]) k
  have m61 := pow_mod_of (p := 61) (o := 60) (by norm_num [Nat.ModEq]) k
  have m29 := pow_mod_of (p := 29) (o := 28) (by norm_num [Nat.ModEq]) k
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ k := ⟨_, rfl⟩
  rw [← hX] at hp hq hbig m11 m17 m19 m37 m61 m29
  have s5a : k % 5 ≠ 3 := fun h => by
    rw [show k % 10 = 8 by clear * - h hev; omega] at m11; norm_num at m11
    exact not_prime_of_dvd hp (p := 11) (by omega) (by norm_num) (by omega)
  have s5b : k % 5 ≠ 1 := fun h => by
    rw [show k % 10 = 6 by clear * - h hev; omega] at m11; norm_num at m11
    exact not_prime_of_dvd hq (p := 11) (by omega) (by norm_num) (by omega)
  have s17 : k % 8 ≠ 2 := fun h => by
    rw [h] at m17; norm_num at m17
    exact not_prime_of_dvd hq (p := 17) (by omega) (by norm_num) (by omega)
  have s19 : k % 9 ≠ 5 := fun h => by
    rw [show k % 18 = 14 by clear * - h hev; omega] at m19; norm_num at m19
    exact not_prime_of_dvd hq (p := 19) (by omega) (by norm_num) (by omega)
  rw [hX] at hp hq
  rcases hr with h | h | h
  · have s37 : k % 9 ≠ 8 := fun h' => by
      rw [show k % 36 = 26 by clear * - h h' hev; omega] at m37; norm_num at m37
      rw [← hX] at hp
      exact not_prime_of_dvd hp (p := 37) (by omega) (by norm_num) (by omega)
    exact Or.inl ⟨⟨h, s5b, s5a, s17, by clear * - h s19 s37; omega⟩, hp, hq⟩
  · have s29 : k % 7 ≠ 4 := fun h' => by
      rw [show k % 28 = 4 by clear * - h h' hev; omega] at m29; norm_num at m29
      rw [← hX] at hq
      exact not_prime_of_dvd hq (p := 29) (by omega) (by norm_num) (by omega)
    exact Or.inr (Or.inl ⟨⟨h, s5b, s5a, s19, s29⟩, hp, hq⟩)
  · have s61 : k % 5 ≠ 0 := fun h' => by
      rw [show k % 60 = 10 by clear * - h h' hev; omega] at m61; norm_num at m61
      rw [← hX] at hq
      exact not_prime_of_dvd hq (p := 61) (by omega) (by norm_num) (by omega)
    exact Or.inr (Or.inr ⟨⟨h, by clear * - s5a s5b s61; omega, s17⟩, hp, hq⟩)

end OMA.R_oeis_a222227_R1_H2_R1
