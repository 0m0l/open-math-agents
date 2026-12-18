import OMAReductions.R_oeis_a222424_R1

/-!
# Reduction oeis-a222424.R1.H3.R1: a five-prime sieve on `2^k - 9` and `2^k + 5`

The step `H3` asks that only finitely many `k ≡ 5, 9, 11 (mod 12)` make both `2^k - 9` and
`2^k + 5` prime. The order of `2` modulo `p` is given in brackets.

* `11` [10]: `11 ∣ 2^k + 5` when `k % 10 = 9`.
* `41` [20]: `41 ∣ 2^k - 9` when `k % 20 = 15`, `41 ∣ 2^k + 5` when `k % 20 = 17`.
* `23` [11]: `23 ∣ 2^k - 9` when `k % 11 = 5`, `23 ∣ 2^k + 5` when `k % 11 = 6`.
* `17` [8]: `17 ∣ 2^k - 9` when `k % 8 = 7`.
* `37` [36]: `37 ∣ 2^k + 5` when `k % 36 = 5`.

For odd `k` these read `k % 5 ≠ 4` and `k % 11 ∉ {5, 6}`; in the classes `5, 9 (mod 12)` also
`k % 5 ≠ 2`, and in class `5` also `k % 9 ≠ 5`; in class `11` also `k % 5 ≠ 0` and
`k % 8 = 3`. About `64%` of the exponents in these classes are eliminated. The exponents
`k ≤ 6` are set aside.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a222424_R1_H3_R1

/-- Exponents `k ≡ 5 (mod 12)` passing the sieve. -/
def H1 : Prop :=
  {k : ℕ | (k % 12 = 5 ∧ k % 5 ≠ 4 ∧ k % 5 ≠ 2 ∧ k % 11 ≠ 5 ∧ k % 11 ≠ 6 ∧ k % 9 ≠ 5) ∧
    (2 ^ k - 9).Prime ∧ (2 ^ k + 5).Prime}.Finite

/-- Exponents `k ≡ 9 (mod 12)` passing the sieve. -/
def H2 : Prop :=
  {k : ℕ | (k % 12 = 9 ∧ k % 5 ≠ 4 ∧ k % 5 ≠ 2 ∧ k % 11 ≠ 5 ∧ k % 11 ≠ 6) ∧
    (2 ^ k - 9).Prime ∧ (2 ^ k + 5).Prime}.Finite

/-- Exponents `k ≡ 11 (mod 12)` passing the sieve. -/
def H3 : Prop :=
  {k : ℕ | (k % 12 = 11 ∧ k % 5 ≠ 4 ∧ k % 5 ≠ 0 ∧ k % 11 ≠ 5 ∧ k % 11 ≠ 6 ∧ k % 8 = 3) ∧
    (2 ^ k - 9).Prime ∧ (2 ^ k + 5).Prime}.Finite

lemma pow_mod_of {p o : ℕ} (h0 : 2 ^ o ≡ 1 [MOD p]) (k : ℕ) :
    2 ^ k % p = 2 ^ (k % o) % p := by
  have h := (h0.pow (k / o)).mul_right (2 ^ (k % o))
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at h
  exact h

lemma not_prime_of_dvd {n p : ℕ} (hn : n.Prime) (hd : p ∣ n) (h1 : 1 < p) (h2 : p < n) :
    False := by
  rcases hn.eq_one_or_self_of_dvd p hd with h | h <;> omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a222424_R1.H3 := by
  intro h1 h2 h3
  refine ((Set.finite_le_nat 6).union (h1.union (h2.union h3))).subset ?_
  intro k hk
  obtain ⟨hr, hp, hq⟩ := hk
  by_cases hk6 : k ≤ 6
  · exact Or.inl hk6
  right
  have hodd : k % 2 = 1 := by rcases hr with h | h | h <;> omega
  have hbig : 128 ≤ 2 ^ k :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 7 ≤ k))
  have m11 := pow_mod_of (p := 11) (o := 10) (by norm_num [Nat.ModEq]) k
  have m41 := pow_mod_of (p := 41) (o := 20) (by norm_num [Nat.ModEq]) k
  have m23 := pow_mod_of (p := 23) (o := 11) (by norm_num [Nat.ModEq]) k
  have m17 := pow_mod_of (p := 17) (o := 8) (by norm_num [Nat.ModEq]) k
  have m37 := pow_mod_of (p := 37) (o := 36) (by norm_num [Nat.ModEq]) k
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ k := ⟨_, rfl⟩
  rw [← hX] at hp hq hbig m11 m41 m23 m17 m37
  have s11 : k % 5 ≠ 4 := fun h' => by
    rw [show k % 10 = 9 by clear * - h' hodd; omega] at m11; norm_num at m11
    exact not_prime_of_dvd hq (p := 11) (by omega) (by norm_num) (by omega)
  have s23a : k % 11 ≠ 5 := fun h' => by
    rw [h'] at m23; norm_num at m23
    exact not_prime_of_dvd hp (p := 23) (by omega) (by norm_num) (by omega)
  have s23b : k % 11 ≠ 6 := fun h' => by
    rw [h'] at m23; norm_num at m23
    exact not_prime_of_dvd hq (p := 23) (by omega) (by norm_num) (by omega)
  rcases hr with h | h | h
  · have s41 : k % 5 ≠ 2 := fun h' => by
      rw [show k % 20 = 17 by clear * - h h'; omega] at m41; norm_num at m41
      exact not_prime_of_dvd hq (p := 41) (by omega) (by norm_num) (by omega)
    have s37 : k % 9 ≠ 5 := fun h' => by
      rw [show k % 36 = 5 by clear * - h h'; omega] at m37; norm_num at m37
      exact not_prime_of_dvd hq (p := 37) (by omega) (by norm_num) (by omega)
    rw [hX] at hp hq
    exact Or.inl ⟨⟨h, s11, s41, s23a, s23b, s37⟩, hp, hq⟩
  · have s41 : k % 5 ≠ 2 := fun h' => by
      rw [show k % 20 = 17 by clear * - h h'; omega] at m41; norm_num at m41
      exact not_prime_of_dvd hq (p := 41) (by omega) (by norm_num) (by omega)
    rw [hX] at hp hq
    exact Or.inr (Or.inl ⟨⟨h, s11, s41, s23a, s23b⟩, hp, hq⟩)
  · have s41 : k % 5 ≠ 0 := fun h' => by
      rw [show k % 20 = 15 by clear * - h h'; omega] at m41; norm_num at m41
      exact not_prime_of_dvd hp (p := 41) (by omega) (by norm_num) (by omega)
    have s17 : k % 8 ≠ 7 := fun h' => by
      rw [h'] at m17; norm_num at m17
      exact not_prime_of_dvd hp (p := 17) (by omega) (by norm_num) (by omega)
    rw [hX] at hp hq
    exact Or.inr (Or.inr ⟨⟨h, s11, s41, s23a, s23b, by clear * - h s17; omega⟩, hp, hq⟩)

end OMA.R_oeis_a222424_R1_H3_R1
