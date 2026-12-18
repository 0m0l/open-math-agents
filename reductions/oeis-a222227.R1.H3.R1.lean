import OMAReductions.R_oeis_a222227_R1

/-!
# Reduction oeis-a222227.R1.H3.R1: a four-prime sieve on `2^k - 7` and `2^k + 9`

The step `H3` asks that only finitely many `k ≡ 3, 7 (mod 12)` make both `2^k - 7` and
`2^k + 9` prime. The order of `2` modulo `p` is given in brackets.

* `17` [8]: `17 ∣ 2^k + 9` when `k % 8 = 3`.
* `11` [10]: `11 ∣ 2^k - 7` when `k % 10 = 7`, `11 ∣ 2^k + 9` when `k % 10 = 1`.
* `73` [9]: `73 ∣ 2^k + 9` when `k % 9 = 6`.
* `67` [66]: `67 ∣ 2^k + 9` when `k % 66 = 45`.

Both classes have `k ≡ 3 (mod 4)`, so `k % 8 = 7` is forced, and `k % 5 ∉ {1, 2}`. In the
class `k ≡ 3 (mod 12)` also `k % 9 ≠ 6` and `k % 11 ≠ 1`. About `77%` of the exponents in
these classes are eliminated. The exponents `k ≤ 6` are set aside.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a222227_R1_H3_R1

/-- Exponents `k ≡ 3 (mod 12)` passing the sieve. -/
def H1 : Prop :=
  {k : ℕ | (k % 12 = 3 ∧ k % 8 = 7 ∧ k % 5 ≠ 1 ∧ k % 5 ≠ 2 ∧ k % 9 ≠ 6 ∧ k % 11 ≠ 1) ∧
    (2 ^ k - 7).Prime ∧ (2 ^ k + 9).Prime}.Finite

/-- Exponents `k ≡ 7 (mod 12)` passing the sieve. -/
def H2 : Prop :=
  {k : ℕ | (k % 12 = 7 ∧ k % 8 = 7 ∧ k % 5 ≠ 1 ∧ k % 5 ≠ 2) ∧
    (2 ^ k - 7).Prime ∧ (2 ^ k + 9).Prime}.Finite

lemma pow_mod_of {p o : ℕ} (h0 : 2 ^ o ≡ 1 [MOD p]) (k : ℕ) :
    2 ^ k % p = 2 ^ (k % o) % p := by
  have h := (h0.pow (k / o)).mul_right (2 ^ (k % o))
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at h
  exact h

lemma not_prime_of_dvd {n p : ℕ} (hn : n.Prime) (hd : p ∣ n) (h1 : 1 < p) (h2 : p < n) :
    False := by
  rcases hn.eq_one_or_self_of_dvd p hd with h | h <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a222227_R1.H3 := by
  intro h1 h2
  refine ((Set.finite_le_nat 6).union (h1.union h2)).subset ?_
  intro k hk
  obtain ⟨hr, hp, hq⟩ := hk
  by_cases hk6 : k ≤ 6
  · exact Or.inl hk6
  right
  have hodd : k % 4 = 3 := by rcases hr with h | h <;> omega
  have hbig : 128 ≤ 2 ^ k :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 7 ≤ k))
  have m17 := pow_mod_of (p := 17) (o := 8) (by norm_num [Nat.ModEq]) k
  have m11 := pow_mod_of (p := 11) (o := 10) (by norm_num [Nat.ModEq]) k
  have m73 := pow_mod_of (p := 73) (o := 9) (by norm_num [Nat.ModEq]) k
  have m67 := pow_mod_of (p := 67) (o := 66) (by norm_num [Nat.ModEq]) k
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ k := ⟨_, rfl⟩
  rw [← hX] at hp hq hbig m17 m11 m73 m67
  have s17 : k % 8 ≠ 3 := fun h' => by
    rw [h'] at m17; norm_num at m17
    exact not_prime_of_dvd hq (p := 17) (by omega) (by norm_num) (by omega)
  have s11a : k % 5 ≠ 2 := fun h' => by
    rw [show k % 10 = 7 by clear * - h' hodd; omega] at m11; norm_num at m11
    exact not_prime_of_dvd hp (p := 11) (by omega) (by norm_num) (by omega)
  have s11b : k % 5 ≠ 1 := fun h' => by
    rw [show k % 10 = 1 by clear * - h' hodd; omega] at m11; norm_num at m11
    exact not_prime_of_dvd hq (p := 11) (by omega) (by norm_num) (by omega)
  rw [hX] at hp hq
  rcases hr with h | h
  · rw [← hX] at hp hq
    have s73 : k % 9 ≠ 6 := fun h' => by
      rw [h'] at m73; norm_num at m73
      exact not_prime_of_dvd hq (p := 73) (by omega) (by norm_num) (by omega)
    have s67 : k % 11 ≠ 1 := fun h' => by
      rw [show k % 66 = 45 by clear * - h h'; omega] at m67; norm_num at m67
      exact not_prime_of_dvd hq (p := 67) (by omega) (by norm_num) (by omega)
    rw [hX] at hp hq
    exact Or.inl ⟨⟨h, by clear * - hodd s17; omega, s11b, s11a, s73, s67⟩, hp, hq⟩
  · exact Or.inr ⟨⟨h, by clear * - hodd s17; omega, s11b, s11a⟩, hp, hq⟩

end OMA.R_oeis_a222227_R1_H3_R1
