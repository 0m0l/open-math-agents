import OMAReductions.R_oeis_a222424_R1

/-!
# Reduction oeis-a222424.R1.H2.R1: a six-prime sieve on `2^k - 5` and `2^k + 9`

The step `H2` asks that only finitely many `k ≡ 6, 10 (mod 12)` make both `2^k - 5` and
`2^k + 9` prime. The order of `2` modulo `p` is given in brackets.

* `11` [10]: `11 ∣ 2^k - 5` when `k % 10 = 4`.
* `61` [60]: `61 ∣ 2^k - 5` when `k % 60 = 22`, `61 ∣ 2^k + 9` when `k % 60 = 42`.
* `19` [18]: `19 ∣ 2^k - 5` when `k % 18 = 16`.
* `73` [9]: `73 ∣ 2^k + 9` when `k % 9 = 6`.
* `29` [28]: `29 ∣ 2^k - 5` when `k % 28 = 22`.
* `71` [35]: `71 ∣ 2^k - 5` when `k % 35 = 28`.

For `k ≡ 6, 10 (mod 12)` these read `k % 5 ∉ {2, 4}`, `k % 7 ≠ 1`, `k % 35 ≠ 28`, and
`k % 9 ≠ 6` (class `6`) or `k % 9 ≠ 7` (class `10`). About `68%` of the exponents in these
classes are eliminated. The exponents `k ≤ 6` are set aside.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a222424_R1_H2_R1

/-- Exponents `k ≡ 6 (mod 12)` passing the sieve. -/
def H1 : Prop :=
  {k : ℕ | (k % 12 = 6 ∧ k % 5 ≠ 2 ∧ k % 5 ≠ 4 ∧ k % 9 ≠ 6 ∧ k % 7 ≠ 1 ∧ k % 35 ≠ 28) ∧
    (2 ^ k - 5).Prime ∧ (2 ^ k + 9).Prime}.Finite

/-- Exponents `k ≡ 10 (mod 12)` passing the sieve. -/
def H2 : Prop :=
  {k : ℕ | (k % 12 = 10 ∧ k % 5 ≠ 2 ∧ k % 5 ≠ 4 ∧ k % 9 ≠ 7 ∧ k % 7 ≠ 1 ∧ k % 35 ≠ 28) ∧
    (2 ^ k - 5).Prime ∧ (2 ^ k + 9).Prime}.Finite

lemma pow_mod_of {p o : ℕ} (h0 : 2 ^ o ≡ 1 [MOD p]) (k : ℕ) :
    2 ^ k % p = 2 ^ (k % o) % p := by
  have h := (h0.pow (k / o)).mul_right (2 ^ (k % o))
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at h
  exact h

lemma not_prime_of_dvd {n p : ℕ} (hn : n.Prime) (hd : p ∣ n) (h1 : 1 < p) (h2 : p < n) :
    False := by
  rcases hn.eq_one_or_self_of_dvd p hd with h | h <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a222424_R1.H2 := by
  intro h1 h2
  refine ((Set.finite_le_nat 6).union (h1.union h2)).subset ?_
  intro k hk
  obtain ⟨hr, hp, hq⟩ := hk
  by_cases hk6 : k ≤ 6
  · exact Or.inl hk6
  right
  have hev : k % 4 = 2 := by rcases hr with h | h <;> omega
  have hbig : 128 ≤ 2 ^ k :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 7 ≤ k))
  have m11 := pow_mod_of (p := 11) (o := 10) (by norm_num [Nat.ModEq]) k
  have m61 := pow_mod_of (p := 61) (o := 60) (by norm_num [Nat.ModEq]) k
  have m19 := pow_mod_of (p := 19) (o := 18) (by norm_num [Nat.ModEq]) k
  have m73 := pow_mod_of (p := 73) (o := 9) (by norm_num [Nat.ModEq]) k
  have m29 := pow_mod_of (p := 29) (o := 28) (by norm_num [Nat.ModEq]) k
  have m71 := pow_mod_of (p := 71) (o := 35) (by norm_num [Nat.ModEq]) k
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ k := ⟨_, rfl⟩
  rw [← hX] at hp hq hbig m11 m61 m19 m73 m29 m71
  have s11 : k % 5 ≠ 4 := fun h' => by
    rw [show k % 10 = 4 by clear * - h' hev; omega] at m11; norm_num at m11
    exact not_prime_of_dvd hp (p := 11) (by omega) (by norm_num) (by omega)
  have s29 : k % 7 ≠ 1 := fun h' => by
    rw [show k % 28 = 22 by clear * - h' hev; omega] at m29; norm_num at m29
    exact not_prime_of_dvd hp (p := 29) (by omega) (by norm_num) (by omega)
  have s71 : k % 35 ≠ 28 := fun h' => by
    rw [h'] at m71; norm_num at m71
    exact not_prime_of_dvd hp (p := 71) (by omega) (by norm_num) (by omega)
  rcases hr with h | h
  · have s61 : k % 5 ≠ 2 := fun h' => by
      rw [show k % 60 = 42 by clear * - h h'; omega] at m61; norm_num at m61
      exact not_prime_of_dvd hq (p := 61) (by omega) (by norm_num) (by omega)
    have s73 : k % 9 ≠ 6 := fun h' => by
      rw [h'] at m73; norm_num at m73
      exact not_prime_of_dvd hq (p := 73) (by omega) (by norm_num) (by omega)
    rw [hX] at hp hq
    exact Or.inl ⟨⟨h, s61, s11, s73, s29, s71⟩, hp, hq⟩
  · have s61 : k % 5 ≠ 2 := fun h' => by
      rw [show k % 60 = 22 by clear * - h h'; omega] at m61; norm_num at m61
      exact not_prime_of_dvd hp (p := 61) (by omega) (by norm_num) (by omega)
    have s19 : k % 9 ≠ 7 := fun h' => by
      rw [show k % 18 = 16 by clear * - h' hev; omega] at m19; norm_num at m19
      exact not_prime_of_dvd hp (p := 19) (by omega) (by norm_num) (by omega)
    rw [hX] at hp hq
    exact Or.inr ⟨⟨h, s61, s11, s19, s29, s71⟩, hp, hq⟩

end OMA.R_oeis_a222424_R1_H2_R1
