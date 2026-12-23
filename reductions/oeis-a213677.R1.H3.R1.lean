import OMAReductions.R_oeis_a213677_R1

/-!
# Reduction oeis-a213677.R1.H3.R1: a seven-prime sieve on `2^k - 5` and `2^k + 7`

The step `H3` asks that only finitely many even `k` make both `2^k - 5` and `2^k + 7` prime.
The order of `2` modulo `p` is given in brackets.

* `11` [10]: `11 ∣ 2^k - 5` when `k % 10 = 4`, `11 ∣ 2^k + 7` when `k % 10 = 2`.
* `29` [28]: `29 ∣ 2^k - 5` when `k % 28 = 22`, `29 ∣ 2^k + 7` when `k % 28 = 26`.
* `19` [18]: `19 ∣ 2^k - 5` when `k % 18 = 16`.
* `71` [35]: `71 ∣ 2^k - 5` when `k % 35 = 28`, `71 ∣ 2^k + 7` when `k % 35 = 6`.
* `113` [28]: `113 ∣ 2^k + 7` when `k % 28 = 24`.
* `23` [11]: `23 ∣ 2^k + 7` when `k % 11 = 4`.
* `37` [36]: `37 ∣ 2^k + 7` when `k % 36 = 14`.

For even `k`: `k % 5 ∉ {2, 4}`, `k % 9 ≠ 7`, `k % 35 ∉ {6, 28}`, `k % 11 ≠ 4`; if `k ≡ 0 (mod 4)`
also `k % 7 ≠ 3`, and if `k ≡ 2 (mod 4)` also `k % 7 ∉ {1, 5}` and `k % 9 ≠ 5`. About `68%`
of the even exponents are eliminated. The exponents `k ≤ 6` are set aside.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a213677_R1_H3_R1

/-- Exponents `k ≡ 0 (mod 4)` passing the sieve. -/
def H1 : Prop :=
  {k : ℕ | (k % 4 = 0 ∧ k % 5 ≠ 2 ∧ k % 5 ≠ 4 ∧ k % 9 ≠ 7 ∧ k % 35 ≠ 6 ∧ k % 35 ≠ 28 ∧
      k % 11 ≠ 4 ∧ k % 7 ≠ 3) ∧
    (2 ^ k - 5).Prime ∧ (2 ^ k + 7).Prime}.Finite

/-- Exponents `k ≡ 2 (mod 4)` passing the sieve. -/
def H2 : Prop :=
  {k : ℕ | (k % 4 = 2 ∧ k % 5 ≠ 2 ∧ k % 5 ≠ 4 ∧ k % 9 ≠ 7 ∧ k % 35 ≠ 6 ∧ k % 35 ≠ 28 ∧
      k % 11 ≠ 4 ∧ k % 7 ≠ 1 ∧ k % 7 ≠ 5 ∧ k % 9 ≠ 5) ∧
    (2 ^ k - 5).Prime ∧ (2 ^ k + 7).Prime}.Finite

lemma pow_mod_of {p o : ℕ} (h0 : 2 ^ o ≡ 1 [MOD p]) (k : ℕ) :
    2 ^ k % p = 2 ^ (k % o) % p := by
  have h := (h0.pow (k / o)).mul_right (2 ^ (k % o))
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at h
  exact h

lemma not_prime_of_dvd {n p : ℕ} (hn : n.Prime) (hd : p ∣ n) (h1 : 1 < p) (h2 : p < n) :
    False := by
  rcases hn.eq_one_or_self_of_dvd p hd with h | h <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a213677_R1.H3 := by
  intro h1 h2
  refine ((Set.finite_le_nat 6).union (h1.union h2)).subset ?_
  intro k hk
  obtain ⟨hr, hp, hq⟩ := hk
  by_cases hk6 : k ≤ 6
  · exact Or.inl hk6
  right
  have hev : k % 2 = 0 := by omega
  have hbig : 128 ≤ 2 ^ k :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 7 ≤ k))
  have m11 := pow_mod_of (p := 11) (o := 10) (by norm_num [Nat.ModEq]) k
  have m29 := pow_mod_of (p := 29) (o := 28) (by norm_num [Nat.ModEq]) k
  have m19 := pow_mod_of (p := 19) (o := 18) (by norm_num [Nat.ModEq]) k
  have m71 := pow_mod_of (p := 71) (o := 35) (by norm_num [Nat.ModEq]) k
  have m113 := pow_mod_of (p := 113) (o := 28) (by norm_num [Nat.ModEq]) k
  have m23 := pow_mod_of (p := 23) (o := 11) (by norm_num [Nat.ModEq]) k
  have m37 := pow_mod_of (p := 37) (o := 36) (by norm_num [Nat.ModEq]) k
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ k := ⟨_, rfl⟩
  rw [← hX] at hp hq hbig m11 m29 m19 m71 m113 m23 m37
  have s5a : k % 5 ≠ 4 := fun h' => by
    rw [show k % 10 = 4 by clear * - h' hev; omega] at m11; norm_num at m11
    exact not_prime_of_dvd hp (p := 11) (by clear * - m11; omega) (by norm_num) (by clear * - hbig; omega)
  have s5b : k % 5 ≠ 2 := fun h' => by
    rw [show k % 10 = 2 by clear * - h' hev; omega] at m11; norm_num at m11
    exact not_prime_of_dvd hq (p := 11) (by clear * - m11; omega) (by norm_num) (by clear * - hbig; omega)
  have s19 : k % 9 ≠ 7 := fun h' => by
    rw [show k % 18 = 16 by clear * - h' hev; omega] at m19; norm_num at m19
    exact not_prime_of_dvd hp (p := 19) (by clear * - m19; omega) (by norm_num) (by clear * - hbig; omega)
  have s71a : k % 35 ≠ 28 := fun h' => by
    rw [h'] at m71; norm_num at m71
    exact not_prime_of_dvd hp (p := 71) (by clear * - m71; omega) (by norm_num) (by clear * - hbig; omega)
  have s71b : k % 35 ≠ 6 := fun h' => by
    rw [h'] at m71; norm_num at m71
    exact not_prime_of_dvd hq (p := 71) (by clear * - m71; omega) (by norm_num) (by clear * - hbig; omega)
  have s23 : k % 11 ≠ 4 := fun h' => by
    rw [h'] at m23; norm_num at m23
    exact not_prime_of_dvd hq (p := 23) (by clear * - m23; omega) (by norm_num) (by clear * - hbig; omega)
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 2) with h | h
  · have s113 : k % 7 ≠ 3 := fun h' => by
      rw [show k % 28 = 24 by clear * - h h'; omega] at m113; norm_num at m113
      exact not_prime_of_dvd hq (p := 113) (by clear * - m113; omega) (by norm_num) (by clear * - hbig; omega)
    rw [hX] at hp hq
    exact Or.inl ⟨⟨h, s5b, s5a, s19, s71b, s71a, s23, s113⟩, hp, hq⟩
  · have s29a : k % 7 ≠ 1 := fun h' => by
      rw [show k % 28 = 22 by clear * - h h'; omega] at m29; norm_num at m29
      exact not_prime_of_dvd hp (p := 29) (by clear * - m29; omega) (by norm_num) (by clear * - hbig; omega)
    have s29b : k % 7 ≠ 5 := fun h' => by
      rw [show k % 28 = 26 by clear * - h h'; omega] at m29; norm_num at m29
      exact not_prime_of_dvd hq (p := 29) (by clear * - m29; omega) (by norm_num) (by clear * - hbig; omega)
    have s37 : k % 9 ≠ 5 := fun h' => by
      rw [show k % 36 = 14 by clear * - h h'; omega] at m37; norm_num at m37
      exact not_prime_of_dvd hq (p := 37) (by clear * - m37; omega) (by norm_num) (by clear * - hbig; omega)
    rw [hX] at hp hq
    exact Or.inr ⟨⟨h, s5b, s5a, s19, s71b, s71a, s23, s29a, s29b, s37⟩, hp, hq⟩

end OMA.R_oeis_a213677_R1_H3_R1
