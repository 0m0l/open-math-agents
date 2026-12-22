import OMAReductions.R_oeis_a213677_R1

/-!
# Reduction oeis-a213677.R1.H4.R1: even exponents factor, odd ones are sieved

The step `H4` asks that only finitely many `k` with `k % 12 = 0` or `k % 12 = 3` make both
`2^k - 9` and `2^k + 3` prime.

* `k % 12 = 0`, `k ≥ 12`: with `y = 2^(k/2) ≥ 64`, `2^k - 9 = (y - 3) (y + 3)` is composite.
  (This factorization was pointed out in a desk note by @yy5652-hash.)
* `k % 12 = 3`: the primes `11, 17, 41` divide `2^120 - 1`, so `2^k` modulo
  `11 * 17 * 41 * 61 = 467687` depends only on `k % 120`. Seven of the ten classes are
  eliminated: `11` divides `2^k + 3` for `k % 120 = 3, 63`; `17` divides `2^k - 9` for
  `k % 120 = 15, 39, 87, 111`; `41` divides `2^k - 9` for `k % 120 = 75`.
* In the three remaining classes `k % 120 = 27, 51, 99`, four more primes sieve further:
  `23 ∣ 2^k - 9` when `k % 11 = 5`, `29 ∣ 2^k + 3` when `k % 28 = 19`,
  `47 ∣ 2^k - 9` when `k % 23 = 15`, and `71 ∣ 2^k - 9` when `k % 35 = 32`.

For `k ≥ 12` every number involved exceeds these primes; `k = 0, 3` give `2^k - 9 = 0`.
The open remainder is one hypothesis per surviving class modulo `120`.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a213677_R1_H4_R1

/-- The class `k % 120 = 27`. -/
def H1 : Prop :=
  {k : ℕ | (k % 120 = 27 ∧ (k % 11 ≠ 5 ∧ k % 28 ≠ 19 ∧ k % 23 ≠ 15 ∧ k % 35 ≠ 32)) ∧ (2 ^ k - 9).Prime ∧ (2 ^ k + 3).Prime}.Finite

/-- The class `k % 120 = 51`. -/
def H2 : Prop :=
  {k : ℕ | (k % 120 = 51 ∧ (k % 11 ≠ 5 ∧ k % 28 ≠ 19 ∧ k % 23 ≠ 15 ∧ k % 35 ≠ 32)) ∧ (2 ^ k - 9).Prime ∧ (2 ^ k + 3).Prime}.Finite

/-- The class `k % 120 = 99`. -/
def H3 : Prop :=
  {k : ℕ | (k % 120 = 99 ∧ (k % 11 ≠ 5 ∧ k % 28 ≠ 19 ∧ k % 23 ≠ 15 ∧ k % 35 ≠ 32)) ∧ (2 ^ k - 9).Prime ∧ (2 ^ k + 3).Prime}.Finite

lemma pow_mod_of {p o : ℕ} (h0 : 2 ^ o ≡ 1 [MOD p]) (k : ℕ) :
    2 ^ k % p = 2 ^ (k % o) % p := by
  have h := (h0.pow (k / o)).mul_right (2 ^ (k % o))
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at h
  exact h

lemma not_prime_of_dvd {n p : ℕ} (hn : n.Prime) (hd : p ∣ n) (h1 : 1 < p) (h2 : p < n) :
    False := by
  rcases hn.eq_one_or_self_of_dvd p hd with h | h <;> omega

/-- Even exponents: `2^k - 9` is a difference of squares. -/
lemma even_case {k : ℕ} (hk : 12 ≤ k) (h2 : k % 2 = 0) (hp : (2 ^ k - 9).Prime) : False := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 ^ (k / 2) := ⟨_, rfl⟩
  have hk2 : k = 2 * (k / 2) := by omega
  have hsq : 2 ^ k = Y * Y := by rw [hY, ← pow_add]; congr 1; omega
  have hY64 : 64 ≤ Y := by
    rw [hY]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 6 ≤ k / 2))
  obtain ⟨Z, rfl⟩ : ∃ Z, Y = Z + 3 := ⟨Y - 3, by omega⟩
  have hexp : (Z + 3) * (Z + 3) = Z * (Z + 6) + 9 := by ring
  have hfac : 2 ^ k - 9 = Z * (Z + 6) := by rw [hsq, hexp, Nat.add_sub_cancel]
  rw [hfac] at hp
  have hZ : 1 < Z := by omega
  exact not_prime_of_dvd hp (Dvd.intro_left Z rfl) (by omega)
    (by nlinarith)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a213677_R1.H4 := by
  intro h1 h2 h3
  refine ((Set.finite_le_nat 3).union (h1.union (h2.union h3))).subset ?_
  intro k hk
  obtain ⟨hr, hp, hq⟩ := hk
  by_cases hk3 : k ≤ 3
  · exact Or.inl hk3
  right
  have hk12 : 12 ≤ k := by omega
  rcases hr with hr0 | hr3
  · exact (even_case hk12 (by omega) hp).elim
  have hbig : 4096 ≤ 2 ^ k :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk12)
  have hmod := pow_mod_of (p := 467687) (o := 120) (by norm_num [Nat.ModEq]) k
  have m23 := pow_mod_of (p := 23) (o := 11) (by norm_num [Nat.ModEq]) k
  have m29 := pow_mod_of (p := 29) (o := 28) (by norm_num [Nat.ModEq]) k
  have m47 := pow_mod_of (p := 47) (o := 23) (by norm_num [Nat.ModEq]) k
  have m71 := pow_mod_of (p := 71) (o := 35) (by norm_num [Nat.ModEq]) k
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ k := ⟨_, rfl⟩
  have hp' := hp
  have hq' := hq
  rw [← hX] at hp' hq' hbig hmod m23 m29 m47 m71
  have hS : (k % 11 ≠ 5 ∧ k % 28 ≠ 19 ∧ k % 23 ≠ 15 ∧ k % 35 ≠ 32) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [h] at m23; norm_num at m23
      exact not_prime_of_dvd hp' (p := 23) (by omega) (by norm_num) (by omega)
    · rw [h] at m29; norm_num at m29
      exact not_prime_of_dvd hq' (p := 29) (by omega) (by norm_num) (by omega)
    · rw [h] at m47; norm_num at m47
      exact not_prime_of_dvd hp' (p := 47) (by omega) (by norm_num) (by omega)
    · rw [h] at m71; norm_num at m71
      exact not_prime_of_dvd hp' (p := 71) (by omega) (by norm_num) (by omega)
  have hcases : k % 120 = 3 ∨ k % 120 = 15 ∨ k % 120 = 27 ∨ k % 120 = 39 ∨ k % 120 = 51 ∨
      k % 120 = 63 ∨ k % 120 = 75 ∨ k % 120 = 87 ∨ k % 120 = 99 ∨ k % 120 = 111 := by
    omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h <;>
    rw [h] at hmod <;> norm_num at hmod <;>
    first
    | exact Or.inl ⟨⟨h, hS⟩, hp, hq⟩
    | exact Or.inr (Or.inl ⟨⟨h, hS⟩, hp, hq⟩)
    | exact Or.inr (Or.inr ⟨⟨h, hS⟩, hp, hq⟩)
    | exact (not_prime_of_dvd hq' (p := 11) (by omega) (by norm_num) (by omega)).elim
    | exact (not_prime_of_dvd hp' (p := 17) (by omega) (by norm_num) (by omega)).elim
    | exact (not_prime_of_dvd hp' (p := 41) (by omega) (by norm_num) (by omega)).elim

end OMA.R_oeis_a213677_R1_H4_R1
