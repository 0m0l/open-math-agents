import OMAReductions.R_oeis_a213677_R1

/-!
# Reduction oeis-a213677.R1.H2.R1: a covering sieve modulo 180

The step `H2` asks that only finitely many `k` with `k % 12 ∈ {1, 5, 6, 9, 10}` make both
`2^k - 3` and `2^k + 9` prime. The primes `11, 19, 37, 41, 61, 73, 181` divide `2^180 - 1`
(the orders of `2` are `10, 18, 36, 20, 60, 9, 180`), so `2^k` modulo their product
`N = 255542498629` depends only on `k % 180`. Of the 75 classes modulo `180` allowed by `H2`,
46 are eliminated outright:

* `11` divides `2^k - 3` for `k % 180 ∈ {18, 58, 78, 118, 138, 178}`;
* `11` divides `2^k + 9` for `k % 180 ∈ {1, 21, 41, 61, 81, 101, 121, 141, 161}`;
* `19` divides `2^k - 3` for `k % 180 ∈ {13, 49, 85, 157}`;
* `19` divides `2^k + 9` for `k % 180 ∈ {17, 53, 89, 125}`;
* `37` divides `2^k + 9` for `k % 180 ∈ {34, 70, 106, 142}`;
* `41` divides `2^k + 9` for `k % 180 ∈ {5, 25, 45, 65, 105, 145, 165}`;
* `61` divides `2^k - 3` for `k % 180 ∈ {6, 66, 126}`;
* `61` divides `2^k + 9` for `k % 180 ∈ {42, 102, 162}`;
* `73` divides `2^k + 9` for `k % 180 ∈ {33, 69, 114, 150, 177}`;
* `181` divides `2^k + 9` for `k % 180 ∈ {22}`;

In the 29 surviving classes, further primes sieve more:
  `17 ∣ 2^k + 9` when `k % 8 = 3`,
  `23 ∣ 2^k - 3` when `k % 11 = 8`,
  `29 ∣ 2^k - 3` when `k % 28 = 5`,
  `29 ∣ 2^k + 9` when `k % 28 = 24`,
  `47 ∣ 2^k - 3` when `k % 23 = 19`,
  `71 ∣ 2^k - 3` when `k % 35 = 16`.
For `k ≥ 12` every number involved exceeds these primes, so it is not prime. What remains is
split by the parity of `k`:

* `H1`: the 18 odd surviving classes modulo `180`;
* `H2`: the 11 even surviving classes modulo `180`.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a213677_R1_H2_R1

/-- Odd surviving classes modulo `180`. -/
def H1 : Prop :=
  {k : ℕ | (k % 180 ∈ ([9, 29, 37, 57, 73, 77, 93, 97, 109, 113, 117, 129, 133, 137, 149, 153, 169, 173] : List ℕ) ∧
      (k % 8 ≠ 3 ∧ k % 11 ≠ 8 ∧ k % 28 ≠ 5 ∧ k % 28 ≠ 24 ∧ k % 23 ≠ 19 ∧ k % 35 ≠ 16)) ∧
    (2 ^ k - 3).Prime ∧ (2 ^ k + 9).Prime}.Finite

/-- Even surviving classes modulo `180`. -/
def H2 : Prop :=
  {k : ℕ | (k % 180 ∈ ([10, 30, 46, 54, 82, 90, 94, 130, 154, 166, 174] : List ℕ) ∧
      (k % 8 ≠ 3 ∧ k % 11 ≠ 8 ∧ k % 28 ≠ 5 ∧ k % 28 ≠ 24 ∧ k % 23 ≠ 19 ∧ k % 35 ≠ 16)) ∧
    (2 ^ k - 3).Prime ∧ (2 ^ k + 9).Prime}.Finite

lemma pow_mod_of {p o : ℕ} (h0 : 2 ^ o ≡ 1 [MOD p]) (k : ℕ) :
    2 ^ k % p = 2 ^ (k % o) % p := by
  have h := (h0.pow (k / o)).mul_right (2 ^ (k % o))
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at h
  exact h

lemma not_prime_of_dvd {n p : ℕ} (hn : n.Prime) (hd : p ∣ n) (h1 : 1 < p) (h2 : p < n) :
    False := by
  rcases hn.eq_one_or_self_of_dvd p hd with h | h <;> omega

set_option maxHeartbeats 2000000 in
/-- The sieve table modulo `180`, checked by the kernel. -/
lemma table : ∀ r : Fin 180, (r.val % 12 = 1 ∨ r.val % 12 = 5 ∨ r.val % 12 = 6 ∨
    r.val % 12 = 9 ∨ r.val % 12 = 10) →
    (r.val ∈ ([9, 29, 37, 57, 73, 77, 93, 97, 109, 113, 117, 129, 133, 137, 149, 153, 169, 173] : List ℕ) ∨
      r.val ∈ ([10, 30, 46, 54, 82, 90, 94, 130, 154, 166, 174] : List ℕ)) ∨
    ∃ p ∈ ([11, 19, 37, 41, 61, 73, 181] : List ℕ),
      (2 ^ r.val % 255542498629 + 255542498629 - 3) % p = 0 ∨ (2 ^ r.val % 255542498629 + 9) % p = 0 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_oeis_a213677_R1.H2 := by
  intro h1 h2
  refine ((Set.finite_le_nat 11).union (h1.union h2)).subset ?_
  intro k hk
  obtain ⟨hr, hp, hq⟩ := hk
  by_cases hk11 : k ≤ 11
  · exact Or.inl hk11
  right
  have hbig : 4096 ≤ 2 ^ k :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 12 ≤ k))
  have hmod := pow_mod_of (p := 255542498629) (o := 180) (by norm_num [Nat.ModEq]) k
  have m17 := pow_mod_of (p := 17) (o := 8) (by norm_num [Nat.ModEq]) k
  have m23 := pow_mod_of (p := 23) (o := 11) (by norm_num [Nat.ModEq]) k
  have m29 := pow_mod_of (p := 29) (o := 28) (by norm_num [Nat.ModEq]) k
  have m47 := pow_mod_of (p := 47) (o := 23) (by norm_num [Nat.ModEq]) k
  have m71 := pow_mod_of (p := 71) (o := 35) (by norm_num [Nat.ModEq]) k
  have ht := table ⟨k % 180, Nat.mod_lt _ (by norm_num)⟩ (by simp only; omega)
  simp only at ht
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ k := ⟨_, rfl⟩
  have hp' := hp
  have hq' := hq
  rw [← hX] at hp' hq' hbig hmod m17 m23 m29 m47 m71
  have hS : (k % 8 ≠ 3 ∧ k % 11 ≠ 8 ∧ k % 28 ≠ 5 ∧ k % 28 ≠ 24 ∧ k % 23 ≠ 19 ∧ k % 35 ≠ 16) := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [h] at m17; norm_num at m17
      exact not_prime_of_dvd hq' (p := 17) (by omega) (by norm_num) (by omega)
    · rw [h] at m23; norm_num at m23
      exact not_prime_of_dvd hp' (p := 23) (by omega) (by norm_num) (by omega)
    · rw [h] at m29; norm_num at m29
      exact not_prime_of_dvd hp' (p := 29) (by omega) (by norm_num) (by omega)
    · rw [h] at m29; norm_num at m29
      exact not_prime_of_dvd hq' (p := 29) (by omega) (by norm_num) (by omega)
    · rw [h] at m47; norm_num at m47
      exact not_prime_of_dvd hp' (p := 47) (by omega) (by norm_num) (by omega)
    · rw [h] at m71; norm_num at m71
      exact not_prime_of_dvd hp' (p := 71) (by omega) (by norm_num) (by omega)
  clear m17 m23 m29 m47 m71 hX
  generalize 2 ^ (k % 180) % 255542498629 = Y at hmod ht
  rcases ht with (hs | hs) | ⟨p, hpl, hd | hd⟩
  · exact Or.inl ⟨⟨hs, hS⟩, hp, hq⟩
  · exact Or.inr ⟨⟨hs, hS⟩, hp, hq⟩
  · have hpl' : p = 11 ∨ p = 19 ∨ p = 37 ∨ p = 41 ∨ p = 61 ∨ p = 73 ∨ p = 181 := by
      simpa using hpl
    have hdv : p ∣ X - 3 := by
      rcases hpl' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact (not_prime_of_dvd hp' hdv (by omega) (by omega)).elim
  · have hpl' : p = 11 ∨ p = 19 ∨ p = 37 ∨ p = 41 ∨ p = 61 ∨ p = 73 ∨ p = 181 := by
      simpa using hpl
    have hdv : p ∣ X + 9 := by
      rcases hpl' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact (not_prime_of_dvd hq' hdv (by omega) (by omega)).elim

end OMA.R_oeis_a213677_R1_H2_R1
