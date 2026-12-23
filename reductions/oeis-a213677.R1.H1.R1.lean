import OMAReductions.R_oeis_a213677_R1

/-!
# Reduction oeis-a213677.R1.H1.R1: prime exponents, Euler's factor, and a small sieve

The step `H1` asks that only finitely many `k` with `k % 12 ∈ {5, 7, 11}` make both the
Mersenne number `2^k - 1` and `2^k + 11` prime.

* If `2^k - 1` is prime then `k` is prime (`Nat.prime_of_pow_sub_one_prime`), so every composite
  exponent is eliminated.
* For `k % 12 ∈ {7, 11}` we have `k % 4 = 3`. If `q = 2k + 1` is also prime then `q % 8 = 7`,
  so `2` is a square modulo `q` and Euler's criterion gives `2^k = 2^(q/2) ≡ 1 (mod q)`, i.e.
  `q ∣ 2^k - 1` with `q < 2^k - 1`: a contradiction (Euler's classical factor of Mersenne
  numbers). So in these classes `2k + 1` is composite.
* `29 ∣ 2^k + 11` when `k % 28 = 11`, `43 ∣ 2^k + 11` when `k % 14 = 5`, and
  `71 ∣ 2^k + 11` when `k % 35 = 11` (the orders of `2` are `28, 14, 35`).

The exponents `k ≤ 5` are set aside (`k = 5` gives the pair `31, 43`). The remainder is split by
the class of `k` modulo `12`.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a213677_R1_H1_R1

/-- Prime exponents `k ≡ 5 (mod 12)` passing the sieve. -/
def H1 : Prop :=
  {k : ℕ | (k.Prime ∧ k % 12 = 5 ∧ (k % 28 ≠ 11 ∧ k % 14 ≠ 5 ∧ k % 35 ≠ 11)) ∧
    (2 ^ k - 1).Prime ∧ (2 ^ k + 11).Prime}.Finite

/-- Prime exponents `k ≡ 7 (mod 12)` with `2k + 1` composite, passing the sieve. -/
def H2 : Prop :=
  {k : ℕ | (k.Prime ∧ k % 12 = 7 ∧ ¬ (2 * k + 1).Prime ∧
      (k % 28 ≠ 11 ∧ k % 14 ≠ 5 ∧ k % 35 ≠ 11)) ∧
    (2 ^ k - 1).Prime ∧ (2 ^ k + 11).Prime}.Finite

/-- Prime exponents `k ≡ 11 (mod 12)` with `2k + 1` composite, passing the sieve. -/
def H3 : Prop :=
  {k : ℕ | (k.Prime ∧ k % 12 = 11 ∧ ¬ (2 * k + 1).Prime ∧
      (k % 28 ≠ 11 ∧ k % 14 ≠ 5 ∧ k % 35 ≠ 11)) ∧
    (2 ^ k - 1).Prime ∧ (2 ^ k + 11).Prime}.Finite

lemma pow_mod_of {p o : ℕ} (h0 : 2 ^ o ≡ 1 [MOD p]) (k : ℕ) :
    2 ^ k % p = 2 ^ (k % o) % p := by
  have h := (h0.pow (k / o)).mul_right (2 ^ (k % o))
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at h
  exact h

lemma not_prime_of_dvd {n p : ℕ} (hn : n.Prime) (hd : p ∣ n) (h1 : 1 < p) (h2 : p < n) :
    False := by
  rcases hn.eq_one_or_self_of_dvd p hd with h | h <;> omega

/-- Euler: if `k ≡ 3 (mod 4)` and `q = 2k + 1` is prime, then `q ∣ 2^k - 1`. -/
lemma euler_factor {k : ℕ} (hk : k % 4 = 3) (hq : (2 * k + 1).Prime) :
    (2 * k + 1) ∣ 2 ^ k - 1 := by
  have := Fact.mk hq
  have h2 : 2 * k + 1 ≠ 2 := by omega
  have hsq : IsSquare (2 : ZMod (2 * k + 1)) :=
    (ZMod.exists_sq_eq_two_iff h2).2 (Or.inr (by omega))
  have hne : (2 : ZMod (2 * k + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (2 * k + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have he := (ZMod.euler_criterion (2 * k + 1) hne).1 hsq
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hdiv] at he
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]
  push_cast
  rw [he, sub_self]

lemma lin_bound (k : ℕ) (hk : 5 ≤ k) : 2 * k + 2 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a213677_R1.H1 := by
  intro h1 h2 h3
  refine ((Set.finite_le_nat 5).union (h1.union (h2.union h3))).subset ?_
  intro k hk
  obtain ⟨hr, hp, hq⟩ := hk
  by_cases hk4 : k ≤ 5
  · exact Or.inl hk4
  right
  have hkp : k.Prime := (Nat.prime_of_pow_sub_one_prime (by omega) hp).2
  have hbig : 64 ≤ 2 ^ k :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 6 ≤ k))
  have hlin : 2 * k + 1 < 2 ^ k - 1 := by
    have := lin_bound k (by omega)
    omega
  have m29 := pow_mod_of (p := 29) (o := 28) (by norm_num [Nat.ModEq]) k
  have m43 := pow_mod_of (p := 43) (o := 14) (by norm_num [Nat.ModEq]) k
  have m71 := pow_mod_of (p := 71) (o := 35) (by norm_num [Nat.ModEq]) k
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ k := ⟨_, rfl⟩
  have hq' := hq
  rw [← hX] at hq' hbig m29 m43 m71
  have hS : k % 28 ≠ 11 ∧ k % 14 ≠ 5 ∧ k % 35 ≠ 11 := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [h] at m29; norm_num at m29
      exact not_prime_of_dvd hq' (p := 29) (by omega) (by norm_num) (by omega)
    · rw [h] at m43; norm_num at m43
      exact not_prime_of_dvd hq' (p := 43) (by omega) (by norm_num) (by omega)
    · rw [h] at m71; norm_num at m71
      exact not_prime_of_dvd hq' (p := 71) (by omega) (by norm_num) (by omega)
  have hE : k % 4 = 3 → ¬ (2 * k + 1).Prime := fun h4 h2k =>
    not_prime_of_dvd hp (euler_factor h4 h2k) (by omega) hlin
  rcases hr with h | h | h
  · exact Or.inl ⟨⟨hkp, h, hS⟩, hp, hq⟩
  · exact Or.inr (Or.inl ⟨⟨hkp, h, hE (by omega), hS⟩, hp, hq⟩)
  · exact Or.inr (Or.inr ⟨⟨hkp, h, hE (by omega), hS⟩, hp, hq⟩)

end OMA.R_oeis_a213677_R1_H1_R1
