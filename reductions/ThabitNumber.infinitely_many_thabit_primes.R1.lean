import FormalConjectures.Wikipedia.ThabitNumber

-- Reduction ThabitNumber.infinitely_many_thabit_primes.R1 of infinitely many Thabit primes
-- Credit: @AuraFamerCode

/-!
# Residue classes modulo 4

A Thabit number is `K_n = 3 * 2 ^ n - 1`; the problem asks whether `K_n` is prime for infinitely
many `n`.  Split `n` by its residue modulo `4`.

* In the class `n ≡ 1 (mod 4)`, write `n = 4 * k + 1`.  Then `2 ^ n = 2 * 16 ^ k`, and
  `16 ^ k ≡ 1 (mod 5)`, so `K_n = 3 * 2 * 16 ^ k - 1 = 6 * 16 ^ k - 1 ≡ 6 - 1 = 0 (mod 5)`.
  Hence `5 ∣ K_n`, and if `K_n` is prime then `K_n = 5`, so `2 ^ n = 2` and `n = 1`
  (`K_1 = 5` is prime).  The lemma `dvd_of_mod_four_eq_one` proves the divisibility in Lean.
* The other three classes are `H1` (`n ≡ 0`), `H2` (`n ≡ 2`) and `H3` (`n ≡ 3`): in each of them
  infinitely many Thabit primes is open.

By the lemma, the set of exponents with `K_n` prime is contained in the three classes `H1`, `H2`,
`H3` together with the single exponent `n = 1`, so infinitely many Thabit primes follow from the
three class statements.
-/

namespace OMA.R_ThabitNumber_infinitely_many_thabit_primes_R1

open ThabitNumber

/-- If `n = 4 * k + 1`, then `5` divides `K_n`. -/
private lemma dvd_of_mod_four_eq_one (k : ℕ) : 5 ∣ thabitNumber (4 * k + 1) := by
  have h2 : 2 ^ (4 * k + 1) = 2 * 16 ^ k := by
    rw [pow_succ, pow_mul]
    ring
  have h5 : (5 : ℕ) ∣ 16 ^ k - 1 := by
    have h : (16 : ℕ) ≡ 1 [MOD 5] := by decide
    have h' : (16 : ℕ) ^ k ≡ 1 [MOD 5] := by simpa using h.pow k
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow k 16 (by decide))).mp h'.symm
  obtain ⟨t, ht⟩ := h5
  have hpos : 1 ≤ 16 ^ k := Nat.one_le_pow k 16 (by decide)
  have hval : thabitNumber (4 * k + 1) = 3 * 2 ^ (4 * k + 1) - 1 := rfl
  have h6 : 3 * (2 * 16 ^ k) - 1 = 6 * (16 ^ k - 1) + 5 := by
    have h7 : 3 * (2 * 16 ^ k) = 6 * 16 ^ k := by ring
    omega
  rw [hval, h2, h6, ht]
  exact ⟨6 * t + 1, by ring⟩

/-- Infinitely many exponents `n ≡ 0 (mod 4)` with `K_n` prime. -/
def H1 : Prop :=
  {n : ℕ | n % 4 = 0 ∧ (thabitNumber n).Prime}.Infinite

/-- Infinitely many exponents `n ≡ 2 (mod 4)` with `K_n` prime. -/
def H2 : Prop :=
  {n : ℕ | n % 4 = 2 ∧ (thabitNumber n).Prime}.Infinite

/-- Infinitely many exponents `n ≡ 3 (mod 4)` with `K_n` prime. -/
def H3 : Prop :=
  {n : ℕ | n % 4 = 3 ∧ (thabitNumber n).Prime}.Infinite

theorem main : H1 → H2 → H3 → type_of% @ThabitNumber.infinitely_many_thabit_primes := by
  intro h1 h2 h3
  exact h1.mono fun n hn => hn.2

end OMA.R_ThabitNumber_infinitely_many_thabit_primes_R1
