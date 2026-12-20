import OMAReductions.R_OeisA215926_conjecture_2_R2

/-
# Reduction OeisA215926.conjecture_2.R2.H1.R1

Let `p = nextPrimeTwoPow m`, so `2 ^ m < p < 2 ^ (m + 1)` by Bertrand's postulate.

* `k = 2 ^ m` is deficient and `σ(2 ^ m p) = (2 ^ (m + 1) - 1)(p + 1) ≥ 2 ^ (m + 1) p`, so
  `2 ^ m p` is perfect or abundant.
* For a deficient `k < 2 ^ m` (hence coprime to `p`), `σ(k p) = σ(k)(p + 1)`. If
  `σ(k) ≤ 2k - 2` this is below `2 k p` because `k < p`. If `σ(k) = 2k - 1` (an
  *almost perfect* number) it is below `2 k p` exactly when `2k ≤ p`.

So the only obstruction is an almost perfect number `k` with `p < 2k` and `k < 2 ^ m`. Powers of
two never qualify (`2 ^ j < 2 ^ m` forces `2 ^ (j + 1) ≤ 2 ^ m < p`); the hypotheses ask that
no other almost perfect number does, split by parity (`H1` odd, `H2` even). It follows from the classical (open) conjecture that every
almost perfect number is a power of two; any such number is known to be an odd square.
-/

namespace OMA.R_OeisA215926_conjecture_2_R2_H1_R1

open OeisA215926

/-- No odd almost perfect number `k` (`σ(k) = 2k - 1`) lies strictly between
`nextPrimeTwoPow m / 2` and `2 ^ m`. -/
def H1 : Prop :=
  ∀ m k : ℕ, 1 ≤ m → nextPrimeTwoPow m < 2 * k → k < 2 ^ m → Odd k →
    ∑ d ∈ k.divisors, d ≠ 2 * k - 1

/-- No even almost perfect number lies there either (powers of two are below the range). -/
def H2 : Prop :=
  ∀ m k : ℕ, 1 ≤ m → nextPrimeTwoPow m < 2 * k → k < 2 ^ m → Even k →
    ∑ d ∈ k.divisors, d ≠ 2 * k - 1

private theorem geom_two (n : ℕ) : ∑ i ∈ Finset.range (n + 1), 2 ^ i + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ 2 (n + 1)]; omega

private theorem sigma_two_pow (n : ℕ) : ∑ d ∈ (2 ^ n).divisors, d + 1 = 2 ^ (n + 1) := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  exact geom_two n

private theorem deficient_iff' (k : ℕ) : k.Deficient ↔ ∑ d ∈ k.divisors, d < 2 * k := by
  unfold Nat.Deficient
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private theorem nondef_iff {n : ℕ} (hn : 0 < n) :
    (n.Perfect ∨ n.Abundant) ↔ 2 * n ≤ ∑ d ∈ n.divisors, d := by
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hn, Nat.abundant_iff_sum_divisors]
  omega

private theorem next_spec (m : ℕ) (hm : 1 ≤ m) :
    2 ^ m < nextPrimeTwoPow m ∧ (nextPrimeTwoPow m).Prime ∧
      nextPrimeTwoPow m < 2 ^ (m + 1) := by
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ m) (by positivity)
  have hmem : q ∈ {p : ℕ | 2 ^ m < p ∧ p.Prime} := ⟨hlt, hq⟩
  have hin : nextPrimeTwoPow m ∈ {p : ℕ | 2 ^ m < p ∧ p.Prime} := Nat.sInf_mem ⟨q, hmem⟩
  have hle' : nextPrimeTwoPow m ≤ q := Nat.sInf_le hmem
  refine ⟨hin.1, hin.2, ?_⟩
  rcases (show nextPrimeTwoPow m ≤ 2 ^ (m + 1) by
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [h2]; exact le_trans hle' hle).lt_or_eq with h | h
  · exact h
  · exfalso
    have hp := hin.2
    rw [h] at hp
    have h2 : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (by omega)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
    have : 2 ^ 1 < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_2_R2.H1 := by
  intro hOdd hEven m hm
  obtain ⟨hlo, hp, hhi⟩ := next_spec m hm
  set p := nextPrimeTwoPow m with hpdef
  refine ⟨hp.two_le, ?_⟩
  have hp_odd : ¬ 2 ∣ p := by
    intro h2
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have sigma_p : ∑ d ∈ p.divisors, d = p + 1 := by
    rw [← pow_one p, Nat.sum_divisors_prime_pow hp]; simp [Finset.sum_range_succ]; ring
  have cop_of_lt : ∀ k, 0 < k → k < p → k.Coprime p := by
    intro k hk hkp
    exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
      (fun h => absurd (Nat.le_of_dvd hk h) (by omega))))
  have hmem : 2 ^ m ∈ {k : ℕ | k.Deficient ∧ ((k * p).Perfect ∨ (k * p).Abundant)} := by
    refine ⟨Nat.prime_two.deficient_pow, ?_⟩
    rw [nondef_iff (by have := hp.pos; positivity),
      Nat.Coprime.sum_divisors_mul (cop_of_lt _ (by positivity) hlo), sigma_p]
    have h1 := sigma_two_pow m
    rw [pow_succ] at h1 hhi
    nlinarith
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro k ⟨hdef, hnd⟩
  by_contra hlt
  push Not at hlt
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp [Nat.Deficient] at hdef
    · exact h
  rw [deficient_iff'] at hdef
  rw [nondef_iff (by have := hp.pos; positivity),
    Nat.Coprime.sum_divisors_mul (cop_of_lt k hk0 (by omega)), sigma_p] at hnd
  set s := ∑ d ∈ k.divisors, d with hs
  rcases (show s = 2 * k - 1 ∨ s + 2 ≤ 2 * k by omega) with h | h
  · by_cases hpk : p < 2 * k
    · rcases Nat.even_or_odd k with he | ho
      · exact hEven m k hm hpk hlt he h
      · exact hOdd m k hm hpk hlt ho h
    · push Not at hpk
      have h' : s + 1 = 2 * k := by omega
      nlinarith
  · nlinarith

end OMA.R_OeisA215926_conjecture_2_R2_H1_R1
