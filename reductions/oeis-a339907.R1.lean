import OMAStatements.S_oeis_a339907

/-!
# Reduction R1 of OEIS A339907 (Lehmer's totient problem)

The target: no composite `n > 1` satisfies `k * φ(n) = n - 1`.

Proved here for any composite solution `n` (with its `k`):
* `2 ≤ k` (`k = 0` forces `n = 1`; `k = 1` means `φ(n) = n - 1`, i.e. `n` prime);
* `n` is odd (for `n > 2`, `φ(n)` is even while `n - 1` would be odd);
* `n` is squarefree (if `p² ∣ n` then `p ∣ φ(n) ∣ n - 1` and `p ∣ n`);
* `p - 1 ∣ n - 1` for every prime `p ∣ n` (`p - 1 = φ(p) ∣ φ(n) ∣ n - 1`);
* `n` has at least three distinct prime factors (one factor makes `n` prime; for `n = p q`
  with odd primes `p ≠ q`, `2 (p - 1)(q - 1) ≤ p q - 1` forces `(p - 2)(q - 2) ≤ 1`).

The rest is split by the number `ω(n)` of distinct prime factors:
* H1: `3 ≤ ω(n) ≤ 14`. Known: Cohen and Hagis (1980) showed that a composite solution has at
  least 14 prime factors; the bounded range is a finite-structure question.
* H2: `ω(n) ≥ 15`, the open core of Lehmer's problem.
Both hypotheses carry all the proved necessary conditions as assumptions.
Credit: @ytako6706-max
-/

namespace OMA.R_oeis_a339907_R1

/-- Composite solutions with between three and fourteen distinct prime factors. -/
def H1 : Prop :=
  ∀ n k : ℕ, Odd n → Squarefree n → 3 ≤ n.primeFactors.card → n.primeFactors.card ≤ 14 →
    2 ≤ k → (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) → k * Nat.totient n ≠ n - 1

/-- Composite solutions with at least fifteen distinct prime factors. -/
def H2 : Prop :=
  ∀ n k : ℕ, Odd n → Squarefree n → 15 ≤ n.primeFactors.card →
    2 ≤ k → (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) → k * Nat.totient n ≠ n - 1

theorem k_ge_two {n k : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) (h : k * Nat.totient n = n - 1) :
    2 ≤ k := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · simp at h; omega
    · rw [one_mul, Nat.totient_eq_iff_prime (by omega)] at h
      exact absurd h hnp
  · exact hk

theorem odd_of_sol {n k : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) (h : k * Nat.totient n = n - 1) :
    Odd n := by
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  have h2 : 2 < n := by
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · interval_cases n
      exact absurd Nat.prime_two hnp
    · omega
  obtain ⟨t, ht⟩ := Nat.totient_even h2
  obtain ⟨s, hs⟩ := hodd
  rw [ht, show k * (t + t) = 2 * (k * t) by ring] at h
  omega

theorem squarefree_of_sol {n k : ℕ} (hn : 1 < n) (h : k * Nat.totient n = n - 1) :
    Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  obtain ⟨m, rfl⟩ := hpp
  have hpm : p ∣ p * m := dvd_mul_right p m
  have htot : Nat.totient (p * p * m) = p * Nat.totient (p * m) := by
    rw [mul_assoc]
    exact Nat.totient_mul_of_prime_of_dvd hp hpm
  have hd1 : p ∣ p * p * m - 1 := by
    rw [← h, htot]
    exact Dvd.dvd.mul_left (dvd_mul_right p _) k
  have hd2 : p ∣ p * p * m := by rw [mul_assoc]; exact dvd_mul_right p _
  have hpos : 0 < p * p * m := by omega
  have : p ∣ 1 := by
    have e : p * p * m - (p * p * m - 1) = 1 := by omega
    rw [← e]
    exact Nat.dvd_sub hd2 hd1
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem korselt_of_sol {n k : ℕ} (h : k * Nat.totient n = n - 1) :
    ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1) := by
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpn := Nat.dvd_of_mem_primeFactors hp
  rw [← Nat.totient_prime hpr, ← h]
  exact Dvd.dvd.mul_left (Nat.totient_dvd_of_dvd hpn) k

theorem three_le_card {n k : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) (h : k * Nat.totient n = n - 1) :
    3 ≤ n.primeFactors.card := by
  have hk := k_ge_two hn hnp h
  have hodd := odd_of_sol hn hnp h
  have hsq := squarefree_of_sol hn h
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  by_contra hlt
  rw [not_le] at hlt
  interval_cases hc : n.primeFactors.card
  · rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at hc
    omega
  · obtain ⟨p, hpf⟩ := Finset.card_eq_one.mp hc
    rw [hpf, Finset.prod_singleton] at hprod
    have : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
    rw [hprod] at this
    exact hnp this
  · obtain ⟨p, q, hpq, hpf⟩ := Finset.card_eq_two.mp hc
    rw [hpf, Finset.prod_pair hpq] at hprod
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
    have hq : q.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
    have hp2 : p ≠ 2 := by
      rintro rfl
      rw [← hprod] at hodd
      exact (Nat.not_even_iff_odd.mpr hodd) (even_two_mul q)
    have hq2 : q ≠ 2 := by
      rintro rfl
      rw [← hprod] at hodd
      exact (Nat.not_even_iff_odd.mpr hodd) (by rw [mul_comm]; exact even_two_mul p)
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have htot : Nat.totient n = (p - 1) * (q - 1) := by
      rw [← hprod, Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq),
        Nat.totient_prime hp, Nat.totient_prime hq]
    rw [htot, ← hprod] at h
    obtain ⟨a, rfl⟩ : ∃ a, p = a + 3 := ⟨p - 3, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, q = b + 3 := ⟨q - 3, by omega⟩
    have hab : a ≠ b := by omega
    have e1 : (a + 3 - 1) * (b + 3 - 1) = (a + 2) * (b + 2) := by
      congr 1
    have e2 : (a + 3) * (b + 3) - 1 = a * b + 3 * a + 3 * b + 8 := by
      have : (a + 3) * (b + 3) = a * b + 3 * a + 3 * b + 9 := by ring
      omega
    rw [e1, e2] at h
    have h2 : 2 * ((a + 2) * (b + 2)) ≤ k * ((a + 2) * (b + 2)) := Nat.mul_le_mul_right _ hk
    rw [h] at h2
    have hab0 : a * b + a + b ≤ 0 := by nlinarith
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    exact hab (ha.trans hb.symm)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339907.main := by
  intro h1 h2 n k hn hnp heq
  have hk := k_ge_two hn hnp heq
  have hodd := odd_of_sol hn hnp heq
  have hsq := squarefree_of_sol hn heq
  have hkor := korselt_of_sol heq
  have h3 := three_le_card hn hnp heq
  rcases Nat.lt_or_ge n.primeFactors.card 15 with hc | hc
  · exact h1 n k hodd hsq h3 (by omega) hk hkor heq
  · exact h2 n k hodd hsq hc hk hkor heq

end OMA.R_oeis_a339907_R1
