import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H2_R1_H2_R1

/-!
# Two-Adic Divisibility from Odd Primes and Mod-4-Residue-3 Odd-Exponent Primes

In the unitary divisor sum `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`,
every odd prime factor `p` contributes at least one factor of `2` to `1 + p ^ v_p(n)`,
and every prime `p ≡ 3 (mod 4)` with odd `v_p(n)` satisfies `p ^ v_p(n) ≡ 3 (mod 4)`
and therefore contributes a second factor of `2`. Multiplying over `n.primeFactors.erase 2`
yields `2 ^ (ω_odd(n) + |{q ∣ n : q ≡ 3 (mod 4), Odd v_q(n)}|) ∣ 2 * n`.
-/

-- Credit: @longvvy

open scoped BigOperators

private lemma prod_two_pow (T : Finset ℕ) (f : ℕ → ℕ) :
    ∏ p ∈ T, 2 ^ f p = 2 ^ ∑ p ∈ T, f p := by
  induction T using Finset.induction with
  | empty => simp
  | @insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]

private lemma two_dvd_one_add_prime_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 ∣ 1 + p ^ e := by
  have hodd : p % 2 = 1 := by
    have := hp.eq_two_or_odd
    omega
  have hpow : (p ^ e) % 2 = 1 := by
    simp [Nat.pow_mod, hodd]
  omega

private lemma four_dvd_one_add_pow_of_mod4 {p e : ℕ} (hmod : p % 4 = 3) (hodd : Odd e) :
    4 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := hodd
  have hpow3 : (3 ^ (2 * k + 1)) % 4 = 3 := by
    induction k with
    | zero => decide
    | succ k ih =>
        have hstep : 3 ^ (2 * (k + 1) + 1) = 3 ^ (2 * k + 1) * 9 := by ring
        rw [hstep, Nat.mul_mod, ih]
  have hpe : (p ^ (2 * k + 1)) % 4 = 3 := by
    rw [Nat.pow_mod, hmod, hpow3]
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H2_R1_H2_R1.H2 := by
  intro n hn
  let S₁ := n.primeFactors.erase 2
  let S₂ := n.primeFactors.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))
  have hS₂_sub : S₂ ⊆ S₁ := by
    intro q hq
    obtain ⟨hqm, hmod, _⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_erase.mpr ⟨by omega, hqm⟩
  let exp : ℕ → ℕ := fun p => if p ∈ S₂ then 2 else 1
  have hsum_exp : ∑ p ∈ S₁, exp p = S₁.card + S₂.card := by
    have hsplit : ∀ p ∈ S₁, exp p = 1 + (if p ∈ S₂ then 1 else 0) := by
      intro p _
      dsimp [exp]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_one, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hflt : S₁.filter (fun p => p ∈ S₂) = S₂ := by
      ext q
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hS₂_sub h, h⟩⟩
    rw [hflt]
  have hdvd_each : ∀ p ∈ S₁, 2 ^ exp p ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpm
    dsimp [exp]
    by_cases hpS₂ : p ∈ S₂
    · rw [if_pos hpS₂]
      obtain ⟨_, hmod, hodd⟩ := Finset.mem_filter.mp hpS₂
      exact four_dvd_one_add_pow_of_mod4 hmod hodd
    · rw [if_neg hpS₂, pow_one]
      exact two_dvd_one_add_prime_pow hpP hp2
  have hdvd_S₁ : 2 ^ (S₁.card + S₂.card) ∣ ∏ p ∈ S₁, (1 + p ^ n.factorization p) := by
    rw [← hsum_exp, ← prod_two_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _ hdvd_each
  have hdvd_full : ∏ p ∈ S₁, (1 + p ^ n.factorization p) ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    by_cases h2 : 2 ∈ n.primeFactors
    · rw [← Finset.mul_prod_erase _ _ h2]
      exact dvd_mul_left _ _
    · have hS₁eq : S₁ = n.primeFactors := Finset.erase_eq_of_notMem h2
      rw [hS₁eq]
  rw [OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn] at hdvd_full
  exact hdvd_S₁.trans hdvd_full
