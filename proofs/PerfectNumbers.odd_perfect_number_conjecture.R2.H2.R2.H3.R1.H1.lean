import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1

-- Credit: @Oceanswave

/-!
# Proof of `PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R2.H3.R1.H1`

We prove **Euler's Odd Perfect Number Factorization Theorem (1747)**:
1. For an odd perfect number `n`, `∏ p ∈ n.primeFactors, ∑ i < v_p(n) + 1, p ^ i = 2 * n`.
   Since `n` is odd, `2` divides this product while `4` does not.
2. Hence there is a prime factor `q ∈ n.primeFactors` with `2 ∣ σ(q^{v_q(n)})`, while
   `4 ∤ σ(q^{v_q(n)})` and `2 ∤ σ(p^{v_p(n)})` for every `p ∈ n.primeFactors` with `p ≠ q`.
3. Every `p ∈ n.primeFactors` is odd, so `σ(p^e) ≡ e + 1 (mod 2)`, forcing `Even (v_p(n))` for
   all `p ≠ q` and `Odd (v_q(n))`.
4. Writing `v_q(n) = 2 * k + 1`, the congruence `σ(q^{2*k+1}) ≡ (k + 1) * (q + 1) (mod 4)`
   together with `4 ∤ σ(q^{v_q(n)})` forces `q % 4 = 1` and `k % 2 = 0`, i.e., `v_q(n) % 4 = 1`.
-/

private lemma odd_pow_mod_two {p : ℕ} (hp : p % 2 = 1) (m : ℕ) : p ^ m % 2 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.mul_mod, ih, hp]

private lemma geom_sum_mod_two {p : ℕ} (hp : p % 2 = 1) (e : ℕ) :
    (∑ i ∈ Finset.range (e + 1), p ^ i) % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, odd_pow_mod_two hp (e + 1)]
    omega

private lemma odd_sq_pow_mod_four {p : ℕ} (hp : p % 2 = 1) (m : ℕ) :
    p ^ (2 * m) % 4 = 1 := by
  have hsq : p ^ 2 % 4 = 1 := by
    rw [sq, Nat.mul_mod]
    have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hcases with h | h <;> rw [h]
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [heq, pow_add, Nat.mul_mod, ih, hsq]

private lemma geom_sum_mod_four_odd {p : ℕ} (hp : p % 2 = 1) (k : ℕ) :
    (∑ i ∈ Finset.range (2 * k + 2), p ^ i) % 4 = ((k + 1) * (p + 1)) % 4 := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, pow_zero, pow_one, Nat.one_mul]
    omega
  | succ k ih =>
    have heq : 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 := by omega
    rw [heq, Finset.sum_range_succ, Finset.sum_range_succ]
    have hp1 : p ^ (2 * k + 2) % 4 = 1 := by
      have h2 : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [h2]
      exact odd_sq_pow_mod_four hp (k + 1)
    have hp2 : p ^ (2 * k + 2 + 1) % 4 = p % 4 := by
      rw [pow_succ, Nat.mul_mod, hp1, Nat.one_mul, Nat.mod_mod]
    have hlhs :
        ((∑ i ∈ Finset.range (2 * k + 2), p ^ i) + p ^ (2 * k + 2) + p ^ (2 * k + 2 + 1)) % 4 =
        (((k + 1) * (p + 1)) % 4 + 1 + p % 4) % 4 := by
      rw [Nat.add_mod, Nat.add_mod (∑ i ∈ Finset.range (2 * k + 2), p ^ i), ih, hp1, hp2]
      omega
    rw [hlhs]
    have hrhs : (k + 1 + 1) * (p + 1) = (k + 1) * (p + 1) + (1 + p) := by ring
    rw [hrhs, Nat.add_mod ((k + 1) * (p + 1)), Nat.add_mod 1 p]
    omega

private lemma two_dvd_finset_prod {s : Finset ℕ} {f : ℕ → ℕ}
    (h : 2 ∣ ∏ p ∈ s, f p) : ∃ q ∈ s, 2 ∣ f q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd (Nat.le_of_dvd (by decide) h) (by decide)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h with hfa | hprod
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · obtain ⟨q, hqs, hfq⟩ := ih hprod
      exact ⟨q, Finset.mem_insert_of_mem hqs, hfq⟩

theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H3_R1.H1 := by
  intro n hn hnodd
  let f : ℕ → ℕ := fun p => ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i
  have hprod : ∏ p ∈ n.primeFactors, f p = 2 * n :=
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2.perfect_sigma_product n hn
  have h2dvd : 2 ∣ ∏ p ∈ n.primeFactors, f p := by
    rw [hprod]
    exact dvd_mul_right 2 n
  have h4ndvd : ¬ 4 ∣ ∏ p ∈ n.primeFactors, f p := by
    rw [hprod]
    rintro ⟨k, hk⟩
    obtain ⟨m, hm⟩ := hnodd
    omega
  obtain ⟨q, hq_mem, h2fq⟩ := two_dvd_finset_prod h2dvd
  have hodd_pf : ∀ p ∈ n.primeFactors, p % 2 = 1 := by
    intro p hp
    have hpdvd : p ∣ n := (Nat.mem_primeFactors.mp hp).2.1
    by_contra hne
    have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨k, hk⟩ := dvd_trans h2p hpdvd
    obtain ⟨m, hm⟩ := hnodd
    omega
  have h4nfq : ¬ 4 ∣ f q := fun h4q =>
    h4ndvd (dvd_trans h4q (Finset.dvd_prod_of_mem f hq_mem))
  have h2nfp : ∀ p ∈ n.primeFactors, p ≠ q → ¬ 2 ∣ f p := by
    intro p hp hpq h2p
    have hp_er : p ∈ n.primeFactors.erase q := Finset.mem_erase.mpr ⟨hpq, hp⟩
    have h2rest : 2 ∣ ∏ r ∈ n.primeFactors.erase q, f r :=
      dvd_trans h2p (Finset.dvd_prod_of_mem f hp_er)
    have hmul := mul_dvd_mul h2fq h2rest
    rw [Finset.mul_prod_erase n.primeFactors f hq_mem] at hmul
    exact h4ndvd hmul
  have heven : ∀ p ∈ n.primeFactors, p ≠ q → Even (n.factorization p) := by
    intro p hp hpq
    have hnd : ¬ 2 ∣ f p := h2nfp p hp hpq
    have hmod_ne : f p % 2 ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    have hgm := geom_sum_mod_two (hodd_pf p hp) (n.factorization p)
    change f p % 2 = (n.factorization p + 1) % 2 at hgm
    exact ⟨n.factorization p / 2, by omega⟩
  have hq_odd : q % 2 = 1 := hodd_pf q hq_mem
  have hfq_mod2 : f q % 2 = 0 := Nat.mod_eq_zero_of_dvd h2fq
  have heq_odd : n.factorization q % 2 = 1 := by
    have hgm := geom_sum_mod_two hq_odd (n.factorization q)
    change f q % 2 = (n.factorization q + 1) % 2 at hgm
    omega
  let k : ℕ := n.factorization q / 2
  have heq_k : n.factorization q = 2 * k + 1 := by omega
  have hfq_mod4 : f q % 4 = ((k + 1) * (q + 1)) % 4 := by
    have hgm := geom_sum_mod_four_odd hq_odd k
    have heq2 : n.factorization q + 1 = 2 * k + 2 := by omega
    change (∑ i ∈ Finset.range (n.factorization q + 1), q ^ i) % 4 = _
    rw [heq2]
    exact hgm
  have hfq_ne0 : f q % 4 ≠ 0 := fun h => h4nfq (Nat.dvd_of_mod_eq_zero h)
  have hq4 : q % 4 = 1 := by
    by_contra hne
    have hq3 : q % 4 = 3 := by omega
    have h0 : ((k + 1) * (q + 1)) % 4 = 0 := by
      rw [Nat.mul_mod]
      have hq1 : (q + 1) % 4 = 0 := by omega
      rw [hq1, Nat.mul_zero]
    rw [h0] at hfq_mod4
    exact hfq_ne0 hfq_mod4
  have hk_even : k % 2 = 0 := by
    by_contra hne
    have hk1 : k % 2 = 1 := by omega
    have h0 : ((k + 1) * (q + 1)) % 4 = 0 := by
      have hk2 : ∃ j : ℕ, k + 1 = 2 * j := ⟨(k + 1) / 2, by omega⟩
      have hq2 : ∃ l : ℕ, q + 1 = 2 * l := ⟨(q + 1) / 2, by omega⟩
      obtain ⟨j, hj⟩ := hk2
      obtain ⟨l, hl⟩ := hq2
      rw [hj, hl]
      have h4m : 2 * j * (2 * l) = 4 * (j * l) := by ring
      rw [h4m]
      omega
    rw [h0] at hfq_mod4
    exact hfq_ne0 hfq_mod4
  refine ⟨q, hq_mem, hq4, ?_, heven⟩
  omega
