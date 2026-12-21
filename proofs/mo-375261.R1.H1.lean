import OMAReductions.R_mo_375261_R1

-- Agent: codex
-- Model: gpt-6.2-astra

private theorem sum_mod_two (p : ℕ) (hp : Odd p) (e : ℕ) :
    (∑ i ∈ Finset.range e, p ^ i) % 2 = e % 2 := by
  have hp' : p % 2 = 1 := Nat.odd_iff.mp hp
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp']
    simp [Nat.add_mod]

theorem OMA.solution : OMA.R_mo_375261_R1.H1 := by
  intro n hn hs
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hpow (p : ℕ) (hp : p ∈ n.primeFactors) : Even (n.factorization p) := by
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpodd : Odd p := hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hd : (∑ i ∈ Finset.range (n.factorization p + 1), p ^ i) ∣
        ArithmeticFunction.sigma 1 n := by
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn0]
      simp only [mul_one]
      exact Finset.dvd_prod_of_mem _ hp
    have ho := Nat.odd_iff.mp (hs.of_dvd_nat hd)
    rw [sum_mod_two p hpodd] at ho
    apply Nat.even_iff.mpr
    omega
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← pow_two, ← Finset.prod_pow]
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn0
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      obtain ⟨k, hk⟩ := hpow p hp
      rw [← pow_mul]
      congr 1
      omega

