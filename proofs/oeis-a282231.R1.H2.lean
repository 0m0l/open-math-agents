import OMAReductions.R_oeis_a282231_R1

open ArithmeticFunction

private theorem productCount {a b : ℕ} (h : a.Coprime b) :
    (a*b).divisors.card = a.divisors.card * b.divisors.card := by
  simp only [← sigma_zero_apply]
  exact isMultiplicative_sigma.map_mul_of_coprime h

private theorem singleCount {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  simpa only [sigma_zero_apply, pow_one] using sigma_zero_apply_prime_pow (i := 1) hp

theorem OMA.solution : OMA.R_oeis_a282231_R1.H2 := by
  rintro c p e x hc pp hp ⟨q,r,hq,hr,ne,pq,pr,rfl⟩
  have small : 0 < c ∧ c ≤ 15 := by omega
  have ccount : c.divisors.card = 4 := by
    rcases hc with rfl | rfl | rfl <;> decide
  have cp := (Nat.coprime_of_lt_prime small.1.ne' (by omega : c < p) pp).symm
  have cq := (Nat.coprime_of_lt_prime small.1.ne' (by omega : c < q) pq).symm
  have cr := (Nat.coprime_of_lt_prime small.1.ne' (by omega : c < r) pr).symm
  have hpq := (Nat.coprime_primes pp pq).mpr hq.ne
  have hpr := (Nat.coprime_primes pp pr).mpr hr.ne
  have hqr := (Nat.coprime_primes pq pr).mpr ne
  have pc : (p^e).divisors.card = e+1 := by
    rw [← sigma_zero_apply,sigma_zero_apply_prime_pow pp]
  rw [productCount ((cp.pow_right e).mul_right (cq.mul_right cr)),ccount,
    productCount ((hpq.mul_right hpr).pow_left e),pc,productCount hqr,singleCount pq,
    singleCount pr]
  ring
