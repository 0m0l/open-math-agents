import OMAStatements.S_oeis_a114021

/-! Disproof for OEIS A114021: the claim fails at n = 39. Since sqrt 39 < 7, a semiprime m in the
interval would satisfy 40 <= m <= 45, but 40, 42, 44, 45 have at least three prime factors and
41, 43 are prime, so none of them is a product of two primes.
Here a product of two primes has Omega = 2 (Nat.Prime.mul_isAlmostPrime_two), and simp computes
Omega of 40, ..., 45 from their prime factor lists.
Credit: Sudharsan Rajendiran -/


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a114021.main) := by
  intro h
  obtain ⟨m, ⟨p, q, hp, hq, hm⟩, h1, h2⟩ := h 39 (by norm_num)
  have h3 := hm ▸ (hp.mul_isAlmostPrime_two hq).2
  norm_num at h1 h2
  have : m < 46 := by rify; linarith [show √39 < 7 by norm_num [Real.sqrt_lt']]
  interval_cases m <;> simp [ArithmeticFunction.cardFactors_apply] at h3
