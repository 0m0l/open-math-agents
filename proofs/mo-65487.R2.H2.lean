import OMAReductions.R_mo_65487_R2
import Mathlib

/-! Step mo-65487.R2.H2: hypothesis H2 of reduction mo-65487.R2
Credit: @nunukim
Write `s = p ^ a * q ^ b` with `p < q` odd primes, `P = p ^ (2a)`, `Q = q ^ (2b)`. The equation is
`2 (pP - 1)(qQ - 1) = 3 (PQ + 1)(p - 1)(q - 1)`. For `p ≥ 5` the right side is larger; for `p = 3`
it reads `(3P - q)(Q - 1) = 4 (q - 1)`, impossible since `Q - 1 ≥ q² - 1 > 4 (q - 1)`. -/

namespace OMA.MO65487H2

open ArithmeticFunction

lemma core_int (p q P Q A B : ℤ) (hA : A * (p - 1) = p * P - 1) (hB : B * (q - 1) = q * Q - 1)
    (h : 2 * (A * B) = 3 * (P * Q + 1)) :
    2 * (p * P - 1) * (q * Q - 1) = 3 * (P * Q + 1) * (p - 1) * (q - 1) := by
  rw [← hA, ← hB]
  linear_combination (p - 1) * (q - 1) * h

lemma case3 (q P Q : ℤ) (hq : 5 ≤ q) (_hP : 1 ≤ P) (hQ : q ^ 2 ≤ Q)
    (h : 2 * (3 * P - 1) * (q * Q - 1) = 3 * (P * Q + 1) * (3 - 1) * (q - 1)) : False := by
  have e2 : 2 * ((3 * P - q) * (Q - 1)) = 2 * (4 * (q - 1)) := by linear_combination h
  have e : (3 * P - q) * (Q - 1) = 4 * (q - 1) := by linarith
  have hQ1 : 0 ≤ Q - 1 := by nlinarith
  rcases le_or_gt (3 * P) q with h1 | h1
  · have := mul_nonneg (sub_nonneg.2 h1) hQ1
    nlinarith
  · have h2 : 0 ≤ (3 * P - q - 1) * (Q - 1) := mul_nonneg (by linarith) hQ1
    nlinarith

lemma case5 (p q P Q : ℤ) (hp : 5 ≤ p) (hq : 7 ≤ q) (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (h : 2 * (p * P - 1) * (q * Q - 1) = 3 * (P * Q + 1) * (p - 1) * (q - 1)) : False := by
  have k : 0 ≤ (p - 5) * (q - 7) := mul_nonneg (by linarith) (by linarith)
  have c : 0 ≤ 3 * (p - 1) * (q - 1) - 2 * p * q - 1 := by nlinarith
  have hPQ : 0 ≤ P * Q := by positivity
  have t1 := mul_nonneg hPQ c
  have t2 : 0 ≤ p * P := by positivity
  have t3 : 0 ≤ q * Q := by positivity
  have t4 : 0 < (p - 1) * (q - 1) := mul_pos (by linarith) (by linarith)
  nlinarith

lemma geomZ (p k : ℕ) :
    ((∑ i ∈ Finset.range (k + 1), p ^ i : ℕ) : ℤ) * ((p : ℤ) - 1) = (p : ℤ) * (p : ℤ) ^ k - 1 := by
  push_cast
  rw [geom_sum_mul]
  ring

lemma core (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hp2 : p ≠ 2)
    (_ha : 0 < a) (hb : 0 < b) :
    2 * sigma 1 ((p ^ a * q ^ b) ^ 2) ≠ 3 * ((p ^ a * q ^ b) ^ 2 + 1) := by
  intro h
  have hcop : Nat.Coprime (p ^ (a * 2)) (q ^ (b * 2)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).2 hlt.ne)
  rw [mul_pow, ← pow_mul, ← pow_mul, isMultiplicative_sigma.map_mul_of_coprime hcop,
    sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hq] at h
  have hZ : (2 : ℤ) * (((∑ i ∈ Finset.range (a * 2 + 1), p ^ i : ℕ) : ℤ) *
      ((∑ i ∈ Finset.range (b * 2 + 1), q ^ i : ℕ) : ℤ)) =
      3 * ((p : ℤ) ^ (a * 2) * (q : ℤ) ^ (b * 2) + 1) := by exact_mod_cast h
  have hmain := core_int p q _ _ _ _ (geomZ p (a * 2)) (geomZ q (b * 2)) hZ
  have hP : (1 : ℤ) ≤ (p : ℤ) ^ (a * 2) := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  have hQ : (1 : ℤ) ≤ (q : ℤ) ^ (b * 2) := one_le_pow₀ (by exact_mod_cast hq.one_lt.le)
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  by_cases h3 : p = 3
  · subst h3
    have hq5 : 5 ≤ q := by
      by_contra hc
      have : q = 4 := by omega
      subst this
      exact absurd hq (by norm_num)
    have hQ2 : ((q : ℤ)) ^ 2 ≤ (q : ℤ) ^ (b * 2) :=
      pow_le_pow_right₀ (by exact_mod_cast hq.one_lt.le) (by omega)
    exact case3 q _ _ (by exact_mod_cast hq5) hP hQ2 (by exact_mod_cast hmain)
  · have hp5 : 5 ≤ p := by
      by_contra hc
      have : p = 4 := by omega
      subst this
      exact absurd hp (by norm_num)
    have hq7 : 7 ≤ q := by
      by_contra hc
      have : q = 6 := by omega
      subst this
      exact absurd hq (by norm_num)
    exact case5 p q _ _ (by exact_mod_cast hp5) (by exact_mod_cast hq7) hP hQ hmain

theorem main : ∀ s : ℕ, Odd s → s.primeFactors.card = 2 →
    2 * sigma 1 (s ^ 2) ≠ 3 * (s ^ 2 + 1) := by
  intro s hodd hcard
  obtain ⟨p, q, hpq, hpf⟩ := Finset.card_eq_two.1 hcard
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hcard
  have hpm : p ∈ s.primeFactors := by rw [hpf]; simp
  have hqm : q ∈ s.primeFactors := by rw [hpf]; simp
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hq := Nat.prime_of_mem_primeFactors hqm
  have hpd := Nat.dvd_of_mem_primeFactors hpm
  have hqd := Nat.dvd_of_mem_primeFactors hqm
  have ha := hp.factorization_pos_of_dvd hs0 hpd
  have hb := hq.factorization_pos_of_dvd hs0 hqd
  have hs : s = p ^ s.factorization p * q ^ s.factorization q := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hs0]
    rw [Nat.prod_factorization_eq_prod_primeFactors, hpf, Finset.prod_pair hpq]
  have odd_ne : ∀ r : ℕ, r ∣ s → r ≠ 2 := by
    rintro r hr rfl
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hr)
  rw [hs]
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · exact core p q _ _ hp hq hlt (odd_ne p hpd) ha hb
  · rw [mul_comm (p ^ s.factorization p) (q ^ s.factorization q)]
    exact core q p _ _ hq hp hlt (odd_ne q hqd) hb ha

end OMA.MO65487H2

theorem OMA.solution : OMA.R_mo_65487_R2.H2 := OMA.MO65487H2.main
