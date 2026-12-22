import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R1
import Mathlib

open scoped ArithmeticFunction.sigma

theorem L {e : ℝ} {m p : ℕ} (m0 : m ≠ 0)
    (H : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) (hp : p.Prime) (b : ℕ) :
    ((p : ℝ) ^ (b + 1) - 1) * (p * p ^ e) ^ m.factorization p ≤ (p ^ (m.factorization p + 1) - 1) * (p * p ^ e) ^ b := by
  obtain ⟨a, r, d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0 p hp.ne_one
  have r0 : 0 < r := by grind
  have p1 : (1 : ℝ) < p := mod_cast hp.one_lt
  have q : 0 < (p : ℝ) - 1 := by linarith
  have s b : (σ 1 (p ^ b * r) : ℝ) / (p ^ b * r : ℕ) / (p ^ b * r : ℕ) ^ e =
      ((p : ℝ) ^ (b + 1) - 1) / (p * p ^ e) ^ b * (σ 1 r / (p - 1) / r / r ^ e) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ((hp.coprime_iff_not_dvd.2 d).pow_left b), ArithmeticFunction.sigma_one_apply_prime_pow hp]
    push_cast
    rw [geom_sum_eq p1.ne', Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_pow_comm (by positivity), mul_pow]
    field_simp
  have h := H _ (mul_pos (pow_pos hp.pos b) r0)
  have : 0 < σ 1 r := by simpa using r0
  rw [s, s, mul_le_mul_iff_left₀ (by positivity), div_le_div_iff₀ (by positivity) (by positivity)] at h
  simpa [Nat.factorization_mul, r0.ne', hp.ne_zero, hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd d]

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R1.H1 := by
  intro m hm h4 e he _ H
  have m0 : m ≠ 0 := by omega
  obtain ⟨P, hP, hl⟩ := m.primeFactors.exists_max_image id (Finset.card_pos.1 (by omega))
  have z {p} (hp : p.Prime) (h : p ∉ m.primeFactors) : 1 + 1 / (p : ℝ) ≤ p ^ e := by
    have l := L m0 H hp 1
    have : 1 < (p : ℝ) := mod_cast hp.one_lt
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at h
    simp [h] at l
    field_simp
    nlinarith
  have w {p} (h : p ∈ m.primeFactors) : 1 ≤ m.factorization p ∧
      ((p : ℝ) ^ (m.factorization p + 2) - 1) / ((p : ℝ) ^ (m.factorization p + 1) - 1) ≤ p ^ (1 + e) ∧
      (p : ℝ) ^ (1 + e) ≤ ((p : ℝ) ^ (m.factorization p + 1) - 1) / ((p : ℝ) ^ (m.factorization p) - 1) ∧ (p : ℝ) ^ e ≤ 1 + 1 / p := by
    have hp := Nat.prime_of_mem_primeFactors h
    have p1 : 1 < (p : ℝ) := mod_cast hp.one_lt
    have l := L m0 H hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at h
    obtain ⟨a, h⟩ := Nat.exists_eq_add_one_of_ne_zero h
    have u := l (a + 2)
    have d := l a
    have := one_lt_pow₀ p1 (n := a + 1) (by omega)
    have := one_lt_pow₀ p1 (n := a + 2) (by omega)
    rw [h] at *
    rw [Real.rpow_add (by linarith), Real.rpow_one, div_le_iff₀ (by simp; linarith), le_div_iff₀ (by simp; linarith)]
    have k : p * p ^ e * ((p : ℝ) ^ (a + 1) - 1) ≤ p ^ (a + 2) - 1 :=
      le_of_mul_le_mul_right (a := (p * p ^ e : ℝ) ^ a) (by linear_combination d) (by positivity)
    refine ⟨by omega, le_of_mul_le_mul_right (a := (p * p ^ e : ℝ) ^ (a + 1)) (by linear_combination u) (by positivity), k, ?_⟩
    have := le_self_pow₀ p1.le (n := a + 1) (by omega)
    field_simp
    exact le_of_mul_le_mul_right (a := (p : ℝ) ^ (a + 1) - 1) (by linear_combination k + this) (by linarith)
  have g : m.primeFactors = Nat.primesLE P := by
    ext p
    rw [Nat.mem_primesLE]
    refine ⟨fun h => ⟨hl p h, Nat.prime_of_mem_primeFactors h⟩, fun ⟨h, hp⟩ => ?_⟩
    by_contra n
    have hlt : (p : ℝ) < P := mod_cast h.lt_of_ne (by grind)
    have p0 : 0 < (p : ℝ) := mod_cast hp.pos
    linarith [z hp n, (w hP).2.2.2, Real.rpow_lt_rpow p0.le hlt he, one_div_lt_one_div_of_lt p0 hlt]
  refine ⟨P, Nat.prime_of_mem_primeFactors hP, ?_, g, ?_⟩
  · by_contra
    interval_cases P <;> simp_all +decide
  rw [← g]
  refine ⟨fun p h => have := w h; ⟨this.1, this.2.1, this.2.2.1⟩, fun q hq h => z hq fun n => (hl q n).not_gt h, ?_, ?_⟩
  · rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors m0]
    nth_rw 3 [← Nat.prod_factorization_pow_eq_self m0]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast
    rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p h => ?_
    have p1 : 1 < (p : ℝ) := mod_cast (Nat.prime_of_mem_primeFactors h).one_lt
    rw [geom_sum_eq p1.ne']
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  · rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
