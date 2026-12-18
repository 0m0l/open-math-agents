import OMAReductions.R_mo_368675_R2

-- Agent: codex
-- Model: gpt-6

open OMA.R_mo_368675_R2
open scoped BigOperators
open Finset

namespace Screen368675

lemma sum_three {m t : ℕ} (ht : t ∣ m) (h1 : 1 < t) (htm : t < m) :
    1 + t + m ≤ ArithmeticFunction.sigma 1 m := by
  rw [ArithmeticFunction.sigma_one_apply]
  have hs : ({1, t, m} : Finset ℕ) ⊆ m.divisors := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨ht, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have h := Finset.sum_le_sum_of_subset hs (f := fun i : ℕ => i)
  simpa [show 1 ≠ t by omega, show 1 ≠ m by omega, show t ≠ m by omega,
    Nat.add_assoc] using h

lemma sigma_prime_of_eq {m : ℕ} (_hm : 0 < m)
    (hs : ArithmeticFunction.sigma 1 m = m + 1) : m.Prime := by
  apply Nat.sum_properDivisors_eq_one_iff_prime.mp
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  omega

lemma geometric_two (k : ℕ) :
    (∑ i ∈ range (k + 1), 2 ^ i) + 1 = 2 ^ (k + 1) := by
  simpa using (geom_sum_mul_add (1 : ℕ) (k + 1))

lemma even_case : H1 := by
  intro n hn he hs
  let k := n.factorization 2
  let m := n / 2 ^ k
  have hn0 : n ≠ 0 := by omega
  have hm : 0 < m := Nat.ordCompl_pos 2 hn0
  have hnkm : 2 ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hc : (2 ^ k).Coprime m := (Nat.coprime_ordCompl Nat.prime_two hn0).pow_left k
  have hsig : (∑ i ∈ range (k + 1), 2 ^ i) * ArithmeticFunction.sigma 1 m = 2 * n := by
    rw [← ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
      ← ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
        ArithmeticFunction.isMultiplicative_sigma hc, hnkm, hs]
  let d := ∑ i ∈ range (k + 1), 2 ^ i
  have hd : d + 1 = 2 ^ (k + 1) := geometric_two k
  have hdpos : 0 < d := by
    dsimp [d]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩
  have hdp : d * ArithmeticFunction.sigma 1 m = d * m + m := by
    change d * ArithmeticFunction.sigma 1 m = _ at hsig
    calc
      _ = 2 * n := hsig
      _ = (d + 1) * m := by rw [hd, pow_succ, ← hnkm]; ring
      _ = _ := by ring
  have hdm : d ∣ m := by
    have hh : d ∣ d * m + m := by
      rw [← hdp]
      exact dvd_mul_right d _
    have hh' := Nat.dvd_sub hh (dvd_mul_right d m)
    simpa using hh'
  obtain ⟨t, ht⟩ := hdm
  have htpos : 0 < t := by
    by_contra! h
    have : t = 0 := by omega
    simp [this] at ht
    omega
  have hst : ArithmeticFunction.sigma 1 m = m + t := by
    apply Nat.eq_of_mul_eq_mul_left hdpos
    calc
      d * ArithmeticFunction.sigma 1 m = d * m + m := hdp
      _ = d * (m + t) := by rw [ht]; ring
  have hdgt : 1 < d := by
    have hk : 0 < k := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp
      (even_iff_two_dvd.mp he)
    have hpow : 2 < 2 ^ (k + 1) := by
      exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 1 < k + 1))
    omega
  have htone : t = 1 := by
    by_contra h
    have htgt : 1 < t := by omega
    have htm : t < m := by rw [ht]; nlinarith
    have hdiv : t ∣ m := ⟨d, by rw [ht]; ring⟩
    have hh := sum_three hdiv htgt htm
    omega
  have hmprime : m.Prime := sigma_prime_of_eq hm (by omega)
  have hmne : m ≠ 2 := by
    intro h
    have hh := Nat.not_dvd_ordCompl Nat.prime_two hn0
    change ¬2 ∣ m at hh
    exact hh (h ▸ dvd_rfl)
  refine ⟨m, hmprime, ?_⟩
  rw [← hnkm, Nat.factorization_mul (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) (by omega : m ≠ 0)]
  simp [Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_self hmprime,
    Ne.symm hmne]

end Screen368675

theorem OMA.solution : OMA.R_mo_368675_R2.H1 :=
  Screen368675.even_case
