import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R3
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R3.H3 := by
  intro n hn T hT h
  obtain ⟨h0, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  have hp := prod_primeFactors_pow_self h0.ne'
  let S := {p ∈ n.primeFactors | p ≠ 2 ∧ n.factorization p = 1}
  have e (f : ℕ → ℕ) : ∏ p ∈ S, f (p ^ n.factorization p) = ∏ p ∈ S, f p :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2.2, pow_one]
  rw [sum_udiv_eq_prod h0.ne'] at hs
  rw [← Finset.mul_prod_erase _ _ (Nat.mem_primeFactors.2 ⟨Nat.prime_two, by
      by_contra h; have := small_two_exponent hn (by simp [Nat.factorization_eq_zero_of_not_dvd h]); omega,
      h0.ne'⟩), ← Finset.filter_ne', ← Finset.prod_filter_not_mul_prod_filter _ (n.factorization · = 1),
    Finset.filter_filter, Finset.filter_filter] at hs hp
  rw [e (1 + ·)] at hs
  rw [e fun x => x] at hp
  exact unique_squarefree_completion (by positivity) hT (fun p hp => by simp at hp; tauto) h
    (by rw [mul_assoc, hs, mul_assoc, mul_assoc, hp])

