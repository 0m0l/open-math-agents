import OMAReductions.R_oeis_a248029_R1_H1_R1_H1_R1
import Mathlib
-- Step oeis-a248029.R1.H1.R1.H1.R1.H2
-- Credit: @lennyRug

theorem OMA.solution : OMA.R_oeis_a248029_R1_H1_R1_H1_R1.H2 := by
  show ∀ n : ℕ, n ≠ 0 → (∀ p ∈ n.primeFactors, Even (n.factorization p)) → IsSquare n
  intro n hn h
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨k, hk⟩ := h p hp
  rw [hk, ← pow_add]
  congr 1
  omega

