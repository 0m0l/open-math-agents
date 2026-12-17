import OMAStatements.S_arxiv_2403_09876
import Mathlib

open OMA.S_arxiv_2403_09876

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_09876.main := by
  intro m t ht x
  have hc : ∀ k, 0 < (m.factorial : ℝ) / ((m - 2 * k).factorial * (k.factorial : ℝ)) := by
    intro k; positivity
  constructor
  · intro h
    rcases Nat.even_or_odd m with ⟨j, hj⟩ | hodd
    · exfalso
      have hpos : 0 < heatPolynomial m t x := by
        unfold heatPolynomial
        apply Finset.sum_pos'
        · intro k _
          have he : Even (m - 2 * k) := by
            rw [hj]; exact ⟨j - k, by omega⟩
          have := he.pow_nonneg x
          have := hc k
          positivity
        · refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
          have : m - 2 * j = 0 := by omega
          rw [show x ^ (m - 2 * j) = 1 by rw [this, pow_zero], mul_one]
          exact mul_pos (hc j) (pow_pos ht j)
      linarith
    · refine ⟨hodd, ?_⟩
      by_contra hx
      obtain ⟨j, hj⟩ := hodd
      have hm2 : m / 2 = j := by omega
      have hrw : heatPolynomial m t x = x * ∑ k ∈ Finset.range (j + 1),
          (m.factorial : ℝ) / ((m - 2 * k).factorial * (k.factorial : ℝ)) *
            (x ^ 2) ^ (j - k) * t ^ k := by
        unfold heatPolynomial
        rw [hm2, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : k ≤ j := by have := Finset.mem_range.mp hk; omega
        have : m - 2 * k = 2 * (j - k) + 1 := by omega
        rw [this, pow_succ, pow_mul]; ring
      have hS : 0 < ∑ k ∈ Finset.range (j + 1),
          (m.factorial : ℝ) / ((m - 2 * k).factorial * (k.factorial : ℝ)) *
            (x ^ 2) ^ (j - k) * t ^ k := by
        apply Finset.sum_pos'
        · intro k _
          have := hc k
          positivity
        · refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
          rw [Nat.sub_self, pow_zero, mul_one]
          exact mul_pos (hc j) (pow_pos ht j)
      rw [hrw] at h
      rcases mul_eq_zero.mp h with h1 | h1
      · exact hx h1
      · linarith
  · rintro ⟨⟨j, hj⟩, rfl⟩
    unfold heatPolynomial
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : k ≤ j := by have := Finset.mem_range.mp hk; omega
    have : m - 2 * k ≠ 0 := by omega
    rw [zero_pow this]; ring
