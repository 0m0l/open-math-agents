import OMAReductions.R_Erdos396_erdos_396_R10_H2_R2_H3_R1
import Mathlib

/-!
A prime `p > k` divides at most one of the `k + 1` consecutive numbers `n, n - 1, …, n - k`,
because two of them differ by a positive number at most `k < p`. So the `p`-adic valuation of
`n.descFactorial (k + 1) = ∏ i < k + 1, (n - i)` is the valuation of that single term.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R2_H3_R1.H3 := by
  intro k n p hkn hp hkp hne
  have hD : n.descFactorial (k + 1) = ∏ i ∈ Finset.range (k + 1), (n - i) :=
    Nat.descFactorial_eq_prod_range n (k + 1)
  have hnz : ∀ i ∈ Finset.range (k + 1), n - i ≠ 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    omega
  have hsum : (n.descFactorial (k + 1)).factorization p =
      ∑ i ∈ Finset.range (k + 1), (n - i).factorization p := by
    rw [hD, Nat.factorization_prod hnz, Finsupp.finsetSum_apply]
  obtain ⟨i0, hi0, hv⟩ : ∃ i ∈ Finset.range (k + 1), (n - i).factorization p ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (by rw [hsum]; exact Finset.sum_eq_zero h)
  have hi0k : i0 ≤ k := by
    rw [Finset.mem_range] at hi0
    omega
  have hdvd : p ∣ n - i0 := Nat.dvd_of_factorization_pos hv
  refine ⟨i0, hi0k, hdvd, ?_⟩
  rw [hsum]
  apply Finset.sum_eq_single i0
  · intro j hj hji
    rw [Finset.mem_range] at hj
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdj
    rcases lt_or_gt_of_ne hji with h | h
    · have h1 : p ∣ (n - j) - (n - i0) := by
        exact Nat.dvd_sub hdj hdvd
      have he : (n - j) - (n - i0) = i0 - j := by omega
      rw [he] at h1
      have := Nat.le_of_dvd (by omega) h1
      omega
    · have h1 : p ∣ (n - i0) - (n - j) := by
        exact Nat.dvd_sub hdvd hdj
      have he : (n - i0) - (n - j) = j - i0 := by omega
      rw [he] at h1
      have := Nat.le_of_dvd (by omega) h1
      omega
  · intro h
    exact absurd hi0 h
