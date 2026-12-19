import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H2_R1

/-!
# Proof of `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R5.H2.R1.H1`

Combines Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`), finite-set uniformization of
eventual thresholds, and the triangle inequality for `1/p`-weighted prime averages.
-/

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H2_R1.H1 := by
  intro F H₁ H₂ ε hH₁ hH₂ hpt
  set P : Finset ℕ := (Finset.Ioc H₁ H₂).filter Nat.Prime
  have hP : P.Nonempty := by
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul H₁ (by omega)
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, le_trans hle hH₂⟩, hp⟩⟩
  set W : ℝ := ∑ p ∈ P, 1 / (p : ℝ)
  have hW : 0 < W := by
    refine Finset.sum_pos (fun p hp => ?_) hP
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
    exact one_div_pos.mpr hp_pos
  have hunif :
      ∀ S : Finset ℕ,
        (∀ p ∈ S, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → |F N - F (N / p)| ≤ ε) →
        ∃ N₀ : ℕ, ∀ p ∈ S, ∀ N : ℕ, N₀ ≤ N → |F N - F (N / p)| ≤ ε := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, fun p hp => (Finset.notMem_empty p hp).elim⟩
    | insert a s _ ih =>
      intro h
      obtain ⟨N1, hN1⟩ := h a (Finset.mem_insert_self a s)
      obtain ⟨N2, hN2⟩ := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
      refine ⟨max N1 N2, fun p hp N hN => ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hN1 N (le_trans (le_max_left N1 N2) hN)
      · exact hN2 p hp N (le_trans (le_max_right N1 N2) hN)
  obtain ⟨N₀, hN₀⟩ := hunif P (fun p hp => by
    obtain ⟨hI, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hI
    exact hpt p hpr h1 h2)
  refine ⟨N₀, fun N hN => ?_⟩
  have hFN : F N = (∑ p ∈ P, F N / (p : ℝ)) / W := by
    have hsum : ∑ p ∈ P, F N / (p : ℝ) = F N * W := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      ring
    rw [hsum, mul_div_assoc, div_self hW.ne', mul_one]
  have hdiff :
      F N - (∑ p ∈ P, F (N / p) / (p : ℝ)) / W =
        (∑ p ∈ P, (F N - F (N / p)) / (p : ℝ)) / W := by
    conv_lhs => rw [hFN]
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun p _ => ?_)
    ring
  rw [hdiff, abs_div, abs_of_pos hW, div_le_iff₀ hW]
  calc
    |∑ p ∈ P, (F N - F (N / p)) / (p : ℝ)|
        ≤ ∑ p ∈ P, |(F N - F (N / p)) / (p : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ P, |F N - F (N / p)| / (p : ℝ) := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [abs_div, Nat.abs_cast]
    _ ≤ ∑ p ∈ P, ε / (p : ℝ) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        exact div_le_div_of_nonneg_right (hN₀ p hp N hN) (Nat.cast_nonneg p)
    _ = ε * W := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        ring
