import OMAReductions.R_oeis_a181901_R1

-- Credit: @kimihiro64

namespace OMA.R_oeis_a181901_R1_H2_R1

open OMA.S_oeis_a181901

private theorem adjacent (k : ℕ) : s (k + 1) + s k = (p (k + 1) : ℤ) := by
  classical
  have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnew : k + 1 ∉ Finset.Icc 1 k := by
    simp [Finset.mem_Icc]
  have hs : (∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k + 1 - j) * (p j : ℤ)) = -s k := by
    rw [s, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (Finset.mem_Icc.mp hj).2
    rw [show k + 1 - j = k - j + 1 by omega, pow_succ]
    ring
  rw [show s (k + 1) = (p (k + 1) : ℤ) - s k by
    unfold s
    rw [hI, Finset.sum_insert hnew, hs]
    simp [s, sub_eq_add_neg]]
  ring

/-- A prime below the next prime cannot separate the sequence, by adjacent squares. -/
theorem prime_not_separating {n m : ℕ} (hn : 2 ≤ n) (hm : m.Prime)
    (hlt : m < p (n + 1)) : ¬Separates n m := by
  intro sep
  obtain ⟨j, hj⟩ := Nat.subset_range_nth (p := Nat.Prime) hm
  by_cases hj0 : j = 0
  · have hm2 : m = 2 := by simpa [hj0] using hj.symm
    rw [hm2] at sep
    apply sep 1 2 (by decide) (by decide) hn
    apply Int.modEq_iff_dvd.mpr
    refine ⟨s 2 ^ 2 - s 1 ^ 2, ?_⟩
    ring
  · have hInf : (Set.ofPred Nat.Prime).Infinite := fun hf =>
      Nat.not_bddAbove_setOfPred_prime hf.bddAbove
    have hlt' : Nat.nth Nat.Prime j < Nat.nth Nat.Prime n := by
      simpa [p, hj] using hlt
    have hjn : j < n := (Nat.nth_lt_nth hInf).mp hlt'
    have hadd : s (j + 1) + s j = (m : ℤ) := by
      simpa [p, hj] using adjacent j
    apply sep j (j + 1) (by omega) (by omega) (by omega)
    apply Int.modEq_iff_dvd.mpr
    refine ⟨2 * (s (j + 1) - s j), ?_⟩
    rw [← hadd]
    ring

private theorem one_value : a 1 = 1 := by
  have hw : 1 ∈ ({m : ℕ | 0 < m ∧ Separates 1 m} : Set ℕ) :=
    ⟨by decide, fun i k hi hik hk => by omega⟩
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _) hw
  · exact (csInf_mem ⟨1, hw⟩).1

/-- The three exceptional values not covered by the one-term argument. -/
def H1 : Prop := a 2 = 4 ∧ a 4 = 9 ∧ a 9 = 25

/-- Off the exceptions, the lower bound only needs to be tested for a nonprime least modulus. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ¬ (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 9) →
    ¬ (a n).Prime → p (n + 1) ≤ a n

theorem main : H1 → H2 → OMA.R_oeis_a181901_R1.H2 := by
  intro hsmall hnonprime n hn
  constructor
  · intro he
    rcases he with rfl | rfl | rfl | rfl
    · simpa using one_value
    · simpa using hsmall.1
    · simpa using hsmall.2.1
    · simpa using hsmall.2.2
  · intro he
    by_cases hp : (a n).Prime
    · by_contra! hlt
      have hex : ({m : ℕ | 0 < m ∧ Separates n m} : Set ℕ).Nonempty := by
        by_contra h
        have hempty := Set.not_nonempty_iff_eq_empty.mp h
        have hzero : a n = 0 := by simp [a, hempty]
        rw [hzero] at hp
        exact Nat.not_prime_zero hp
      have hmem : 0 < a n ∧ Separates n (a n) := csInf_mem hex
      exact prime_not_separating (by omega) hp hlt hmem.2
    · exact hnonprime n hn he hp

end OMA.R_oeis_a181901_R1_H2_R1

