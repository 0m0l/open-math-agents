import OMAReductions.R_Erdos386_erdos_386_variants_two_R1_H2_R1

namespace OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1

open Finset

/-- Find large squarefree triangular numbers with prime factors confined to
[a,b] and interval product less than a times the triangular number. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ n a b : ℕ,
    B ≤ n ∧ Squarefree (n.choose 2) ∧
    (∀ p : ℕ, p.Prime → p ∣ n.choose 2 → a ≤ p ∧ p ≤ b) ∧
    (∏ p ∈ (Icc a b).filter Nat.Prime, p) < a * n.choose 2

/-- Omitting even one factor from a set of positive integers costs at
least the lower bound on its elements. -/
def H2 : Prop :=
  ∀ (s t : Finset ℕ) (a : ℕ), s ⊂ t →
    (∀ p ∈ t, 0 < p ∧ a ≤ p) →
    a * (∏ p ∈ s, p) ≤ ∏ p ∈ t, p

theorem main : H1 → H2 → OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1.H1 := by
  intro findTriangle omission B
  obtain ⟨n, a, b, hn, hf, hrange, hsize⟩ := findTriangle (max B 3)
  have hn3 : 3 ≤ n := (le_max_right B 3).trans hn
  have htri : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with h | h
      · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
      · obtain ⟨k, hk⟩ := h
        exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _
    exact Nat.mul_div_cancel' heven
  have hsub : (n.choose 2).primeFactors ⊆ (Icc a b).filter Nat.Prime := by
    intro p hp
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr (hrange p hprime hd), hprime⟩
  have heq : (n.choose 2).primeFactors = (Icc a b).filter Nat.Prime := by
    by_contra h
    have hlt := omission _ _ a (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, h⟩) (by
      intro p hp
      obtain ⟨hi, hprime⟩ := mem_filter.mp hp
      exact ⟨hprime.pos, (mem_Icc.mp hi).1⟩)
    rw [Nat.prod_primeFactors_of_squarefree hf] at hlt
    exact (not_lt_of_ge hlt) hsize
  have hpred : n - 1 + 1 = n := by omega
  have hlarge := Nat.mul_le_mul_left n (show 2 ≤ n - 1 by omega)
  refine ⟨n.choose 2, a, b, ?_, hf, heq, n, n - 1, n, htri.symm, dvd_refl _, ?_, by omega, ?_⟩
  · have := (le_max_left B 3).trans hn
    omega
  · exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mpr (dvd_refl _)).symm
  · apply Nat.le_sqrt.mpr
    nlinarith

end OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1
