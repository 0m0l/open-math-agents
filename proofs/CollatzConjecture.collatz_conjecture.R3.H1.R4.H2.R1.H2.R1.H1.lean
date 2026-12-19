import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1
import Mathlib

section
open Classical

theorem st5_aux (S : ℕ → Prop) (hS : ∀ m : ℕ, S m → 1 ≤ m) (k : ℕ) :
    ∑ m ∈ (Finset.range (2 ^ k)).filter S, (1 : ℚ) / m ≤
      ∑ j ∈ Finset.range k,
        (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter S).card : ℚ) / (2 ^ j : ℚ) := by
  induction k with
  | zero =>
    have : (Finset.range (2 ^ 0)).filter S = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro h hm
      have := hS m hm
      simp at h
      omega
    rw [this]; simp
  | succ k ih =>
    have hsplit : (Finset.range (2 ^ (k + 1))).filter S =
        (Finset.range (2 ^ k)).filter S ∪ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter S := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      constructor
      · rintro ⟨h, hm⟩
        by_cases h2 : m < 2 ^ k
        · exact Or.inl ⟨h2, hm⟩
        · exact Or.inr ⟨⟨by omega, h⟩, hm⟩
      · rintro (⟨h, hm⟩ | ⟨⟨_, h⟩, hm⟩)
        · exact ⟨by rw [pow_succ]; omega, hm⟩
        · exact ⟨h, hm⟩
    have hdisj : Disjoint ((Finset.range (2 ^ k)).filter S)
        ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter S) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_range_succ]
    refine add_le_add ih ?_
    calc ∑ m ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter S, (1 : ℚ) / m
        ≤ ∑ m ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter S, (1 : ℚ) / (2 ^ k : ℚ) := by
          apply Finset.sum_le_sum
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_Ico] at hm
          have h1 : ((2 ^ k : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm.1.1
          have h2 : (0 : ℚ) < ((2 ^ k : ℕ) : ℚ) := by positivity
          push_cast at h1 h2
          exact one_div_le_one_div_of_le h2 h1
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp

end

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1.H1 := by
  intro S hS k
  exact st5_aux S hS k
