import OMAStatements.S_arxiv_2203_02843
import Mathlib

/-!
Write t l = r - p j + p l; the filter keeps exactly the l < j with t l > 0, and t is monotone below j.
Every suffix sum is at most the sum of its positive terms, hence at most the filtered sum. Conversely
the positive terms form a final segment [i₀, j) of range j (i₀ the least index with t i₀ > 0, or j if
there is none), so the filtered sum is itself the suffix sum at i₀.
-/

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_02843.main := by
  classical
  intro n r p hp j
  have hJ := j.isLt
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ => ?_)
  · by_cases h : ∃ l, l < (j : ℕ) ∧ (p (j : ℕ) : ℤ) - p l < r
    · obtain ⟨hs1, hs2⟩ := Nat.find_spec h
      have hfilt : (range (j : ℕ)).filter (fun i => (p (j : ℕ) : ℤ) - p i < r) =
          Ico (Nat.find h) (j : ℕ) := by
        ext l
        rw [mem_filter, mem_range, mem_Ico]
        constructor
        · rintro ⟨hl, hQ⟩
          exact ⟨Nat.find_min' h ⟨hl, hQ⟩, hl⟩
        · rintro ⟨h1, h2⟩
          have hle : p (Nat.find h) ≤ p l :=
            hp (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) h1
          omega
      rw [hfilt]
      exact Finset.le_sup' (OMA.S_arxiv_2203_02843.suffixSum p r j) (b := Nat.find h)
        (mem_range.mpr (by omega))
    · have hempty : (range (j : ℕ)).filter (fun i => (p (j : ℕ) : ℤ) - p i < r) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun l hl hQ => h ⟨l, mem_range.mp hl, hQ⟩
      have hzero : OMA.S_arxiv_2203_02843.suffixSum p r j j = 0 := by
        simp only [OMA.S_arxiv_2203_02843.suffixSum, Ico_self, sum_empty]
      rw [hempty, sum_empty, ← hzero]
      exact Finset.le_sup' (OMA.S_arxiv_2203_02843.suffixSum p r j) (mem_range.mpr (by omega))
  · show ∑ l ∈ Ico i (j : ℕ), ((r : ℤ) - p j + p l) ≤ _
    calc ∑ l ∈ Ico i (j : ℕ), ((r : ℤ) - p j + p l)
        ≤ ∑ l ∈ (Ico i (j : ℕ)).filter (fun l => (p (j : ℕ) : ℤ) - p l < r),
            ((r : ℤ) - p j + p l) := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun l _ => ?_
          split_ifs with h
          · exact le_rfl
          · omega
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ ?_) ?_
          · intro l hl
            rw [mem_Ico] at hl
            rw [mem_range]
            omega
          · intro l hl _
            rw [mem_filter] at hl
            omega
