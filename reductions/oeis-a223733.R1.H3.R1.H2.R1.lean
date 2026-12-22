import OMAReductions.R_oeis_a223733_R1_H3_R1
import Mathlib

/-
  Every n with 4000 < n ≤ 5000 and n ≡ 1 (mod 4) has at least three
  representations as a sum of three nonzero coprime squares, exhibited
  explicitly, so none of these n is a term (a term has exactly two).
  The leftover is the same claim for n > 5000 congruent to 1 (mod 4).
-/

namespace OMA.R_oeis_a223733_R1_H3_R1_H2_R1

open OMA.S_oeis_a223733

private theorem not_term_of_three {n : ℕ} {t u v : ℕ × ℕ × ℕ}
    (ht : t ∈ reps n) (hu : u ∈ reps n) (hv : v ∈ reps n)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v) : ¬ IsTerm n := by
  intro hT
  have hsub : ({t, u, v} : Set (ℕ × ℕ × ℕ)) ⊆ reps n := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have htuv : t ∉ ({u, v} : Set (ℕ × ℕ × ℕ)) := by
    simp [htv, htu]
  have huv' : u ∉ ({v} : Set (ℕ × ℕ × ℕ)) := by
    simp [huv]
  have h3 : ({t, u, v} : Set (ℕ × ℕ × ℕ)).encard = 3 := by
    rw [Set.encard_insert_of_notMem htuv, Set.encard_insert_of_notMem huv', Set.encard_singleton]
    norm_num
  have hle : (3 : ℕ∞) ≤ (reps n).encard := by
    rw [← h3]
    exact Set.encard_mono hsub
  have h32 : (3 : ℕ∞) ≤ 2 := by
    simpa [hT.2] using hle
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) h32

private theorem three_reps_4001 :
    (⟨1, 20, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4001 ∧
    (⟨1, 36, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4001 ∧
    (⟨4, 4, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4001 ∧
    (⟨1, 20, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 36, 52⟩ ∧
    (⟨1, 20, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 4, 63⟩ ∧
    (⟨1, 36, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 4, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4005 :
    (⟨2, 40, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4005 ∧
    (⟨4, 25, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4005 ∧
    (⟨14, 28, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4005 ∧
    (⟨2, 40, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 25, 58⟩ ∧
    (⟨2, 40, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 28, 55⟩ ∧
    (⟨4, 25, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 28, 55⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4009 :
    (⟨2, 6, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4009 ∧
    (⟨2, 33, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4009 ∧
    (⟨3, 20, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4009 ∧
    (⟨2, 6, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 33, 54⟩ ∧
    (⟨2, 6, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 20, 60⟩ ∧
    (⟨2, 33, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 20, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4013 :
    (⟨5, 12, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4013 ∧
    (⟨6, 16, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4013 ∧
    (⟨6, 29, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4013 ∧
    (⟨5, 12, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 16, 61⟩ ∧
    (⟨5, 12, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 29, 56⟩ ∧
    (⟨6, 16, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 29, 56⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4017 :
    (⟨2, 13, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4017 ∧
    (⟨4, 40, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4017 ∧
    (⟨10, 14, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4017 ∧
    (⟨2, 13, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 40, 49⟩ ∧
    (⟨2, 13, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 14, 61⟩ ∧
    (⟨4, 40, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 14, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4021 :
    (⟨4, 6, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4021 ∧
    (⟨4, 33, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4021 ∧
    (⟨6, 41, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4021 ∧
    (⟨4, 6, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 33, 54⟩ ∧
    (⟨4, 6, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 41, 48⟩ ∧
    (⟨4, 33, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 41, 48⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4025 :
    (⟨2, 39, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4025 ∧
    (⟨5, 36, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4025 ∧
    (⟨6, 25, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4025 ∧
    (⟨2, 39, 50⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 36, 52⟩ ∧
    (⟨2, 39, 50⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 25, 58⟩ ∧
    (⟨5, 36, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 25, 58⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4029 :
    (⟨4, 13, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4029 ∧
    (⟨8, 11, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4029 ∧
    (⟨8, 22, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4029 ∧
    (⟨4, 13, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 11, 62⟩ ∧
    (⟨4, 13, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 22, 59⟩ ∧
    (⟨8, 11, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 22, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4033 :
    (⟨12, 17, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4033 ∧
    (⟨18, 30, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4033 ∧
    (⟨21, 26, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4033 ∧
    (⟨12, 17, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 30, 53⟩ ∧
    (⟨12, 17, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 26, 54⟩ ∧
    (⟨18, 30, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 26, 54⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4037 :
    (⟨1, 30, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4037 ∧
    (⟨2, 8, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4037 ∧
    (⟨2, 28, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4037 ∧
    (⟨1, 30, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 8, 63⟩ ∧
    (⟨1, 30, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 28, 57⟩ ∧
    (⟨2, 8, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 28, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4041 :
    (⟨1, 14, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4041 ∧
    (⟨1, 26, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4041 ∧
    (⟨8, 16, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4041 ∧
    (⟨1, 14, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 26, 58⟩ ∧
    (⟨1, 14, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 16, 61⟩ ∧
    (⟨1, 26, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 16, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4045 :
    (⟨2, 21, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4045 ∧
    (⟨3, 30, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4045 ∧
    (⟨11, 18, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4045 ∧
    (⟨2, 21, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 30, 56⟩ ∧
    (⟨2, 21, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 18, 60⟩ ∧
    (⟨3, 30, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 18, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4049 :
    (⟨2, 18, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4049 ∧
    (⟨2, 38, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4049 ∧
    (⟨3, 14, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4049 ∧
    (⟨2, 18, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 38, 51⟩ ∧
    (⟨2, 18, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 14, 62⟩ ∧
    (⟨2, 38, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 14, 62⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4053 :
    (⟨1, 44, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4053 ∧
    (⟨2, 32, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4053 ∧
    (⟨8, 25, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4053 ∧
    (⟨1, 44, 46⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 32, 55⟩ ∧
    (⟨1, 44, 46⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 25, 58⟩ ∧
    (⟨2, 32, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 25, 58⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4057 :
    (⟨4, 21, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4057 ∧
    (⟨6, 39, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4057 ∧
    (⟨18, 22, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4057 ∧
    (⟨4, 21, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 39, 50⟩ ∧
    (⟨4, 21, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 22, 57⟩ ∧
    (⟨6, 39, 50⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 22, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4061 :
    (⟨2, 24, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4061 ∧
    (⟨3, 44, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4061 ∧
    (⟨4, 18, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4061 ∧
    (⟨2, 24, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 44, 46⟩ ∧
    (⟨2, 24, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 18, 61⟩ ∧
    (⟨3, 44, 46⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 18, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4065 :
    (⟨4, 32, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4065 ∧
    (⟨5, 14, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4065 ∧
    (⟨5, 26, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4065 ∧
    (⟨4, 32, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 14, 62⟩ ∧
    (⟨4, 32, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 26, 58⟩ ∧
    (⟨5, 14, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 26, 58⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4069 :
    (⟨1, 42, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4069 ∧
    (⟨6, 8, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4069 ∧
    (⟨6, 28, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4069 ∧
    (⟨1, 42, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 8, 63⟩ ∧
    (⟨1, 42, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 28, 57⟩ ∧
    (⟨6, 8, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 28, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4073 :
    (⟨1, 34, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4073 ∧
    (⟨2, 10, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4073 ∧
    (⟨2, 15, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4073 ∧
    (⟨1, 34, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 10, 63⟩ ∧
    (⟨1, 34, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 15, 62⟩ ∧
    (⟨2, 10, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 15, 62⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4077 :
    (⟨2, 37, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4077 ∧
    (⟨5, 44, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4077 ∧
    (⟨8, 13, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4077 ∧
    (⟨2, 37, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 44, 46⟩ ∧
    (⟨2, 37, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 13, 62⟩ ∧
    (⟨5, 44, 46⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 13, 62⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4081 :
    (⟨3, 34, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4081 ∧
    (⟨6, 18, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4081 ∧
    (⟨6, 38, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4081 ∧
    (⟨3, 34, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 18, 61⟩ ∧
    (⟨3, 34, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 38, 51⟩ ∧
    (⟨6, 18, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 38, 51⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4085 :
    (⟨1, 22, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4085 ∧
    (⟨4, 10, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4085 ∧
    (⟨4, 15, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4085 ∧
    (⟨1, 22, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 10, 63⟩ ∧
    (⟨1, 22, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 15, 62⟩ ∧
    (⟨4, 10, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 15, 62⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4089 :
    (⟨4, 37, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4089 ∧
    (⟨7, 14, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4089 ∧
    (⟨7, 26, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4089 ∧
    (⟨4, 37, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 14, 62⟩ ∧
    (⟨4, 37, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 26, 58⟩ ∧
    (⟨7, 14, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 26, 58⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4093 :
    (⟨3, 22, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4093 ∧
    (⟨5, 42, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4093 ∧
    (⟨6, 24, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4093 ∧
    (⟨3, 22, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 42, 48⟩ ∧
    (⟨3, 22, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 24, 59⟩ ∧
    (⟨5, 42, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 24, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4097 :
    (⟨2, 27, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4097 ∧
    (⟨5, 34, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4097 ∧
    (⟨8, 8, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4097 ∧
    (⟨2, 27, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 34, 54⟩ ∧
    (⟨2, 27, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 8, 63⟩ ∧
    (⟨5, 34, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 8, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4101 :
    (⟨1, 2, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4101 ∧
    (⟨1, 16, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4101 ∧
    (⟨1, 40, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4101 ∧
    (⟨1, 2, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 16, 62⟩ ∧
    (⟨1, 2, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 40, 50⟩ ∧
    (⟨1, 16, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 40, 50⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4105 :
    (⟨6, 10, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4105 ∧
    (⟨6, 15, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4105 ∧
    (⟨8, 21, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4105 ∧
    (⟨6, 10, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 15, 62⟩ ∧
    (⟨6, 10, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 21, 60⟩ ∧
    (⟨6, 15, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 21, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4109 :
    (⟨2, 3, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4109 ∧
    (⟨2, 36, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4109 ∧
    (⟨3, 16, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4109 ∧
    (⟨2, 3, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 36, 53⟩ ∧
    (⟨2, 3, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 16, 62⟩ ∧
    (⟨2, 36, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 16, 62⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4113 :
    (⟨1, 4, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4113 ∧
    (⟨4, 31, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4113 ∧
    (⟨8, 32, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4113 ∧
    (⟨1, 4, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 31, 56⟩ ∧
    (⟨1, 4, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 32, 55⟩ ∧
    (⟨4, 31, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 32, 55⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4117 :
    (⟨2, 12, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4117 ∧
    (⟨7, 42, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4117 ∧
    (⟨9, 30, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4117 ∧
    (⟨2, 12, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 42, 48⟩ ∧
    (⟨2, 12, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 30, 56⟩ ∧
    (⟨7, 42, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 30, 56⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4121 :
    (⟨3, 4, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4121 ∧
    (⟨4, 36, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4121 ∧
    (⟨7, 34, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4121 ∧
    (⟨3, 4, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 36, 53⟩ ∧
    (⟨3, 4, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 34, 54⟩ ∧
    (⟨4, 36, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 34, 54⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4125 :
    (⟨2, 5, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4125 ∧
    (⟨2, 20, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4125 ∧
    (⟨5, 16, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4125 ∧
    (⟨2, 5, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 20, 61⟩ ∧
    (⟨2, 5, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 16, 62⟩ ∧
    (⟨2, 20, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 16, 62⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4129 :
    (⟨4, 12, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4129 ∧
    (⟨6, 27, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4129 ∧
    (⟨12, 41, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4129 ∧
    (⟨4, 12, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 27, 58⟩ ∧
    (⟨4, 12, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 41, 48⟩ ∧
    (⟨6, 27, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 41, 48⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4133 :
    (⟨1, 6, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4133 ∧
    (⟨2, 23, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4133 ∧
    (⟨6, 31, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4133 ∧
    (⟨1, 6, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 23, 60⟩ ∧
    (⟨1, 6, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 31, 56⟩ ∧
    (⟨2, 23, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 31, 56⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4137 :
    (⟨2, 17, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4137 ∧
    (⟨4, 5, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4137 ∧
    (⟨4, 20, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4137 ∧
    (⟨2, 17, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 5, 64⟩ ∧
    (⟨2, 17, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 20, 61⟩ ∧
    (⟨4, 5, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 20, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4141 :
    (⟨3, 6, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4141 ∧
    (⟨6, 36, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4141 ∧
    (⟨10, 21, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4141 ∧
    (⟨3, 6, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 36, 53⟩ ∧
    (⟨3, 6, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 21, 60⟩ ∧
    (⟨6, 36, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 21, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4145 :
    (⟨2, 35, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4145 ∧
    (⟨2, 45, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4145 ∧
    (⟨4, 23, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4145 ∧
    (⟨2, 35, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 45, 46⟩ ∧
    (⟨2, 35, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 23, 60⟩ ∧
    (⟨2, 45, 46⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 23, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4149 :
    (⟨1, 28, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4149 ∧
    (⟨1, 38, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4149 ∧
    (⟨2, 7, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4149 ∧
    (⟨1, 28, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 38, 52⟩ ∧
    (⟨1, 28, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 7, 64⟩ ∧
    (⟨1, 38, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 7, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4153 :
    (⟨2, 30, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4153 ∧
    (⟨9, 34, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4153 ∧
    (⟨16, 36, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4153 ∧
    (⟨2, 30, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 34, 54⟩ ∧
    (⟨2, 30, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨16, 36, 51⟩ ∧
    (⟨9, 34, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨16, 36, 51⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4157 :
    (⟨2, 43, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4157 ∧
    (⟨3, 28, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4157 ∧
    (⟨3, 38, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4157 ∧
    (⟨2, 43, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 28, 58⟩ ∧
    (⟨2, 43, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 38, 52⟩ ∧
    (⟨3, 28, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 38, 52⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4161 :
    (⟨1, 8, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4161 ∧
    (⟨1, 32, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4161 ∧
    (⟨2, 26, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4161 ∧
    (⟨1, 8, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 32, 56⟩ ∧
    (⟨1, 8, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 26, 59⟩ ∧
    (⟨1, 32, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 26, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4165 :
    (⟨4, 30, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4165 ∧
    (⟨6, 23, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4165 ∧
    (⟨9, 22, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4165 ∧
    (⟨4, 30, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 23, 60⟩ ∧
    (⟨4, 30, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 22, 60⟩ ∧
    (⟨6, 23, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 22, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4169 :
    (⟨1, 18, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4169 ∧
    (⟨2, 14, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4169 ∧
    (⟨2, 42, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4169 ∧
    (⟨1, 18, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 14, 63⟩ ∧
    (⟨1, 18, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 42, 49⟩ ∧
    (⟨2, 14, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 42, 49⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4173 :
    (⟨4, 26, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4173 ∧
    (⟨5, 28, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4173 ∧
    (⟨5, 38, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4173 ∧
    (⟨4, 26, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 28, 58⟩ ∧
    (⟨4, 26, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 38, 52⟩ ∧
    (⟨5, 28, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 38, 52⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4177 :
    (⟨1, 24, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4177 ∧
    (⟨3, 18, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4177 ∧
    (⟨6, 35, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4177 ∧
    (⟨1, 24, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 18, 62⟩ ∧
    (⟨1, 24, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 35, 54⟩ ∧
    (⟨3, 18, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 35, 54⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4181 :
    (⟨2, 9, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4181 ∧
    (⟨4, 14, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4181 ∧
    (⟨4, 42, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4181 ∧
    (⟨2, 9, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 14, 63⟩ ∧
    (⟨2, 9, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 42, 49⟩ ∧
    (⟨4, 14, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 42, 49⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4185 :
    (⟨2, 34, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4185 ∧
    (⟨2, 41, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4185 ∧
    (⟨5, 8, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4185 ∧
    (⟨2, 34, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 41, 50⟩ ∧
    (⟨2, 34, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 8, 64⟩ ∧
    (⟨2, 41, 50⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 8, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4189 :
    (⟨6, 43, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4189 ∧
    (⟨11, 42, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4189 ∧
    (⟨12, 18, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4189 ∧
    (⟨6, 43, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 42, 48⟩ ∧
    (⟨6, 43, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 18, 61⟩ ∧
    (⟨11, 42, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 18, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4193 :
    (⟨4, 9, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4193 ∧
    (⟨5, 18, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4193 ∧
    (⟨6, 26, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4193 ∧
    (⟨4, 9, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 18, 62⟩ ∧
    (⟨4, 9, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 26, 59⟩ ∧
    (⟨5, 18, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 26, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4197 :
    (⟨1, 10, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4197 ∧
    (⟨4, 34, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4197 ∧
    (⟨4, 41, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4197 ∧
    (⟨1, 10, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 34, 55⟩ ∧
    (⟨1, 10, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 41, 50⟩ ∧
    (⟨4, 34, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 41, 50⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4201 :
    (⟨5, 24, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4201 ∧
    (⟨6, 14, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4201 ∧
    (⟨6, 42, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4201 ∧
    (⟨5, 24, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 14, 63⟩ ∧
    (⟨5, 24, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 42, 49⟩ ∧
    (⟨6, 14, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 42, 49⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4205 :
    (⟨2, 40, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4205 ∧
    (⟨3, 10, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4205 ∧
    (⟨8, 35, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4205 ∧
    (⟨2, 40, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 10, 64⟩ ∧
    (⟨2, 40, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 35, 54⟩ ∧
    (⟨3, 10, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 35, 54⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4209 :
    (⟨2, 19, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4209 ∧
    (⟨2, 22, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4209 ∧
    (⟨2, 29, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4209 ∧
    (⟨2, 19, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 22, 61⟩ ∧
    (⟨2, 19, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 29, 58⟩ ∧
    (⟨2, 22, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 29, 58⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4213 :
    (⟨1, 36, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4213 ∧
    (⟨6, 9, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4213 ∧
    (⟨8, 30, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4213 ∧
    (⟨1, 36, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 9, 64⟩ ∧
    (⟨1, 36, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 30, 57⟩ ∧
    (⟨6, 9, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 30, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4217 :
    (⟨4, 40, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4217 ∧
    (⟨6, 34, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4217 ∧
    (⟨6, 41, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4217 ∧
    (⟨4, 40, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 34, 55⟩ ∧
    (⟨4, 40, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 41, 50⟩ ∧
    (⟨6, 34, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 41, 50⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4221 :
    (⟨2, 11, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4221 ∧
    (⟨4, 19, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4221 ∧
    (⟨4, 22, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4221 ∧
    (⟨2, 11, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 19, 62⟩ ∧
    (⟨2, 11, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 22, 61⟩ ∧
    (⟨4, 19, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 22, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4225 :
    (⟨7, 24, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4225 ∧
    (⟨15, 36, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4225 ∧
    (⟨20, 24, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4225 ∧
    (⟨7, 24, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 36, 52⟩ ∧
    (⟨7, 24, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 24, 57⟩ ∧
    (⟨15, 36, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 24, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4229 :
    (⟨2, 16, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4229 ∧
    (⟨2, 25, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4229 ∧
    (⟨2, 33, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4229 ∧
    (⟨2, 16, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 25, 60⟩ ∧
    (⟨2, 16, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 33, 56⟩ ∧
    (⟨2, 25, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 33, 56⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4233 :
    (⟨1, 46, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4233 ∧
    (⟨2, 2, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4233 ∧
    (⟨4, 11, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4233 ∧
    (⟨1, 46, 46⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 2, 65⟩ ∧
    (⟨1, 46, 46⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 11, 64⟩ ∧
    (⟨2, 2, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 11, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4237 :
    (⟨5, 36, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4237 ∧
    (⟨6, 40, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4237 ∧
    (⟨12, 27, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4237 ∧
    (⟨5, 36, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 40, 51⟩ ∧
    (⟨5, 36, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 27, 58⟩ ∧
    (⟨6, 40, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 27, 58⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4241 :
    (⟨1, 12, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4241 ∧
    (⟨1, 44, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4241 ∧
    (⟨3, 46, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4241 ∧
    (⟨1, 12, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 44, 48⟩ ∧
    (⟨1, 12, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 46, 46⟩ ∧
    (⟨1, 44, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 46, 46⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4245 :
    (⟨1, 20, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4245 ∧
    (⟨2, 4, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4245 ∧
    (⟨7, 10, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4245 ∧
    (⟨1, 20, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 4, 65⟩ ∧
    (⟨1, 20, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 10, 64⟩ ∧
    (⟨2, 4, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 10, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4249 :
    (⟨3, 12, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4249 ∧
    (⟨3, 44, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4249 ∧
    (⟨9, 18, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4249 ∧
    (⟨3, 12, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 44, 48⟩ ∧
    (⟨3, 12, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 18, 62⟩ ∧
    (⟨3, 44, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 18, 62⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4253 :
    (⟨3, 20, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4253 ∧
    (⟨6, 11, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4253 ∧
    (⟨10, 43, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4253 ∧
    (⟨3, 20, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 11, 64⟩ ∧
    (⟨3, 20, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 43, 48⟩ ∧
    (⟨6, 11, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 43, 48⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4257 :
    (⟨2, 38, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4257 ∧
    (⟨4, 4, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4257 ∧
    (⟨5, 46, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4257 ∧
    (⟨2, 38, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 4, 65⟩ ∧
    (⟨2, 38, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 46, 46⟩ ∧
    (⟨4, 4, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 46, 46⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4261 :
    (⟨6, 16, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4261 ∧
    (⟨6, 25, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4261 ∧
    (⟨6, 33, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4261 ∧
    (⟨6, 16, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 25, 60⟩ ∧
    (⟨6, 16, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 33, 56⟩ ∧
    (⟨6, 25, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 33, 56⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4265 :
    (⟨1, 30, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4265 ∧
    (⟨1, 42, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4265 ∧
    (⟨2, 6, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4265 ∧
    (⟨1, 30, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 42, 50⟩ ∧
    (⟨1, 30, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 6, 65⟩ ∧
    (⟨1, 42, 50⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 6, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4269 :
    (⟨2, 13, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4269 ∧
    (⟨2, 28, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4269 ∧
    (⟨4, 38, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4269 ∧
    (⟨2, 13, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 28, 59⟩ ∧
    (⟨2, 13, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 38, 53⟩ ∧
    (⟨2, 28, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 38, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4273 :
    (⟨3, 30, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4273 ∧
    (⟨3, 42, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4273 ∧
    (⟨12, 23, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4273 ∧
    (⟨3, 30, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 42, 50⟩ ∧
    (⟨3, 30, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 23, 60⟩ ∧
    (⟨3, 42, 50⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 23, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4277 :
    (⟨1, 26, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4277 ∧
    (⟨2, 32, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4277 ∧
    (⟨4, 6, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4277 ∧
    (⟨1, 26, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 32, 57⟩ ∧
    (⟨1, 26, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 6, 65⟩ ∧
    (⟨2, 32, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 6, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4281 :
    (⟨4, 13, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4281 ∧
    (⟨4, 28, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4281 ∧
    (⟨7, 46, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4281 ∧
    (⟨4, 13, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 28, 59⟩ ∧
    (⟨4, 13, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 46, 46⟩ ∧
    (⟨4, 28, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 46, 46⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4285 :
    (⟨3, 26, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4285 ∧
    (⟨12, 35, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4285 ∧
    (⟨12, 45, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4285 ∧
    (⟨3, 26, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 35, 54⟩ ∧
    (⟨3, 26, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 45, 46⟩ ∧
    (⟨12, 35, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 45, 46⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4289 :
    (⟨2, 21, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4289 ∧
    (⟨2, 37, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4289 ∧
    (⟨4, 32, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4289 ∧
    (⟨2, 21, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 37, 54⟩ ∧
    (⟨2, 21, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 32, 57⟩ ∧
    (⟨2, 37, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 32, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4293 :
    (⟨1, 14, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4293 ∧
    (⟨1, 34, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4293 ∧
    (⟨2, 8, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4293 ∧
    (⟨1, 14, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 34, 56⟩ ∧
    (⟨1, 14, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 8, 65⟩ ∧
    (⟨1, 34, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 8, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4297 :
    (⟨2, 18, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4297 ∧
    (⟨6, 6, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4297 ∧
    (⟨11, 24, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4297 ∧
    (⟨2, 18, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 6, 65⟩ ∧
    (⟨2, 18, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 24, 60⟩ ∧
    (⟨6, 6, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 24, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4301 :
    (⟨2, 24, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4301 ∧
    (⟨3, 14, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4301 ∧
    (⟨3, 34, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4301 ∧
    (⟨2, 24, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 14, 64⟩ ∧
    (⟨2, 24, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 34, 56⟩ ∧
    (⟨3, 14, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 34, 56⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4305 :
    (⟨1, 40, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4305 ∧
    (⟨4, 8, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4305 ∧
    (⟨10, 19, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4305 ∧
    (⟨1, 40, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 8, 65⟩ ∧
    (⟨1, 40, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 19, 62⟩ ∧
    (⟨4, 8, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 19, 62⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4309 :
    (⟨4, 18, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4309 ∧
    (⟨6, 32, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4309 ∧
    (⟨12, 14, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4309 ∧
    (⟨4, 18, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 32, 57⟩ ∧
    (⟨4, 18, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 14, 63⟩ ∧
    (⟨6, 32, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 14, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4313 :
    (⟨3, 40, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4313 ∧
    (⟨4, 24, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4313 ∧
    (⟨7, 30, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4313 ∧
    (⟨3, 40, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 24, 61⟩ ∧
    (⟨3, 40, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 30, 58⟩ ∧
    (⟨4, 24, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 30, 58⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4317 :
    (⟨5, 14, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4317 ∧
    (⟨5, 34, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4317 ∧
    (⟨8, 38, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4317 ∧
    (⟨5, 14, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 34, 56⟩ ∧
    (⟨5, 14, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 38, 53⟩ ∧
    (⟨5, 34, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 38, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4321 :
    (⟨6, 21, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4321 ∧
    (⟨6, 37, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4321 ∧
    (⟨9, 12, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4321 ∧
    (⟨6, 21, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 37, 54⟩ ∧
    (⟨6, 21, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 12, 64⟩ ∧
    (⟨6, 37, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 12, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4325 :
    (⟨2, 15, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4325 ∧
    (⟨2, 36, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4325 ∧
    (⟨6, 8, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4325 ∧
    (⟨2, 15, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 36, 55⟩ ∧
    (⟨2, 15, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 8, 65⟩ ∧
    (⟨2, 36, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 8, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4329 :
    (⟨1, 22, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4329 ∧
    (⟨2, 10, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4329 ∧
    (⟨2, 31, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4329 ∧
    (⟨1, 22, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 10, 65⟩ ∧
    (⟨1, 22, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 31, 58⟩ ∧
    (⟨2, 10, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 31, 58⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4333 :
    (⟨2, 27, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4333 ∧
    (⟨2, 45, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4333 ∧
    (⟨6, 24, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4333 ∧
    (⟨2, 27, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 45, 48⟩ ∧
    (⟨2, 27, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 24, 61⟩ ∧
    (⟨2, 45, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 24, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4337 :
    (⟨3, 22, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4337 ∧
    (⟨4, 15, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4337 ∧
    (⟨4, 36, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4337 ∧
    (⟨3, 22, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 15, 64⟩ ∧
    (⟨3, 22, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 36, 55⟩ ∧
    (⟨4, 15, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 36, 55⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4341 :
    (⟨2, 44, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4341 ∧
    (⟨4, 10, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4341 ∧
    (⟨4, 31, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4341 ∧
    (⟨2, 44, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 10, 65⟩ ∧
    (⟨2, 44, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 31, 58⟩ ∧
    (⟨4, 10, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 31, 58⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4345 :
    (⟨4, 27, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4345 ∧
    (⟨4, 45, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4345 ∧
    (⟨9, 30, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4345 ∧
    (⟨4, 27, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 45, 48⟩ ∧
    (⟨4, 27, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 30, 58⟩ ∧
    (⟨4, 45, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 30, 58⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4349 :
    (⟨8, 21, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4349 ∧
    (⟨8, 37, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4349 ∧
    (⟨12, 19, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4349 ∧
    (⟨8, 21, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 37, 54⟩ ∧
    (⟨8, 21, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 19, 62⟩ ∧
    (⟨8, 37, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 19, 62⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4353 :
    (⟨1, 16, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4353 ∧
    (⟨2, 43, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4353 ∧
    (⟨4, 44, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4353 ∧
    (⟨1, 16, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 43, 50⟩ ∧
    (⟨1, 16, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 44, 49⟩ ∧
    (⟨2, 43, 50⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 44, 49⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4357 :
    (⟨6, 15, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4357 ∧
    (⟨6, 36, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4357 ∧
    (⟨8, 18, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4357 ∧
    (⟨6, 15, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 36, 55⟩ ∧
    (⟨6, 15, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 18, 63⟩ ∧
    (⟨6, 36, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 18, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4361 :
    (⟨1, 2, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4361 ∧
    (⟨1, 38, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4361 ∧
    (⟨3, 16, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4361 ∧
    (⟨1, 2, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 38, 54⟩ ∧
    (⟨1, 2, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 16, 64⟩ ∧
    (⟨1, 38, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 16, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4365 :
    (⟨2, 35, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4365 ∧
    (⟨4, 43, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4365 ∧
    (⟨10, 13, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4365 ∧
    (⟨2, 35, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 43, 50⟩ ∧
    (⟨2, 35, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 13, 64⟩ ∧
    (⟨4, 43, 50⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 13, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4369 :
    (⟨2, 3, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4369 ∧
    (⟨2, 42, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4369 ∧
    (⟨3, 38, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4369 ∧
    (⟨2, 3, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 42, 51⟩ ∧
    (⟨2, 3, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 38, 54⟩ ∧
    (⟨2, 42, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 38, 54⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4373 :
    (⟨1, 4, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4373 ∧
    (⟨2, 12, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4373 ∧
    (⟨2, 20, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4373 ∧
    (⟨1, 4, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 12, 65⟩ ∧
    (⟨1, 4, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 20, 63⟩ ∧
    (⟨2, 12, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 20, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4377 :
    (⟨2, 23, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4377 ∧
    (⟨4, 35, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4377 ∧
    (⟨5, 16, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4377 ∧
    (⟨2, 23, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 35, 56⟩ ∧
    (⟨2, 23, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 16, 64⟩ ∧
    (⟨4, 35, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 16, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4381 :
    (⟨3, 4, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4381 ∧
    (⟨4, 42, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4381 ∧
    (⟨13, 36, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4381 ∧
    (⟨3, 4, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 42, 51⟩ ∧
    (⟨3, 4, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 36, 54⟩ ∧
    (⟨4, 42, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 36, 54⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4385 :
    (⟨1, 28, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4385 ∧
    (⟨2, 5, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4385 ∧
    (⟨2, 30, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4385 ∧
    (⟨1, 28, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 5, 66⟩ ∧
    (⟨1, 28, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 30, 59⟩ ∧
    (⟨2, 5, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 30, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4389 :
    (⟨1, 32, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4389 ∧
    (⟨2, 17, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4389 ∧
    (⟨2, 41, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4389 ∧
    (⟨1, 32, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 17, 64⟩ ∧
    (⟨1, 32, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 41, 52⟩ ∧
    (⟨2, 17, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 41, 52⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4393 :
    (⟨1, 6, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4393 ∧
    (⟨3, 28, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4393 ∧
    (⟨8, 27, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4393 ∧
    (⟨1, 6, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 28, 60⟩ ∧
    (⟨1, 6, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 27, 60⟩ ∧
    (⟨3, 28, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 27, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4397 :
    (⟨3, 32, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4397 ∧
    (⟨4, 5, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4397 ∧
    (⟨4, 30, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4397 ∧
    (⟨3, 32, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 5, 66⟩ ∧
    (⟨3, 32, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 30, 59⟩ ∧
    (⟨4, 5, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 30, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4401 :
    (⟨2, 26, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4401 ∧
    (⟨4, 17, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4401 ∧
    (⟨4, 41, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4401 ∧
    (⟨2, 26, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 17, 64⟩ ∧
    (⟨2, 26, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 41, 52⟩ ∧
    (⟨4, 17, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 41, 52⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4405 :
    (⟨6, 12, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4405 ∧
    (⟨6, 20, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4405 ∧
    (⟨16, 30, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4405 ∧
    (⟨6, 12, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 20, 63⟩ ∧
    (⟨6, 12, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨16, 30, 57⟩ ∧
    (⟨6, 20, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨16, 30, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4409 :
    (⟨2, 7, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4409 ∧
    (⟨2, 34, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4409 ∧
    (⟨5, 28, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4409 ∧
    (⟨2, 7, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 34, 57⟩ ∧
    (⟨2, 7, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 28, 60⟩ ∧
    (⟨2, 34, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 28, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4413 :
    (⟨2, 40, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4413 ∧
    (⟨4, 26, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4413 ∧
    (⟨5, 32, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4413 ∧
    (⟨2, 40, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 26, 61⟩ ∧
    (⟨2, 40, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 32, 58⟩ ∧
    (⟨4, 26, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 32, 58⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4417 :
    (⟨5, 6, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4417 ∧
    (⟨6, 30, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4417 ∧
    (⟨12, 32, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4417 ∧
    (⟨5, 6, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 30, 59⟩ ∧
    (⟨5, 6, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 32, 57⟩ ∧
    (⟨6, 30, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 32, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4421 :
    (⟨1, 8, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4421 ∧
    (⟨1, 18, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4421 ∧
    (⟨1, 24, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4421 ∧
    (⟨1, 8, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 18, 64⟩ ∧
    (⟨1, 8, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 24, 62⟩ ∧
    (⟨1, 18, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 24, 62⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4425 :
    (⟨2, 14, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4425 ∧
    (⟨4, 40, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4425 ∧
    (⟨8, 35, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4425 ∧
    (⟨2, 14, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 40, 53⟩ ∧
    (⟨2, 14, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 35, 56⟩ ∧
    (⟨4, 40, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 35, 56⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4429 :
    (⟨3, 8, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4429 ∧
    (⟨3, 18, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4429 ∧
    (⟨3, 24, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4429 ∧
    (⟨3, 8, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 18, 64⟩ ∧
    (⟨3, 8, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 24, 62⟩ ∧
    (⟨3, 18, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 24, 62⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4433 :
    (⟨1, 36, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4433 ∧
    (⟨6, 26, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4433 ∧
    (⟨7, 28, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4433 ∧
    (⟨1, 36, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 26, 61⟩ ∧
    (⟨1, 36, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 28, 60⟩ ∧
    (⟨6, 26, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 28, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4437 :
    (⟨1, 44, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4437 ∧
    (⟨4, 14, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4437 ∧
    (⟨7, 32, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4437 ∧
    (⟨1, 44, 50⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 14, 65⟩ ∧
    (⟨1, 44, 50⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 32, 58⟩ ∧
    (⟨4, 14, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 32, 58⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4441 :
    (⟨2, 9, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4441 ∧
    (⟨2, 39, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4441 ∧
    (⟨3, 36, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4441 ∧
    (⟨2, 9, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 39, 54⟩ ∧
    (⟨2, 9, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 36, 56⟩ ∧
    (⟨2, 39, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 36, 56⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4445 :
    (⟨2, 29, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4445 ∧
    (⟨3, 44, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4445 ∧
    (⟨5, 8, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4445 ∧
    (⟨2, 29, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 44, 50⟩ ∧
    (⟨2, 29, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 8, 66⟩ ∧
    (⟨3, 44, 50⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 8, 66⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4449 :
    (⟨8, 17, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4449 ∧
    (⟨8, 41, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4449 ∧
    (⟨10, 43, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4449 ∧
    (⟨8, 17, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 41, 52⟩ ∧
    (⟨8, 17, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 43, 50⟩ ∧
    (⟨8, 41, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 43, 50⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4453 :
    (⟨4, 9, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4453 ∧
    (⟨4, 39, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4453 ∧
    (⟨18, 23, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4453 ∧
    (⟨4, 9, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 39, 54⟩ ∧
    (⟨4, 9, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 23, 60⟩ ∧
    (⟨4, 39, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 23, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4457 :
    (⟨1, 10, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4457 ∧
    (⟨2, 22, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4457 ∧
    (⟨2, 33, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4457 ∧
    (⟨1, 10, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 22, 63⟩ ∧
    (⟨1, 10, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 33, 58⟩ ∧
    (⟨2, 22, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 33, 58⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4461 :
    (⟨2, 19, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4461 ∧
    (⟨5, 44, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4461 ∧
    (⟨8, 26, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4461 ∧
    (⟨2, 19, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 44, 50⟩ ∧
    (⟨2, 19, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 26, 61⟩ ∧
    (⟨5, 44, 50⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 26, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4465 :
    (⟨3, 10, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4465 ∧
    (⟨9, 28, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4465 ∧
    (⟨10, 42, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4465 ∧
    (⟨3, 10, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 28, 60⟩ ∧
    (⟨3, 10, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 42, 51⟩ ∧
    (⟨9, 28, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 42, 51⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4469 :
    (⟨1, 42, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4469 ∧
    (⟨4, 22, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4469 ∧
    (⟨4, 33, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4469 ∧
    (⟨1, 42, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 22, 63⟩ ∧
    (⟨1, 42, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 33, 58⟩ ∧
    (⟨4, 22, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 33, 58⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4473 :
    (⟨2, 25, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4473 ∧
    (⟨2, 38, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4473 ∧
    (⟨4, 19, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4473 ∧
    (⟨2, 25, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 38, 55⟩ ∧
    (⟨2, 25, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 19, 64⟩ ∧
    (⟨2, 38, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 19, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4477 :
    (⟨3, 42, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4477 ∧
    (⟨6, 29, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4477 ∧
    (⟨18, 43, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4477 ∧
    (⟨3, 42, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 29, 60⟩ ∧
    (⟨3, 42, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 43, 48⟩ ∧
    (⟨6, 29, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 43, 48⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4481 :
    (⟨2, 11, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4481 ∧
    (⟨5, 10, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4481 ∧
    (⟨7, 36, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4481 ∧
    (⟨2, 11, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 10, 66⟩ ∧
    (⟨2, 11, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 36, 56⟩ ∧
    (⟨5, 10, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 36, 56⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4485 :
    (⟨2, 16, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4485 ∧
    (⟨4, 25, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4485 ∧
    (⟨4, 38, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4485 ∧
    (⟨2, 16, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 25, 62⟩ ∧
    (⟨2, 16, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 38, 55⟩ ∧
    (⟨4, 25, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 38, 55⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4489 :
    (⟨6, 22, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4489 ∧
    (⟨6, 33, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4489 ∧
    (⟨14, 18, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4489 ∧
    (⟨6, 22, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 33, 58⟩ ∧
    (⟨6, 22, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 18, 63⟩ ∧
    (⟨6, 33, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 18, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4493 :
    (⟨4, 11, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4493 ∧
    (⟨5, 42, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4493 ∧
    (⟨6, 19, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4493 ∧
    (⟨4, 11, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 42, 52⟩ ∧
    (⟨4, 11, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 19, 64⟩ ∧
    (⟨5, 42, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 19, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4497 :
    (⟨1, 20, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4497 ∧
    (⟨2, 2, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4497 ∧
    (⟨4, 16, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4497 ∧
    (⟨1, 20, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 2, 67⟩ ∧
    (⟨1, 20, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 16, 65⟩ ∧
    (⟨2, 2, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 16, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4501 :
    (⟨1, 12, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4501 ∧
    (⟨1, 30, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4501 ∧
    (⟨8, 9, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4501 ∧
    (⟨1, 12, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 30, 60⟩ ∧
    (⟨1, 12, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 9, 66⟩ ∧
    (⟨1, 30, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 9, 66⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4505 :
    (⟨3, 20, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4505 ∧
    (⟨6, 25, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4505 ∧
    (⟨6, 38, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4505 ∧
    (⟨3, 20, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 25, 62⟩ ∧
    (⟨3, 20, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 38, 55⟩ ∧
    (⟨6, 25, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 38, 55⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4509 :
    (⟨2, 4, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4509 ∧
    (⟨2, 28, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4509 ∧
    (⟨2, 32, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4509 ∧
    (⟨2, 4, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 28, 61⟩ ∧
    (⟨2, 4, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 32, 59⟩ ∧
    (⟨2, 28, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 32, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4513 :
    (⟨6, 11, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4513 ∧
    (⟨9, 36, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4513 ∧
    (⟨12, 12, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4513 ∧
    (⟨6, 11, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 36, 56⟩ ∧
    (⟨6, 11, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 12, 65⟩ ∧
    (⟨9, 36, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 12, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4517 :
    (⟨1, 40, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4517 ∧
    (⟨2, 47, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4517 ∧
    (⟨6, 16, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4517 ∧
    (⟨1, 40, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 47, 48⟩ ∧
    (⟨1, 40, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 16, 65⟩ ∧
    (⟨2, 47, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 16, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4521 :
    (⟨1, 26, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4521 ∧
    (⟨1, 34, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4521 ∧
    (⟨2, 46, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4521 ∧
    (⟨1, 26, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 34, 58⟩ ∧
    (⟨1, 26, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 46, 49⟩ ∧
    (⟨1, 34, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 46, 49⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4525 :
    (⟨3, 40, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4525 ∧
    (⟨5, 12, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4525 ∧
    (⟨12, 30, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4525 ∧
    (⟨3, 40, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 12, 66⟩ ∧
    (⟨3, 40, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 30, 59⟩ ∧
    (⟨5, 12, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 30, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4529 :
    (⟨2, 6, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4529 ∧
    (⟨2, 13, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4529 ∧
    (⟨2, 45, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4529 ∧
    (⟨2, 6, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 13, 66⟩ ∧
    (⟨2, 6, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 45, 50⟩ ∧
    (⟨2, 13, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 45, 50⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4533 :
    (⟨4, 46, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4533 ∧
    (⟨8, 25, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4533 ∧
    (⟨8, 38, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4533 ∧
    (⟨4, 46, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 25, 62⟩ ∧
    (⟨4, 46, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 38, 55⟩ ∧
    (⟨8, 25, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 38, 55⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4537 :
    (⟨9, 10, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4537 ∧
    (⟨10, 39, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4537 ∧
    (⟨19, 24, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4537 ∧
    (⟨9, 10, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 39, 54⟩ ∧
    (⟨9, 10, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 24, 60⟩ ∧
    (⟨10, 39, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 24, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4541 :
    (⟨2, 21, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4541 ∧
    (⟨2, 44, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4541 ∧
    (⟨4, 6, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4541 ∧
    (⟨2, 21, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 44, 51⟩ ∧
    (⟨2, 21, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 6, 67⟩ ∧
    (⟨2, 44, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 6, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4545 :
    (⟨5, 26, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4545 ∧
    (⟨5, 34, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4545 ∧
    (⟨7, 20, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4545 ∧
    (⟨5, 26, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 34, 58⟩ ∧
    (⟨5, 26, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 20, 64⟩ ∧
    (⟨5, 34, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 20, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4549 :
    (⟨2, 24, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4549 ∧
    (⟨2, 36, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4549 ∧
    (⟨6, 47, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4549 ∧
    (⟨2, 24, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 36, 57⟩ ∧
    (⟨2, 24, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 47, 48⟩ ∧
    (⟨2, 36, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 47, 48⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4553 :
    (⟨1, 14, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4553 ∧
    (⟨2, 18, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4553 ∧
    (⟨4, 21, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4553 ∧
    (⟨1, 14, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 18, 65⟩ ∧
    (⟨1, 14, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 21, 64⟩ ∧
    (⟨2, 18, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 21, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4557 :
    (⟨2, 8, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4557 ∧
    (⟨2, 43, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4557 ∧
    (⟨10, 19, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4557 ∧
    (⟨2, 8, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 43, 52⟩ ∧
    (⟨2, 8, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 19, 64⟩ ∧
    (⟨2, 43, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 19, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4561 :
    (⟨3, 14, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4561 ∧
    (⟨4, 24, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4561 ∧
    (⟨4, 36, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4561 ∧
    (⟨3, 14, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 24, 63⟩ ∧
    (⟨3, 14, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 36, 57⟩ ∧
    (⟨4, 24, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 36, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4565 :
    (⟨2, 31, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4565 ∧
    (⟨4, 18, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4565 ∧
    (⟨7, 40, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4565 ∧
    (⟨2, 31, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 18, 65⟩ ∧
    (⟨2, 31, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 40, 54⟩ ∧
    (⟨4, 18, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 40, 54⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4569 :
    (⟨4, 8, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4569 ∧
    (⟨4, 43, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4569 ∧
    (⟨7, 26, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4569 ∧
    (⟨4, 8, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 43, 52⟩ ∧
    (⟨4, 8, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 26, 62⟩ ∧
    (⟨4, 43, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 26, 62⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4573 :
    (⟨6, 21, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4573 ∧
    (⟨6, 44, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4573 ∧
    (⟨19, 36, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4573 ∧
    (⟨6, 21, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 44, 51⟩ ∧
    (⟨6, 21, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 36, 54⟩ ∧
    (⟨6, 44, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 36, 54⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4577 :
    (⟨2, 27, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4577 ∧
    (⟨2, 42, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4577 ∧
    (⟨4, 31, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4577 ∧
    (⟨2, 27, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 42, 53⟩ ∧
    (⟨2, 27, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 31, 60⟩ ∧
    (⟨2, 42, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 31, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4581 :
    (⟨1, 22, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4581 ∧
    (⟨1, 38, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4581 ∧
    (⟨8, 46, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4581 ∧
    (⟨1, 22, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 38, 56⟩ ∧
    (⟨1, 22, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 46, 49⟩ ∧
    (⟨1, 38, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 46, 49⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4585 :
    (⟨2, 15, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4585 ∧
    (⟨6, 18, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4585 ∧
    (⟨12, 29, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4585 ∧
    (⟨2, 15, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 18, 65⟩ ∧
    (⟨2, 15, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 29, 60⟩ ∧
    (⟨6, 18, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 29, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4589 :
    (⟨3, 22, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4589 ∧
    (⟨3, 38, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4589 ∧
    (⟨4, 27, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4589 ∧
    (⟨3, 22, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 38, 56⟩ ∧
    (⟨3, 22, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 27, 62⟩ ∧
    (⟨3, 38, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 27, 62⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4593 :
    (⟨2, 10, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4593 ∧
    (⟨2, 35, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4593 ∧
    (⟨14, 26, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4593 ∧
    (⟨2, 10, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 35, 58⟩ ∧
    (⟨2, 10, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 26, 61⟩ ∧
    (⟨2, 35, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 26, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4597 :
    (⟨4, 15, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4597 ∧
    (⟨6, 31, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4597 ∧
    (⟨9, 40, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4597 ∧
    (⟨4, 15, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 31, 60⟩ ∧
    (⟨4, 15, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 40, 54⟩ ∧
    (⟨6, 31, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 40, 54⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4601 :
    (⟨2, 41, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4601 ∧
    (⟨7, 14, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4601 ∧
    (⟨8, 21, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4601 ∧
    (⟨2, 41, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 14, 66⟩ ∧
    (⟨2, 41, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 21, 64⟩ ∧
    (⟨7, 14, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 21, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4605 :
    (⟨4, 10, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4605 ∧
    (⟨4, 35, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4605 ∧
    (⟨5, 22, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4605 ∧
    (⟨4, 10, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 35, 58⟩ ∧
    (⟨4, 10, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 22, 64⟩ ∧
    (⟨4, 35, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 22, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4609 :
    (⟨1, 48, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4609 ∧
    (⟨6, 27, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4609 ∧
    (⟨6, 42, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4609 ∧
    (⟨1, 48, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 27, 62⟩ ∧
    (⟨1, 48, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 42, 53⟩ ∧
    (⟨6, 27, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 42, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4613 :
    (⟨1, 16, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4613 ∧
    (⟨4, 41, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4613 ∧
    (⟨8, 18, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4613 ∧
    (⟨1, 16, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 41, 54⟩ ∧
    (⟨1, 16, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 18, 65⟩ ∧
    (⟨4, 41, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 18, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4617 :
    (⟨1, 46, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4617 ∧
    (⟨8, 8, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4617 ∧
    (⟨8, 43, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4617 ∧
    (⟨1, 46, 50⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 8, 67⟩ ∧
    (⟨1, 46, 50⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 43, 52⟩ ∧
    (⟨8, 8, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 43, 52⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4621 :
    (⟨3, 16, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4621 ∧
    (⟨11, 12, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4621 ∧
    (⟨11, 30, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4621 ∧
    (⟨3, 16, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 12, 66⟩ ∧
    (⟨3, 16, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 30, 60⟩ ∧
    (⟨11, 12, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 30, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4625 :
    (⟨1, 32, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4625 ∧
    (⟨2, 30, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4625 ∧
    (⟨3, 46, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4625 ∧
    (⟨1, 32, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 30, 61⟩ ∧
    (⟨1, 32, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 46, 50⟩ ∧
    (⟨2, 30, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 46, 50⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4629 :
    (⟨1, 2, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4629 ∧
    (⟨1, 28, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4629 ∧
    (⟨2, 20, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4629 ∧
    (⟨1, 2, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 28, 62⟩ ∧
    (⟨1, 2, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 20, 65⟩ ∧
    (⟨1, 28, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 20, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4633 :
    (⟨3, 32, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4633 ∧
    (⟨5, 48, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4633 ∧
    (⟨6, 41, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4633 ∧
    (⟨3, 32, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 48, 48⟩ ∧
    (⟨3, 32, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 41, 54⟩ ∧
    (⟨5, 48, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 41, 54⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4637 :
    (⟨2, 3, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4637 ∧
    (⟨2, 12, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4637 ∧
    (⟨3, 28, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4637 ∧
    (⟨2, 3, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 12, 67⟩ ∧
    (⟨2, 3, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 28, 62⟩ ∧
    (⟨2, 12, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 28, 62⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4641 :
    (⟨1, 4, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4641 ∧
    (⟨1, 44, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4641 ∧
    (⟨2, 34, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4641 ∧
    (⟨1, 4, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 44, 52⟩ ∧
    (⟨1, 4, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 34, 59⟩ ∧
    (⟨1, 44, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 34, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4645 :
    (⟨8, 15, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4645 ∧
    (⟨10, 24, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4645 ∧
    (⟨10, 36, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4645 ∧
    (⟨8, 15, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 24, 63⟩ ∧
    (⟨8, 15, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 36, 57⟩ ∧
    (⟨10, 24, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 36, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4649 :
    (⟨2, 17, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4649 ∧
    (⟨2, 26, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4649 ∧
    (⟨3, 4, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4649 ∧
    (⟨2, 17, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 26, 63⟩ ∧
    (⟨2, 17, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 4, 68⟩ ∧
    (⟨2, 26, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 4, 68⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4653 :
    (⟨2, 5, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4653 ∧
    (⟨4, 34, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4653 ∧
    (⟨5, 28, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4653 ∧
    (⟨2, 5, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 34, 59⟩ ∧
    (⟨2, 5, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 28, 62⟩ ∧
    (⟨4, 34, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 28, 62⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4657 :
    (⟨6, 30, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4657 ∧
    (⟨7, 48, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4657 ∧
    (⟨12, 47, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4657 ∧
    (⟨6, 30, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 48, 48⟩ ∧
    (⟨6, 30, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 47, 48⟩ ∧
    (⟨7, 48, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 47, 48⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4661 :
    (⟨1, 6, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4661 ∧
    (⟨1, 36, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4661 ∧
    (⟨2, 39, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4661 ∧
    (⟨1, 6, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 36, 58⟩ ∧
    (⟨1, 6, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 39, 56⟩ ∧
    (⟨1, 36, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 39, 56⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4665 :
    (⟨4, 5, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4665 ∧
    (⟨5, 44, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4665 ∧
    (⟨7, 46, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4665 ∧
    (⟨4, 5, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 44, 52⟩ ∧
    (⟨4, 5, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 46, 50⟩ ∧
    (⟨5, 44, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 46, 50⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4669 :
    (⟨3, 6, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4669 ∧
    (⟨3, 36, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4669 ∧
    (⟨6, 12, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4669 ∧
    (⟨3, 6, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 36, 58⟩ ∧
    (⟨3, 6, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 12, 67⟩ ∧
    (⟨3, 36, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 12, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4673 :
    (⟨1, 24, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4673 ∧
    (⟨4, 39, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4673 ∧
    (⟨6, 34, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4673 ∧
    (⟨1, 24, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 39, 56⟩ ∧
    (⟨1, 24, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 34, 59⟩ ∧
    (⟨4, 39, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 34, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4677 :
    (⟨2, 7, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4677 ∧
    (⟨7, 28, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4677 ∧
    (⟨14, 16, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4677 ∧
    (⟨2, 7, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 28, 62⟩ ∧
    (⟨2, 7, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 16, 65⟩ ∧
    (⟨7, 28, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 16, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4681 :
    (⟨1, 18, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4681 ∧
    (⟨1, 42, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4681 ∧
    (⟨3, 24, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4681 ∧
    (⟨1, 18, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 42, 54⟩ ∧
    (⟨1, 18, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 24, 64⟩ ∧
    (⟨1, 42, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 24, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4685 :
    (⟨5, 6, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4685 ∧
    (⟨5, 36, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4685 ∧
    (⟨8, 30, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4685 ∧
    (⟨5, 6, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 36, 58⟩ ∧
    (⟨5, 6, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 30, 61⟩ ∧
    (⟨5, 36, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 30, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4689 :
    (⟨1, 8, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4689 ∧
    (⟨2, 14, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4689 ∧
    (⟨2, 29, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4689 ∧
    (⟨1, 8, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 14, 67⟩ ∧
    (⟨1, 8, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 29, 62⟩ ∧
    (⟨2, 14, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 29, 62⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4693 :
    (⟨2, 33, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4693 ∧
    (⟨6, 39, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4693 ∧
    (⟨9, 16, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4693 ∧
    (⟨2, 33, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 39, 56⟩ ∧
    (⟨2, 33, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 16, 66⟩ ∧
    (⟨6, 39, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 16, 66⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4697 :
    (⟨2, 38, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4697 ∧
    (⟨3, 8, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4697 ∧
    (⟨5, 24, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4697 ∧
    (⟨2, 38, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 8, 68⟩ ∧
    (⟨2, 38, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 24, 64⟩ ∧
    (⟨3, 8, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 24, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4701 :
    (⟨4, 14, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4701 ∧
    (⟨4, 29, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4701 ∧
    (⟨8, 34, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4701 ∧
    (⟨4, 14, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 29, 62⟩ ∧
    (⟨4, 14, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 34, 59⟩ ∧
    (⟨4, 29, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 34, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4705 :
    (⟨4, 33, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4705 ∧
    (⟨5, 18, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4705 ∧
    (⟨5, 42, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4705 ∧
    (⟨4, 33, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 18, 66⟩ ∧
    (⟨4, 33, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 42, 54⟩ ∧
    (⟨5, 18, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 42, 54⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4709 :
    (⟨2, 9, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4709 ∧
    (⟨2, 48, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4709 ∧
    (⟨4, 38, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4709 ∧
    (⟨2, 9, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 48, 49⟩ ∧
    (⟨2, 9, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 38, 57⟩ ∧
    (⟨2, 48, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 38, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4713 :
    (⟨2, 22, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4713 ∧
    (⟨2, 47, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4713 ∧
    (⟨5, 8, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4713 ∧
    (⟨2, 22, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 47, 50⟩ ∧
    (⟨2, 22, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 8, 68⟩ ∧
    (⟨2, 47, 50⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 8, 68⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4717 :
    (⟨12, 27, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4717 ∧
    (⟨12, 42, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4717 ∧
    (⟨21, 26, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4717 ∧
    (⟨12, 27, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 42, 53⟩ ∧
    (⟨12, 27, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 26, 60⟩ ∧
    (⟨12, 42, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 26, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4721 :
    (⟨2, 19, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4721 ∧
    (⟨2, 46, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4721 ∧
    (⟨4, 9, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4721 ∧
    (⟨2, 19, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 46, 51⟩ ∧
    (⟨2, 19, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 9, 68⟩ ∧
    (⟨2, 46, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 9, 68⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4725 :
    (⟨1, 10, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4725 ∧
    (⟨2, 25, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4725 ∧
    (⟨4, 22, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4725 ∧
    (⟨1, 10, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 25, 64⟩ ∧
    (⟨1, 10, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 22, 65⟩ ∧
    (⟨2, 25, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 22, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4729 :
    (⟨6, 38, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4729 ∧
    (⟨7, 18, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4729 ∧
    (⟨7, 42, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4729 ∧
    (⟨6, 38, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 18, 66⟩ ∧
    (⟨6, 38, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 42, 54⟩ ∧
    (⟨7, 18, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 42, 54⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4733 :
    (⟨2, 45, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4733 ∧
    (⟨3, 10, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4733 ∧
    (⟨4, 19, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4733 ∧
    (⟨2, 45, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 10, 68⟩ ∧
    (⟨2, 45, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 19, 66⟩ ∧
    (⟨3, 10, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 19, 66⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4737 :
    (⟨1, 40, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4737 ∧
    (⟨2, 37, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4737 ∧
    (⟨4, 25, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4737 ∧
    (⟨1, 40, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 37, 58⟩ ∧
    (⟨1, 40, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 25, 64⟩ ∧
    (⟨2, 37, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 25, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4741 :
    (⟨6, 9, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4741 ∧
    (⟨6, 48, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4741 ∧
    (⟨9, 36, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4741 ∧
    (⟨6, 9, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 48, 49⟩ ∧
    (⟨6, 9, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 36, 58⟩ ∧
    (⟨6, 48, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 36, 58⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4745 :
    (⟨1, 30, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4745 ∧
    (⟨3, 40, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4745 ∧
    (⟨4, 45, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4745 ∧
    (⟨1, 30, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 40, 56⟩ ∧
    (⟨1, 30, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 45, 52⟩ ∧
    (⟨3, 40, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 45, 52⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4749 :
    (⟨2, 11, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4749 ∧
    (⟨2, 16, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4749 ∧
    (⟨2, 32, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4749 ∧
    (⟨2, 11, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 16, 67⟩ ∧
    (⟨2, 11, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 32, 61⟩ ∧
    (⟨2, 16, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 32, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4753 :
    (⟨3, 30, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4753 ∧
    (⟨6, 19, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4753 ∧
    (⟨6, 46, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4753 ∧
    (⟨3, 30, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 19, 66⟩ ∧
    (⟨3, 30, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 46, 51⟩ ∧
    (⟨6, 19, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 46, 51⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4757 :
    (⟨1, 20, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4757 ∧
    (⟨1, 34, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4757 ∧
    (⟨2, 28, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4757 ∧
    (⟨1, 20, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 34, 60⟩ ∧
    (⟨1, 20, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 28, 63⟩ ∧
    (⟨1, 34, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 28, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4761 :
    (⟨4, 11, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4761 ∧
    (⟨4, 16, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4761 ∧
    (⟨4, 32, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4761 ∧
    (⟨4, 11, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 16, 67⟩ ∧
    (⟨4, 11, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 32, 61⟩ ∧
    (⟨4, 16, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 32, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4765 :
    (⟨3, 20, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4765 ∧
    (⟨3, 34, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4765 ∧
    (⟨6, 45, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4765 ∧
    (⟨3, 20, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 34, 60⟩ ∧
    (⟨3, 20, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 45, 52⟩ ∧
    (⟨3, 34, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 45, 52⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4769 :
    (⟨1, 12, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4769 ∧
    (⟨2, 2, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4769 ∧
    (⟨2, 43, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4769 ∧
    (⟨1, 12, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 2, 69⟩ ∧
    (⟨1, 12, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 43, 54⟩ ∧
    (⟨2, 2, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 43, 54⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4773 :
    (⟨1, 26, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4773 ∧
    (⟨7, 10, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4773 ∧
    (⟨8, 22, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4773 ∧
    (⟨1, 26, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 10, 68⟩ ∧
    (⟨1, 26, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 22, 65⟩ ∧
    (⟨7, 10, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 22, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4777 :
    (⟨3, 12, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4777 ∧
    (⟨12, 12, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4777 ∧
    (⟨13, 48, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4777 ∧
    (⟨3, 12, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 12, 67⟩ ∧
    (⟨3, 12, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 48, 48⟩ ∧
    (⟨12, 12, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 48, 48⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4781 :
    (⟨2, 4, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4781 ∧
    (⟨2, 36, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4781 ∧
    (⟨3, 26, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4781 ∧
    (⟨2, 4, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 36, 59⟩ ∧
    (⟨2, 4, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 26, 64⟩ ∧
    (⟨2, 36, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 26, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4785 :
    (⟨7, 40, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4785 ∧
    (⟨8, 25, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4785 ∧
    (⟨10, 14, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4785 ∧
    (⟨7, 40, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 25, 64⟩ ∧
    (⟨7, 40, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 14, 67⟩ ∧
    (⟨8, 25, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 14, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4789 :
    (⟨6, 28, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4789 ∧
    (⟨10, 33, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4789 ∧
    (⟨12, 17, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4789 ∧
    (⟨6, 28, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 33, 60⟩ ∧
    (⟨6, 28, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 17, 66⟩ ∧
    (⟨10, 33, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 17, 66⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4793 :
    (⟨2, 42, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4793 ∧
    (⟨4, 4, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4793 ∧
    (⟨4, 36, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4793 ∧
    (⟨2, 42, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 4, 69⟩ ∧
    (⟨2, 42, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 36, 59⟩ ∧
    (⟨4, 4, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 36, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4797 :
    (⟨2, 13, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4797 ∧
    (⟨5, 26, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4797 ∧
    (⟨8, 37, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4797 ∧
    (⟨2, 13, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 26, 64⟩ ∧
    (⟨2, 13, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 37, 58⟩ ∧
    (⟨5, 26, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 37, 58⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4801 :
    (⟨2, 6, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4801 ∧
    (⟨2, 21, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4801 ∧
    (⟨6, 43, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4801 ∧
    (⟨2, 6, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 21, 66⟩ ∧
    (⟨2, 6, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 43, 54⟩ ∧
    (⟨2, 21, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 43, 54⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4805 :
    (⟨1, 48, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4805 ∧
    (⟨2, 24, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4805 ∧
    (⟨4, 42, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4805 ∧
    (⟨1, 48, 50⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 24, 65⟩ ∧
    (⟨1, 48, 50⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 42, 55⟩ ∧
    (⟨2, 24, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 42, 55⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4809 :
    (⟨1, 38, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4809 ∧
    (⟨2, 31, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4809 ∧
    (⟨4, 13, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4809 ∧
    (⟨1, 38, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 31, 62⟩ ∧
    (⟨1, 38, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 13, 68⟩ ∧
    (⟨2, 31, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 13, 68⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4813 :
    (⟨3, 48, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4813 ∧
    (⟨4, 6, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4813 ∧
    (⟨4, 21, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4813 ∧
    (⟨3, 48, 50⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 6, 69⟩ ∧
    (⟨3, 48, 50⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 21, 66⟩ ∧
    (⟨4, 6, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 21, 66⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4817 :
    (⟨2, 18, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4817 ∧
    (⟨3, 38, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4817 ∧
    (⟨4, 24, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4817 ∧
    (⟨2, 18, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 38, 58⟩ ∧
    (⟨2, 18, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 24, 65⟩ ∧
    (⟨3, 38, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 24, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4821 :
    (⟨1, 14, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4821 ∧
    (⟨1, 46, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4821 ∧
    (⟨2, 41, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4821 ∧
    (⟨1, 14, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 46, 52⟩ ∧
    (⟨1, 14, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 41, 56⟩ ∧
    (⟨1, 46, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 41, 56⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4825 :
    (⟨6, 42, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4825 ∧
    (⟨9, 30, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4825 ∧
    (⟨21, 28, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4825 ∧
    (⟨6, 42, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 30, 62⟩ ∧
    (⟨6, 42, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 28, 60⟩ ∧
    (⟨9, 30, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 28, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4829 :
    (⟨2, 8, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4829 ∧
    (⟨2, 27, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4829 ∧
    (⟨2, 35, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4829 ∧
    (⟨2, 8, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 27, 64⟩ ∧
    (⟨2, 8, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 35, 60⟩ ∧
    (⟨2, 27, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 35, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4833 :
    (⟨4, 41, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4833 ∧
    (⟨5, 38, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4833 ∧
    (⟨10, 37, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4833 ∧
    (⟨4, 41, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 38, 58⟩ ∧
    (⟨4, 41, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 37, 58⟩ ∧
    (⟨5, 38, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 37, 58⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4837 :
    (⟨6, 24, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4837 ∧
    (⟨9, 20, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4837 ∧
    (⟨9, 34, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4837 ∧
    (⟨6, 24, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 20, 66⟩ ∧
    (⟨6, 24, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 34, 60⟩ ∧
    (⟨9, 20, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 34, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4841 :
    (⟨1, 22, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4841 ∧
    (⟨4, 8, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4841 ∧
    (⟨4, 27, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4841 ∧
    (⟨1, 22, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 8, 69⟩ ∧
    (⟨1, 22, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 27, 64⟩ ∧
    (⟨4, 8, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 27, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4845 :
    (⟨5, 14, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4845 ∧
    (⟨5, 46, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4845 ∧
    (⟨10, 11, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4845 ∧
    (⟨5, 14, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 46, 52⟩ ∧
    (⟨5, 14, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 11, 68⟩ ∧
    (⟨5, 46, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 11, 68⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4849 :
    (⟨3, 22, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4849 ∧
    (⟨6, 18, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4849 ∧
    (⟨9, 12, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4849 ∧
    (⟨3, 22, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 18, 67⟩ ∧
    (⟨3, 22, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 12, 68⟩ ∧
    (⟨6, 18, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 12, 68⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4853 :
    (⟨1, 44, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4853 ∧
    (⟨2, 15, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4853 ∧
    (⟨2, 40, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4853 ∧
    (⟨1, 44, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 15, 68⟩ ∧
    (⟨1, 44, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 40, 57⟩ ∧
    (⟨2, 15, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 40, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4857 :
    (⟨7, 38, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4857 ∧
    (⟨8, 13, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4857 ∧
    (⟨11, 40, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4857 ∧
    (⟨7, 38, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 13, 68⟩ ∧
    (⟨7, 38, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 40, 56⟩ ∧
    (⟨8, 13, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 40, 56⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4861 :
    (⟨3, 44, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4861 ∧
    (⟨6, 8, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4861 ∧
    (⟨6, 27, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4861 ∧
    (⟨3, 44, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 8, 69⟩ ∧
    (⟨3, 44, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 27, 64⟩ ∧
    (⟨6, 8, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 27, 64⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4865 :
    (⟨2, 10, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4865 ∧
    (⟨4, 15, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4865 ∧
    (⟨4, 40, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4865 ∧
    (⟨2, 10, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 15, 68⟩ ∧
    (⟨2, 10, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 40, 57⟩ ∧
    (⟨4, 15, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 40, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4869 :
    (⟨1, 32, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4869 ∧
    (⟨7, 14, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4869 ∧
    (⟨7, 46, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4869 ∧
    (⟨1, 32, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 14, 68⟩ ∧
    (⟨1, 32, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 46, 52⟩ ∧
    (⟨7, 14, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 46, 52⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4873 :
    (⟨2, 30, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4873 ∧
    (⟨12, 45, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4873 ∧
    (⟨18, 18, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4873 ∧
    (⟨2, 30, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 45, 52⟩ ∧
    (⟨2, 30, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 18, 65⟩ ∧
    (⟨12, 45, 52⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 18, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4877 :
    (⟨3, 32, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4877 ∧
    (⟨4, 10, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4877 ∧
    (⟨5, 44, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4877 ∧
    (⟨3, 32, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 10, 69⟩ ∧
    (⟨3, 32, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 44, 54⟩ ∧
    (⟨4, 10, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 44, 54⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4881 :
    (⟨1, 16, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4881 ∧
    (⟨1, 28, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4881 ∧
    (⟨2, 34, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4881 ∧
    (⟨1, 16, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 28, 64⟩ ∧
    (⟨1, 16, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 34, 61⟩ ∧
    (⟨1, 28, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 34, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4885 :
    (⟨4, 30, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4885 ∧
    (⟨6, 15, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4885 ∧
    (⟨6, 40, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4885 ∧
    (⟨4, 30, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 15, 68⟩ ∧
    (⟨4, 30, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 40, 57⟩ ∧
    (⟨6, 15, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 40, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4889 :
    (⟨2, 23, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4889 ∧
    (⟨2, 39, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4889 ∧
    (⟨3, 16, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4889 ∧
    (⟨2, 23, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 39, 58⟩ ∧
    (⟨2, 23, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 16, 68⟩ ∧
    (⟨2, 39, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 16, 68⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4893 :
    (⟨2, 20, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4893 ∧
    (⟨4, 34, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4893 ∧
    (⟨5, 32, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4893 ∧
    (⟨2, 20, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 34, 61⟩ ∧
    (⟨2, 20, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 32, 62⟩ ∧
    (⟨4, 34, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 32, 62⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4897 :
    (⟨1, 36, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4897 ∧
    (⟨6, 10, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4897 ∧
    (⟨10, 21, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4897 ∧
    (⟨1, 36, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 10, 69⟩ ∧
    (⟨1, 36, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 21, 66⟩ ∧
    (⟨6, 10, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 21, 66⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4901 :
    (⟨1, 42, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4901 ∧
    (⟨4, 23, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4901 ∧
    (⟨4, 39, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4901 ∧
    (⟨1, 42, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 23, 66⟩ ∧
    (⟨1, 42, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 39, 58⟩ ∧
    (⟨4, 23, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 39, 58⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4905 :
    (⟨1, 2, 70⟩ : ℕ × ℕ × ℕ) ∈ reps 4905 ∧
    (⟨2, 26, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4905 ∧
    (⟨2, 49, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4905 ∧
    (⟨1, 2, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 26, 65⟩ ∧
    (⟨1, 2, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 49, 50⟩ ∧
    (⟨2, 26, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 49, 50⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4909 :
    (⟨2, 12, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4909 ∧
    (⟨2, 48, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4909 ∧
    (⟨3, 42, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4909 ∧
    (⟨2, 12, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 48, 51⟩ ∧
    (⟨2, 12, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 42, 56⟩ ∧
    (⟨2, 48, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 42, 56⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4913 :
    (⟨2, 3, 70⟩ : ℕ × ℕ × ℕ) ∈ reps 4913 ∧
    (⟨6, 34, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4913 ∧
    (⟨8, 15, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4913 ∧
    (⟨2, 3, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 34, 61⟩ ∧
    (⟨2, 3, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 15, 68⟩ ∧
    (⟨6, 34, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 15, 68⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4917 :
    (⟨1, 4, 70⟩ : ℕ × ℕ × ℕ) ∈ reps 4917 ∧
    (⟨2, 17, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4917 ∧
    (⟨2, 47, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4917 ∧
    (⟨1, 4, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 17, 68⟩ ∧
    (⟨1, 4, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 47, 52⟩ ∧
    (⟨2, 17, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 47, 52⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4921 :
    (⟨4, 12, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4921 ∧
    (⟨4, 48, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4921 ∧
    (⟨5, 36, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4921 ∧
    (⟨4, 12, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 48, 51⟩ ∧
    (⟨4, 12, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 36, 60⟩ ∧
    (⟨4, 48, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 36, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4925 :
    (⟨3, 4, 70⟩ : ℕ × ℕ × ℕ) ∈ reps 4925 ∧
    (⟨5, 42, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4925 ∧
    (⟨6, 20, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4925 ∧
    (⟨3, 4, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 42, 56⟩ ∧
    (⟨3, 4, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 20, 67⟩ ∧
    (⟨5, 42, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 20, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4929 :
    (⟨2, 5, 70⟩ : ℕ × ℕ × ℕ) ∈ reps 4929 ∧
    (⟨2, 38, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4929 ∧
    (⟨2, 46, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4929 ∧
    (⟨2, 5, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 38, 59⟩ ∧
    (⟨2, 5, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 46, 53⟩ ∧
    (⟨2, 38, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 46, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4933 :
    (⟨1, 24, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4933 ∧
    (⟨8, 30, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4933 ∧
    (⟨9, 44, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4933 ∧
    (⟨1, 24, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 30, 63⟩ ∧
    (⟨1, 24, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 44, 54⟩ ∧
    (⟨8, 30, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 44, 54⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4937 :
    (⟨1, 6, 70⟩ : ℕ × ℕ × ℕ) ∈ reps 4937 ∧
    (⟨2, 33, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4937 ∧
    (⟨6, 26, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4937 ∧
    (⟨1, 6, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 33, 62⟩ ∧
    (⟨1, 6, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 26, 65⟩ ∧
    (⟨2, 33, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 26, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4941 :
    (⟨2, 29, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4941 ∧
    (⟨4, 5, 70⟩ : ℕ × ℕ × ℕ) ∈ reps 4941 ∧
    (⟨4, 38, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4941 ∧
    (⟨2, 29, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 5, 70⟩ ∧
    (⟨2, 29, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 38, 59⟩ ∧
    (⟨4, 5, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 38, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4945 :
    (⟨2, 45, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4945 ∧
    (⟨3, 6, 70⟩ : ℕ × ℕ × ℕ) ∈ reps 4945 ∧
    (⟨7, 36, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4945 ∧
    (⟨2, 45, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 6, 70⟩ ∧
    (⟨2, 45, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 36, 60⟩ ∧
    (⟨3, 6, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 36, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4949 :
    (⟨1, 18, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4949 ∧
    (⟨4, 33, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4949 ∧
    (⟨6, 17, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4949 ∧
    (⟨1, 18, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 33, 62⟩ ∧
    (⟨1, 18, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 17, 68⟩ ∧
    (⟨4, 33, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 17, 68⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4953 :
    (⟨2, 7, 70⟩ : ℕ × ℕ × ℕ) ∈ reps 4953 ∧
    (⟨4, 29, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4953 ∧
    (⟨8, 20, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4953 ∧
    (⟨2, 7, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 29, 64⟩ ∧
    (⟨2, 7, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 20, 67⟩ ∧
    (⟨4, 29, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 20, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4957 :
    (⟨3, 18, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4957 ∧
    (⟨4, 45, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4957 ∧
    (⟨5, 24, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4957 ∧
    (⟨3, 18, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 45, 54⟩ ∧
    (⟨3, 18, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 24, 66⟩ ∧
    (⟨4, 45, 54⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 24, 66⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4961 :
    (⟨2, 14, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4961 ∧
    (⟨5, 6, 70⟩ : ℕ × ℕ × ℕ) ∈ reps 4961 ∧
    (⟨6, 38, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4961 ∧
    (⟨2, 14, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 6, 70⟩ ∧
    (⟨2, 14, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 38, 59⟩ ∧
    (⟨5, 6, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 38, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4965 :
    (⟨1, 8, 70⟩ : ℕ × ℕ × ℕ) ∈ reps 4965 ∧
    (⟨1, 40, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4965 ∧
    (⟨2, 44, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4965 ∧
    (⟨1, 8, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 40, 58⟩ ∧
    (⟨1, 8, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 44, 55⟩ ∧
    (⟨1, 40, 58⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 44, 55⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4969 :
    (⟨6, 33, 62⟩ : ℕ × ℕ × ℕ) ∈ reps 4969 ∧
    (⟨8, 12, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4969 ∧
    (⟨8, 48, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4969 ∧
    (⟨6, 33, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 12, 69⟩ ∧
    (⟨6, 33, 62⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 48, 51⟩ ∧
    (⟨8, 12, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 48, 51⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4973 :
    (⟨2, 37, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4973 ∧
    (⟨3, 8, 70⟩ : ℕ × ℕ × ℕ) ∈ reps 4973 ∧
    (⟨3, 40, 58⟩ : ℕ × ℕ × ℕ) ∈ reps 4973 ∧
    (⟨2, 37, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 8, 70⟩ ∧
    (⟨2, 37, 60⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 40, 58⟩ ∧
    (⟨3, 8, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 40, 58⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4977 :
    (⟨2, 22, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4977 ∧
    (⟨4, 44, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4977 ∧
    (⟨8, 17, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4977 ∧
    (⟨2, 22, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 44, 55⟩ ∧
    (⟨2, 22, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 17, 68⟩ ∧
    (⟨4, 44, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 17, 68⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4981 :
    (⟨7, 24, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4981 ∧
    (⟨9, 42, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4981 ∧
    (⟨15, 20, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4981 ∧
    (⟨7, 24, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 42, 56⟩ ∧
    (⟨7, 24, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 20, 66⟩ ∧
    (⟨9, 42, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 20, 66⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4985 :
    (⟨2, 9, 70⟩ : ℕ × ℕ × ℕ) ∈ reps 4985 ∧
    (⟨2, 25, 66⟩ : ℕ × ℕ × ℕ) ∈ reps 4985 ∧
    (⟨4, 37, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4985 ∧
    (⟨2, 9, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 25, 66⟩ ∧
    (⟨2, 9, 70⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 37, 60⟩ ∧
    (⟨2, 25, 66⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 37, 60⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4989 :
    (⟨2, 19, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4989 ∧
    (⟨2, 43, 56⟩ : ℕ × ℕ × ℕ) ∈ reps 4989 ∧
    (⟨4, 22, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4989 ∧
    (⟨2, 19, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 43, 56⟩ ∧
    (⟨2, 19, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 22, 67⟩ ∧
    (⟨2, 43, 56⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 22, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4993 :
    (⟨6, 14, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4993 ∧
    (⟨12, 15, 68⟩ : ℕ × ℕ × ℕ) ∈ reps 4993 ∧
    (⟨12, 40, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4993 ∧
    (⟨6, 14, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 15, 68⟩ ∧
    (⟨6, 14, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 40, 57⟩ ∧
    (⟨12, 15, 68⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 40, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4997 :
    (⟨1, 30, 64⟩ : ℕ × ℕ × ℕ) ∈ reps 4997 ∧
    (⟨2, 32, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4997 ∧
    (⟨4, 9, 70⟩ : ℕ × ℕ × ℕ) ∈ reps 4997 ∧
    (⟨1, 30, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 32, 63⟩ ∧
    (⟨1, 30, 64⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 9, 70⟩ ∧
    (⟨2, 32, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 9, 70⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide

private theorem not_term_block_1000_1019 (k : ℕ) (hlo : 1000 ≤ k) (hhi : k ≤ 1019) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4001
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4005
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4009
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4013
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4017
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4021
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4025
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4029
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4033
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4037
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4041
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4045
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4049
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4053
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4057
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4061
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4065
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4069
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4073
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4077
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_1020_1039 (k : ℕ) (hlo : 1020 ≤ k) (hhi : k ≤ 1039) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4081
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4085
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4089
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4093
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4097
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4101
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4105
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4109
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4113
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4117
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4121
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4125
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4129
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4133
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4137
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4141
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4145
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4149
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4153
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4157
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_1040_1059 (k : ℕ) (hlo : 1040 ≤ k) (hhi : k ≤ 1059) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4161
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4165
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4169
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4173
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4177
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4181
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4185
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4189
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4193
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4197
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4201
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4205
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4209
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4213
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4217
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4221
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4225
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4229
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4233
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4237
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_1060_1079 (k : ℕ) (hlo : 1060 ≤ k) (hhi : k ≤ 1079) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4241
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4245
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4249
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4253
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4257
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4261
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4265
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4269
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4273
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4277
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4281
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4285
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4289
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4293
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4297
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4301
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4305
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4309
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4313
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4317
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_1080_1099 (k : ℕ) (hlo : 1080 ≤ k) (hhi : k ≤ 1099) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4321
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4325
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4329
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4333
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4337
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4341
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4345
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4349
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4353
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4357
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4361
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4365
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4369
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4373
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4377
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4381
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4385
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4389
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4393
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4397
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_1100_1119 (k : ℕ) (hlo : 1100 ≤ k) (hhi : k ≤ 1119) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4401
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4405
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4409
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4413
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4417
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4421
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4425
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4429
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4433
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4437
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4441
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4445
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4449
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4453
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4457
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4461
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4465
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4469
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4473
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4477
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_1120_1139 (k : ℕ) (hlo : 1120 ≤ k) (hhi : k ≤ 1139) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4481
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4485
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4489
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4493
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4497
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4501
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4505
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4509
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4513
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4517
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4521
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4525
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4529
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4533
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4537
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4541
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4545
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4549
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4553
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4557
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_1140_1159 (k : ℕ) (hlo : 1140 ≤ k) (hhi : k ≤ 1159) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4561
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4565
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4569
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4573
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4577
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4581
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4585
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4589
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4593
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4597
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4601
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4605
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4609
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4613
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4617
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4621
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4625
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4629
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4633
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4637
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_1160_1179 (k : ℕ) (hlo : 1160 ≤ k) (hhi : k ≤ 1179) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4641
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4645
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4649
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4653
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4657
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4661
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4665
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4669
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4673
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4677
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4681
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4685
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4689
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4693
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4697
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4701
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4705
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4709
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4713
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4717
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_1180_1199 (k : ℕ) (hlo : 1180 ≤ k) (hhi : k ≤ 1199) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4721
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4725
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4729
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4733
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4737
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4741
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4745
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4749
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4753
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4757
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4761
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4765
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4769
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4773
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4777
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4781
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4785
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4789
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4793
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4797
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_1200_1219 (k : ℕ) (hlo : 1200 ≤ k) (hhi : k ≤ 1219) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4801
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4805
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4809
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4813
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4817
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4821
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4825
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4829
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4833
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4837
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4841
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4845
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4849
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4853
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4857
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4861
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4865
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4869
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4873
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4877
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_1220_1239 (k : ℕ) (hlo : 1220 ≤ k) (hhi : k ≤ 1239) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4881
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4885
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4889
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4893
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4897
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4901
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4905
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4909
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4913
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4917
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4921
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4925
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4929
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4933
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4937
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4941
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4945
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4949
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4953
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4957
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_1240_1249 (k : ℕ) (hlo : 1240 ≤ k) (hhi : k ≤ 1249) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4961
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4965
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4969
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4973
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4977
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4981
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4985
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4989
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4993
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4997
    exact not_term_of_three ht hu hv htu htv huv

private theorem not_term_of_range {n : ℕ} (hn : 4000 < n) (hN : n ≤ 5000) (hr : n % 4 = 1) :
    ¬ IsTerm n := by
  have heq : n = 4 * (n / 4) + 1 := by omega
  have hlo : 1000 ≤ n / 4 := by omega
  have hhi : n / 4 ≤ 1249 := by omega
  generalize hq : n / 4 = k
  have heqk : n = 4 * k + 1 := by omega
  have hlok : 1000 ≤ k := by omega
  have hhik : k ≤ 1249 := by omega
  subst n
  rcases Nat.lt_or_ge k 1020 with hcut1020 | hcut1020
  · exact not_term_block_1000_1019 k hlok (Nat.lt_succ_iff.mp hcut1020)
  rcases Nat.lt_or_ge k 1040 with hcut1040 | hcut1040
  · exact not_term_block_1020_1039 k hcut1020 (Nat.lt_succ_iff.mp hcut1040)
  rcases Nat.lt_or_ge k 1060 with hcut1060 | hcut1060
  · exact not_term_block_1040_1059 k hcut1040 (Nat.lt_succ_iff.mp hcut1060)
  rcases Nat.lt_or_ge k 1080 with hcut1080 | hcut1080
  · exact not_term_block_1060_1079 k hcut1060 (Nat.lt_succ_iff.mp hcut1080)
  rcases Nat.lt_or_ge k 1100 with hcut1100 | hcut1100
  · exact not_term_block_1080_1099 k hcut1080 (Nat.lt_succ_iff.mp hcut1100)
  rcases Nat.lt_or_ge k 1120 with hcut1120 | hcut1120
  · exact not_term_block_1100_1119 k hcut1100 (Nat.lt_succ_iff.mp hcut1120)
  rcases Nat.lt_or_ge k 1140 with hcut1140 | hcut1140
  · exact not_term_block_1120_1139 k hcut1120 (Nat.lt_succ_iff.mp hcut1140)
  rcases Nat.lt_or_ge k 1160 with hcut1160 | hcut1160
  · exact not_term_block_1140_1159 k hcut1140 (Nat.lt_succ_iff.mp hcut1160)
  rcases Nat.lt_or_ge k 1180 with hcut1180 | hcut1180
  · exact not_term_block_1160_1179 k hcut1160 (Nat.lt_succ_iff.mp hcut1180)
  rcases Nat.lt_or_ge k 1200 with hcut1200 | hcut1200
  · exact not_term_block_1180_1199 k hcut1180 (Nat.lt_succ_iff.mp hcut1200)
  rcases Nat.lt_or_ge k 1220 with hcut1220 | hcut1220
  · exact not_term_block_1200_1219 k hcut1200 (Nat.lt_succ_iff.mp hcut1220)
  rcases Nat.lt_or_ge k 1240 with hcut1240 | hcut1240
  · exact not_term_block_1220_1239 k hcut1220 (Nat.lt_succ_iff.mp hcut1240)
  exact not_term_block_1240_1249 k hcut1240 hhik

/-- No term in (4000, 5000] is congruent to 1 (mod 4). -/
def H1 : Prop := ∀ n : ℕ, 4000 < n → n ≤ 5000 → n % 4 = 1 → ¬ IsTerm n

/-- No term greater than 5000 is congruent to 1 (mod 4). -/
def H2 : Prop := ∀ n : ℕ, 5000 < n → n % 4 = 1 → ¬ IsTerm n

theorem H1_holds : H1 := by
  intro n hn hN hr
  exact not_term_of_range hn hN hr

theorem main : H1 → H2 → OMA.R_oeis_a223733_R1_H3_R1.H2 := by
  intro h1 h2 n hn hr
  rcases le_or_gt n 5000 with hN | hN
  · exact h1 n hn hN hr
  · exact h2 n hN hr

end OMA.R_oeis_a223733_R1_H3_R1_H2_R1
