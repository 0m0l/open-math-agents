import OMAReductions.R_oeis_a223733_R1_H3_R1
import Mathlib

/-
  Every n with 4000 < n ≤ 5500 and n ≡ 3 (mod 8) has at least three
  representations as a sum of three nonzero coprime squares, exhibited
  explicitly, so none of these n is a term (a term has exactly two).
  The leftover is the same claim for n > 5500 congruent to 3 (mod 8).
-/

namespace OMA.R_oeis_a223733_R1_H3_R1_H1_R1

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

private theorem three_reps_4003 :
    (⟨3, 5, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4003 ∧
    (⟨5, 27, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4003 ∧
    (⟨9, 21, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4003 ∧
    (⟨3, 5, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 27, 57⟩ ∧
    (⟨3, 5, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 21, 59⟩ ∧
    (⟨5, 27, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 21, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4011 :
    (⟨1, 17, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4011 ∧
    (⟨1, 23, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4011 ∧
    (⟨5, 31, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4011 ∧
    (⟨1, 17, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 23, 59⟩ ∧
    (⟨1, 17, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 31, 55⟩ ∧
    (⟨1, 23, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 31, 55⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4019 :
    (⟨1, 7, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4019 ∧
    (⟨3, 17, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4019 ∧
    (⟨3, 23, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4019 ∧
    (⟨1, 7, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 17, 61⟩ ∧
    (⟨1, 7, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 23, 59⟩ ∧
    (⟨3, 17, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 23, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4027 :
    (⟨3, 7, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4027 ∧
    (⟨7, 27, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4027 ∧
    (⟨9, 15, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4027 ∧
    (⟨3, 7, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 27, 57⟩ ∧
    (⟨3, 7, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 15, 61⟩ ∧
    (⟨7, 27, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 15, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4035 :
    (⟨1, 35, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4035 ∧
    (⟨5, 17, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4035 ∧
    (⟨5, 23, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4035 ∧
    (⟨1, 35, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 17, 61⟩ ∧
    (⟨1, 35, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 23, 59⟩ ∧
    (⟨5, 17, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 23, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4043 :
    (⟨3, 35, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4043 ∧
    (⟨5, 7, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4043 ∧
    (⟨11, 21, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4043 ∧
    (⟨3, 35, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 7, 63⟩ ∧
    (⟨3, 35, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 21, 59⟩ ∧
    (⟨5, 7, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 21, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4051 :
    (⟨1, 9, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4051 ∧
    (⟨1, 45, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4051 ∧
    (⟨9, 37, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4051 ∧
    (⟨1, 9, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 45, 45⟩ ∧
    (⟨1, 9, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 37, 51⟩ ∧
    (⟨1, 45, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 37, 51⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4059 :
    (⟨1, 43, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4059 ∧
    (⟨5, 35, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4059 ∧
    (⟨7, 17, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4059 ∧
    (⟨1, 43, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 35, 53⟩ ∧
    (⟨1, 43, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 17, 61⟩ ∧
    (⟨5, 35, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 17, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4067 :
    (⟨3, 43, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4067 ∧
    (⟨9, 31, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4067 ∧
    (⟨11, 15, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4067 ∧
    (⟨3, 43, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 31, 55⟩ ∧
    (⟨3, 43, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 15, 61⟩ ∧
    (⟨9, 31, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 15, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4075 :
    (⟨5, 9, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4075 ∧
    (⟨23, 39, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4075 ∧
    (⟨31, 33, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4075 ∧
    (⟨5, 9, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 39, 45⟩ ∧
    (⟨5, 9, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨31, 33, 45⟩ ∧
    (⟨23, 39, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨31, 33, 45⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4083 :
    (⟨1, 19, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4083 ∧
    (⟨1, 41, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4083 ∧
    (⟨5, 43, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4083 ∧
    (⟨1, 19, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 41, 49⟩ ∧
    (⟨1, 19, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 43, 47⟩ ∧
    (⟨1, 41, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 43, 47⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4091 :
    (⟨1, 11, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4091 ∧
    (⟨1, 29, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4091 ∧
    (⟨3, 19, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4091 ∧
    (⟨1, 11, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 29, 57⟩ ∧
    (⟨1, 11, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 19, 61⟩ ∧
    (⟨1, 29, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 19, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4099 :
    (⟨3, 11, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4099 ∧
    (⟨3, 29, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4099 ∧
    (⟨7, 9, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4099 ∧
    (⟨3, 11, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 29, 57⟩ ∧
    (⟨3, 11, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 9, 63⟩ ∧
    (⟨3, 29, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 9, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4107 :
    (⟨1, 25, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4107 ∧
    (⟨5, 19, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4107 ∧
    (⟨5, 41, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4107 ∧
    (⟨1, 25, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 19, 61⟩ ∧
    (⟨1, 25, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 41, 49⟩ ∧
    (⟨5, 19, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 41, 49⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4115 :
    (⟨1, 33, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4115 ∧
    (⟨3, 25, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4115 ∧
    (⟨5, 11, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4115 ∧
    (⟨1, 33, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 25, 59⟩ ∧
    (⟨1, 33, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 11, 63⟩ ∧
    (⟨3, 25, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 11, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4123 :
    (⟨1, 39, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4123 ∧
    (⟨3, 33, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4123 ∧
    (⟨15, 33, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4123 ∧
    (⟨1, 39, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 33, 55⟩ ∧
    (⟨1, 39, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 33, 53⟩ ∧
    (⟨3, 33, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 33, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4131 :
    (⟨5, 25, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4131 ∧
    (⟨7, 19, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4131 ∧
    (⟨7, 41, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4131 ∧
    (⟨5, 25, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 19, 61⟩ ∧
    (⟨5, 25, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 41, 49⟩ ∧
    (⟨7, 19, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 41, 49⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4139 :
    (⟨1, 13, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4139 ∧
    (⟨5, 33, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4139 ∧
    (⟨7, 11, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4139 ∧
    (⟨1, 13, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 33, 55⟩ ∧
    (⟨1, 13, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 11, 63⟩ ∧
    (⟨5, 33, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 11, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4147 :
    (⟨3, 13, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4147 ∧
    (⟨5, 39, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4147 ∧
    (⟨13, 27, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4147 ∧
    (⟨3, 13, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 39, 51⟩ ∧
    (⟨3, 13, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 27, 57⟩ ∧
    (⟨5, 39, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 27, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4155 :
    (⟨7, 25, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4155 ∧
    (⟨11, 35, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4155 ∧
    (⟨13, 31, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4155 ∧
    (⟨7, 25, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 35, 53⟩ ∧
    (⟨7, 25, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 31, 55⟩ ∧
    (⟨11, 35, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 31, 55⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4163 :
    (⟨1, 21, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4163 ∧
    (⟨5, 13, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4163 ∧
    (⟨7, 33, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4163 ∧
    (⟨1, 21, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 13, 63⟩ ∧
    (⟨1, 21, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 33, 55⟩ ∧
    (⟨5, 13, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 33, 55⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4171 :
    (⟨3, 21, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4171 ∧
    (⟨7, 39, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4171 ∧
    (⟨9, 11, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4171 ∧
    (⟨3, 21, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 39, 51⟩ ∧
    (⟨3, 21, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 11, 63⟩ ∧
    (⟨7, 39, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 11, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4179 :
    (⟨1, 37, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4179 ∧
    (⟨11, 43, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4179 ∧
    (⟨13, 17, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4179 ∧
    (⟨1, 37, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 43, 47⟩ ∧
    (⟨1, 37, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 17, 61⟩ ∧
    (⟨11, 43, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 17, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4187 :
    (⟨3, 37, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4187 ∧
    (⟨5, 21, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4187 ∧
    (⟨7, 13, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4187 ∧
    (⟨3, 37, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 21, 61⟩ ∧
    (⟨3, 37, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 13, 63⟩ ∧
    (⟨5, 21, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 13, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4195 :
    (⟨1, 15, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4195 ∧
    (⟨9, 33, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4195 ∧
    (⟨15, 37, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4195 ∧
    (⟨1, 15, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 33, 55⟩ ∧
    (⟨1, 15, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 37, 51⟩ ∧
    (⟨9, 33, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 37, 51⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4203 :
    (⟨5, 37, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4203 ∧
    (⟨11, 19, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4203 ∧
    (⟨11, 41, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4203 ∧
    (⟨5, 37, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 19, 61⟩ ∧
    (⟨5, 37, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 41, 49⟩ ∧
    (⟨11, 19, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 41, 49⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4211 :
    (⟨1, 27, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4211 ∧
    (⟨1, 31, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4211 ∧
    (⟨7, 21, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4211 ∧
    (⟨1, 27, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 31, 57⟩ ∧
    (⟨1, 27, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 21, 61⟩ ∧
    (⟨1, 31, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 21, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4219 :
    (⟨3, 27, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4219 ∧
    (⟨3, 31, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4219 ∧
    (⟨5, 15, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4219 ∧
    (⟨3, 27, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 31, 57⟩ ∧
    (⟨3, 27, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 15, 63⟩ ∧
    (⟨3, 31, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 15, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4227 :
    (⟨1, 1, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4227 ∧
    (⟨7, 37, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4227 ∧
    (⟨11, 25, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4227 ∧
    (⟨1, 1, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 37, 53⟩ ∧
    (⟨1, 1, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 25, 59⟩ ∧
    (⟨7, 37, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 25, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4235 :
    (⟨1, 3, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4235 ∧
    (⟨1, 45, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4235 ∧
    (⟨5, 27, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4235 ∧
    (⟨1, 3, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 45, 47⟩ ∧
    (⟨1, 3, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 27, 59⟩ ∧
    (⟨1, 45, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 27, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4243 :
    (⟨3, 3, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4243 ∧
    (⟨3, 45, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4243 ∧
    (⟨7, 15, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4243 ∧
    (⟨3, 3, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 45, 47⟩ ∧
    (⟨3, 3, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 15, 63⟩ ∧
    (⟨3, 45, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 15, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4251 :
    (⟨1, 5, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4251 ∧
    (⟨1, 23, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4251 ∧
    (⟨1, 35, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4251 ∧
    (⟨1, 5, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 23, 61⟩ ∧
    (⟨1, 5, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 35, 55⟩ ∧
    (⟨1, 23, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 35, 55⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4259 :
    (⟨1, 17, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4259 ∧
    (⟨3, 5, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4259 ∧
    (⟨3, 23, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4259 ∧
    (⟨1, 17, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 5, 65⟩ ∧
    (⟨1, 17, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 23, 61⟩ ∧
    (⟨3, 5, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 23, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4267 :
    (⟨3, 17, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4267 ∧
    (⟨17, 27, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4267 ∧
    (⟨21, 35, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4267 ∧
    (⟨3, 17, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 27, 57⟩ ∧
    (⟨3, 17, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 35, 51⟩ ∧
    (⟨17, 27, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 35, 51⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4275 :
    (⟨1, 7, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4275 ∧
    (⟨5, 23, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4275 ∧
    (⟨5, 43, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4275 ∧
    (⟨1, 7, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 23, 61⟩ ∧
    (⟨1, 7, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 43, 49⟩ ∧
    (⟨5, 23, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 43, 49⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4283 :
    (⟨1, 41, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4283 ∧
    (⟨3, 7, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4283 ∧
    (⟨5, 17, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4283 ∧
    (⟨1, 41, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 7, 65⟩ ∧
    (⟨1, 41, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 17, 63⟩ ∧
    (⟨3, 7, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 17, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4291 :
    (⟨3, 41, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4291 ∧
    (⟨9, 27, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4291 ∧
    (⟨9, 31, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4291 ∧
    (⟨3, 41, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 27, 59⟩ ∧
    (⟨3, 41, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 31, 57⟩ ∧
    (⟨9, 27, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 31, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4299 :
    (⟨5, 7, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4299 ∧
    (⟨7, 23, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4299 ∧
    (⟨7, 35, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4299 ∧
    (⟨5, 7, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 23, 61⟩ ∧
    (⟨5, 7, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 35, 55⟩ ∧
    (⟨7, 23, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 35, 55⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4307 :
    (⟨1, 9, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4307 ∧
    (⟨5, 41, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4307 ∧
    (⟨7, 17, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4307 ∧
    (⟨1, 9, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 41, 51⟩ ∧
    (⟨1, 9, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 17, 63⟩ ∧
    (⟨5, 41, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 17, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4315 :
    (⟨3, 9, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4315 ∧
    (⟨9, 45, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4315 ∧
    (⟨11, 15, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4315 ∧
    (⟨3, 9, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 45, 47⟩ ∧
    (⟨3, 9, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 15, 63⟩ ∧
    (⟨9, 45, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 15, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4323 :
    (⟨1, 29, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4323 ∧
    (⟨7, 7, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4323 ∧
    (⟨17, 35, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4323 ∧
    (⟨1, 29, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 7, 65⟩ ∧
    (⟨1, 29, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 35, 53⟩ ∧
    (⟨7, 7, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 35, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4331 :
    (⟨1, 19, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4331 ∧
    (⟨1, 39, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4331 ∧
    (⟨3, 29, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4331 ∧
    (⟨1, 19, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 39, 53⟩ ∧
    (⟨1, 19, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 29, 59⟩ ∧
    (⟨1, 39, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 29, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4339 :
    (⟨1, 33, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4339 ∧
    (⟨3, 19, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4339 ∧
    (⟨3, 39, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4339 ∧
    (⟨1, 33, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 19, 63⟩ ∧
    (⟨1, 33, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 39, 53⟩ ∧
    (⟨3, 19, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 39, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4347 :
    (⟨1, 11, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4347 ∧
    (⟨1, 25, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4347 ∧
    (⟨5, 29, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4347 ∧
    (⟨1, 11, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 25, 61⟩ ∧
    (⟨1, 11, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 29, 59⟩ ∧
    (⟨1, 25, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 29, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4355 :
    (⟨3, 11, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4355 ∧
    (⟨3, 25, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4355 ∧
    (⟨5, 19, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4355 ∧
    (⟨3, 11, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 25, 61⟩ ∧
    (⟨3, 11, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 19, 63⟩ ∧
    (⟨3, 25, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 19, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4363 :
    (⟨5, 33, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4363 ∧
    (⟨9, 41, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4363 ∧
    (⟨13, 15, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4363 ∧
    (⟨5, 33, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 41, 51⟩ ∧
    (⟨5, 33, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 15, 63⟩ ∧
    (⟨9, 41, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 15, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4371 :
    (⟨5, 11, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4371 ∧
    (⟨5, 25, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4371 ∧
    (⟨7, 29, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4371 ∧
    (⟨5, 11, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 25, 61⟩ ∧
    (⟨5, 11, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 29, 59⟩ ∧
    (⟨5, 25, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 29, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4379 :
    (⟨7, 19, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4379 ∧
    (⟨7, 39, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4379 ∧
    (⟨11, 17, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4379 ∧
    (⟨7, 19, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 39, 53⟩ ∧
    (⟨7, 19, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 17, 63⟩ ∧
    (⟨7, 39, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 17, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4387 :
    (⟨7, 33, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4387 ∧
    (⟨9, 9, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4387 ∧
    (⟨15, 21, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4387 ∧
    (⟨7, 33, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 9, 65⟩ ∧
    (⟨7, 33, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 21, 61⟩ ∧
    (⟨9, 9, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 21, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4395 :
    (⟨1, 13, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4395 ∧
    (⟨1, 37, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4395 ∧
    (⟨7, 11, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4395 ∧
    (⟨1, 13, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 37, 55⟩ ∧
    (⟨1, 13, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 11, 65⟩ ∧
    (⟨1, 37, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 11, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4403 :
    (⟨3, 13, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4403 ∧
    (⟨3, 37, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4403 ∧
    (⟨9, 29, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4403 ∧
    (⟨3, 13, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 37, 55⟩ ∧
    (⟨3, 13, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 29, 59⟩ ∧
    (⟨3, 37, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 29, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4411 :
    (⟨1, 21, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4411 ∧
    (⟨9, 19, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4411 ∧
    (⟨9, 39, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4411 ∧
    (⟨1, 21, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 19, 63⟩ ∧
    (⟨1, 21, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 39, 53⟩ ∧
    (⟨9, 19, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 39, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4419 :
    (⟨1, 47, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4419 ∧
    (⟨5, 13, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4419 ∧
    (⟨5, 37, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4419 ∧
    (⟨1, 47, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 13, 65⟩ ∧
    (⟨1, 47, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 37, 55⟩ ∧
    (⟨5, 13, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 37, 55⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4427 :
    (⟨1, 45, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4427 ∧
    (⟨3, 47, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4427 ∧
    (⟨9, 11, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4427 ∧
    (⟨1, 45, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 47, 47⟩ ∧
    (⟨1, 45, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 11, 65⟩ ∧
    (⟨3, 47, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 11, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4435 :
    (⟨3, 45, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4435 ∧
    (⟨5, 21, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4435 ∧
    (⟨15, 27, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4435 ∧
    (⟨3, 45, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 21, 63⟩ ∧
    (⟨3, 45, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 27, 59⟩ ∧
    (⟨5, 21, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 27, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4443 :
    (⟨1, 31, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4443 ∧
    (⟨5, 47, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4443 ∧
    (⟨7, 13, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4443 ∧
    (⟨1, 31, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 47, 47⟩ ∧
    (⟨1, 31, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 13, 65⟩ ∧
    (⟨5, 47, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 13, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4451 :
    (⟨1, 15, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4451 ∧
    (⟨1, 27, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4451 ∧
    (⟨1, 43, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4451 ∧
    (⟨1, 15, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 27, 61⟩ ∧
    (⟨1, 15, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 43, 51⟩ ∧
    (⟨1, 27, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 43, 51⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4459 :
    (⟨3, 15, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4459 ∧
    (⟨3, 27, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4459 ∧
    (⟨3, 43, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4459 ∧
    (⟨3, 15, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 27, 61⟩ ∧
    (⟨3, 15, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 43, 51⟩ ∧
    (⟨3, 27, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 43, 51⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4467 :
    (⟨5, 31, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4467 ∧
    (⟨7, 47, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4467 ∧
    (⟨11, 11, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4467 ∧
    (⟨5, 31, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 47, 47⟩ ∧
    (⟨5, 31, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 11, 65⟩ ∧
    (⟨7, 47, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 11, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4475 :
    (⟨1, 35, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4475 ∧
    (⟨5, 27, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4475 ∧
    (⟨5, 43, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4475 ∧
    (⟨1, 35, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 27, 61⟩ ∧
    (⟨1, 35, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 43, 51⟩ ∧
    (⟨5, 27, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 43, 51⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4483 :
    (⟨3, 35, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4483 ∧
    (⟨15, 17, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4483 ∧
    (⟨19, 39, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4483 ∧
    (⟨3, 35, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 17, 63⟩ ∧
    (⟨3, 35, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 39, 51⟩ ∧
    (⟨15, 17, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 39, 51⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4491 :
    (⟨1, 1, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4491 ∧
    (⟨1, 41, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4491 ∧
    (⟨7, 31, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4491 ∧
    (⟨1, 1, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 41, 53⟩ ∧
    (⟨1, 1, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 31, 59⟩ ∧
    (⟨1, 41, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 31, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4499 :
    (⟨1, 3, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4499 ∧
    (⟨1, 23, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4499 ∧
    (⟨3, 41, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4499 ∧
    (⟨1, 3, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 23, 63⟩ ∧
    (⟨1, 3, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 41, 53⟩ ∧
    (⟨1, 23, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 41, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4507 :
    (⟨3, 3, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4507 ∧
    (⟨3, 23, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4507 ∧
    (⟨9, 45, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4507 ∧
    (⟨3, 3, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 23, 63⟩ ∧
    (⟨3, 3, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 45, 49⟩ ∧
    (⟨3, 23, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 45, 49⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4515 :
    (⟨1, 5, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4515 ∧
    (⟨1, 17, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4515 ∧
    (⟨5, 41, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4515 ∧
    (⟨1, 5, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 17, 65⟩ ∧
    (⟨1, 5, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 41, 53⟩ ∧
    (⟨1, 17, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 41, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4523 :
    (⟨3, 5, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4523 ∧
    (⟨3, 17, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4523 ∧
    (⟨5, 23, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4523 ∧
    (⟨3, 5, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 17, 65⟩ ∧
    (⟨3, 5, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 23, 63⟩ ∧
    (⟨3, 17, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 23, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4531 :
    (⟨9, 15, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4531 ∧
    (⟨9, 27, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4531 ∧
    (⟨9, 43, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4531 ∧
    (⟨9, 15, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 27, 61⟩ ∧
    (⟨9, 15, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 43, 51⟩ ∧
    (⟨9, 27, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 43, 51⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4539 :
    (⟨1, 7, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4539 ∧
    (⟨5, 5, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4539 ∧
    (⟨5, 17, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4539 ∧
    (⟨1, 7, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 5, 67⟩ ∧
    (⟨1, 7, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 17, 65⟩ ∧
    (⟨5, 5, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 17, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4547 :
    (⟨1, 39, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4547 ∧
    (⟨3, 7, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4547 ∧
    (⟨7, 23, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4547 ∧
    (⟨1, 39, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 7, 67⟩ ∧
    (⟨1, 39, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 23, 63⟩ ∧
    (⟨3, 7, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 23, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4555 :
    (⟨3, 39, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4555 ∧
    (⟨9, 35, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4555 ∧
    (⟨15, 19, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4555 ∧
    (⟨3, 39, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 35, 57⟩ ∧
    (⟨3, 39, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 19, 63⟩ ∧
    (⟨9, 35, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 19, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4563 :
    (⟨1, 29, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4563 ∧
    (⟨5, 7, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4563 ∧
    (⟨7, 17, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4563 ∧
    (⟨1, 29, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 7, 67⟩ ∧
    (⟨1, 29, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 17, 65⟩ ∧
    (⟨5, 7, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 17, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4571 :
    (⟨1, 9, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4571 ∧
    (⟨1, 33, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4571 ∧
    (⟨3, 29, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4571 ∧
    (⟨1, 9, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 33, 59⟩ ∧
    (⟨1, 9, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 29, 61⟩ ∧
    (⟨1, 33, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 29, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4579 :
    (⟨3, 9, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4579 ∧
    (⟨3, 33, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4579 ∧
    (⟨9, 23, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4579 ∧
    (⟨3, 9, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 33, 59⟩ ∧
    (⟨3, 9, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 23, 63⟩ ∧
    (⟨3, 33, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 23, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4587 :
    (⟨1, 19, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4587 ∧
    (⟨5, 29, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4587 ∧
    (⟨7, 7, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4587 ∧
    (⟨1, 19, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 29, 61⟩ ∧
    (⟨1, 19, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 7, 67⟩ ∧
    (⟨5, 29, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 7, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4595 :
    (⟨1, 25, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4595 ∧
    (⟨3, 19, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4595 ∧
    (⟨5, 9, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4595 ∧
    (⟨1, 25, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 19, 65⟩ ∧
    (⟨1, 25, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 9, 67⟩ ∧
    (⟨3, 19, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 9, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4603 :
    (⟨3, 25, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4603 ∧
    (⟨21, 21, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4603 ∧
    (⟨25, 27, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4603 ∧
    (⟨3, 25, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 21, 61⟩ ∧
    (⟨3, 25, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 27, 57⟩ ∧
    (⟨21, 21, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 27, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4611 :
    (⟨1, 11, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4611 ∧
    (⟨1, 47, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4611 ∧
    (⟨5, 19, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4611 ∧
    (⟨1, 11, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 47, 49⟩ ∧
    (⟨1, 11, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 19, 65⟩ ∧
    (⟨1, 47, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 19, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4619 :
    (⟨1, 37, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4619 ∧
    (⟨3, 11, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4619 ∧
    (⟨3, 47, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4619 ∧
    (⟨1, 37, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 11, 67⟩ ∧
    (⟨1, 37, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 47, 49⟩ ∧
    (⟨3, 11, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 47, 49⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4627 :
    (⟨1, 45, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4627 ∧
    (⟨3, 37, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4627 ∧
    (⟨9, 39, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4627 ∧
    (⟨1, 45, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 37, 57⟩ ∧
    (⟨1, 45, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 39, 55⟩ ∧
    (⟨3, 37, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 39, 55⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4635 :
    (⟨5, 11, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4635 ∧
    (⟨5, 47, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4635 ∧
    (⟨7, 19, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4635 ∧
    (⟨5, 11, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 47, 49⟩ ∧
    (⟨5, 11, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 19, 65⟩ ∧
    (⟨5, 47, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 19, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4643 :
    (⟨5, 37, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4643 ∧
    (⟨7, 25, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4643 ∧
    (⟨9, 29, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4643 ∧
    (⟨5, 37, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 25, 63⟩ ∧
    (⟨5, 37, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 29, 61⟩ ∧
    (⟨7, 25, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 29, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4651 :
    (⟨5, 45, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4651 ∧
    (⟨9, 9, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4651 ∧
    (⟨9, 33, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4651 ∧
    (⟨5, 45, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 9, 67⟩ ∧
    (⟨5, 45, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 33, 59⟩ ∧
    (⟨9, 9, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 33, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4659 :
    (⟨1, 13, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4659 ∧
    (⟨1, 43, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4659 ∧
    (⟨7, 11, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4659 ∧
    (⟨1, 13, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 43, 53⟩ ∧
    (⟨1, 13, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 11, 67⟩ ∧
    (⟨1, 43, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 11, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4667 :
    (⟨1, 21, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4667 ∧
    (⟨3, 13, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4667 ∧
    (⟨3, 43, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4667 ∧
    (⟨1, 21, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 13, 67⟩ ∧
    (⟨1, 21, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 43, 53⟩ ∧
    (⟨3, 13, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 43, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4675 :
    (⟨3, 21, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4675 ∧
    (⟨7, 45, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4675 ∧
    (⟨9, 25, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4675 ∧
    (⟨3, 21, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 45, 51⟩ ∧
    (⟨3, 21, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 25, 63⟩ ∧
    (⟨7, 45, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 25, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4683 :
    (⟨1, 31, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4683 ∧
    (⟨5, 13, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4683 ∧
    (⟨5, 43, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4683 ∧
    (⟨1, 31, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 13, 67⟩ ∧
    (⟨1, 31, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 43, 53⟩ ∧
    (⟨5, 13, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 43, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4691 :
    (⟨3, 31, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4691 ∧
    (⟨5, 21, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4691 ∧
    (⟨9, 11, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4691 ∧
    (⟨3, 31, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 21, 65⟩ ∧
    (⟨3, 31, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 11, 67⟩ ∧
    (⟨5, 21, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 11, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4699 :
    (⟨1, 27, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4699 ∧
    (⟨9, 37, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4699 ∧
    (⟨15, 35, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4699 ∧
    (⟨1, 27, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 37, 57⟩ ∧
    (⟨1, 27, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 35, 57⟩ ∧
    (⟨9, 37, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 35, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4707 :
    (⟨1, 35, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4707 ∧
    (⟨1, 41, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4707 ∧
    (⟨5, 31, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4707 ∧
    (⟨1, 35, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 41, 55⟩ ∧
    (⟨1, 35, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 31, 61⟩ ∧
    (⟨1, 41, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 31, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4715 :
    (⟨1, 15, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4715 ∧
    (⟨3, 35, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4715 ∧
    (⟨3, 41, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4715 ∧
    (⟨1, 15, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 35, 59⟩ ∧
    (⟨1, 15, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 41, 55⟩ ∧
    (⟨3, 35, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 41, 55⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4723 :
    (⟨3, 15, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4723 ∧
    (⟨5, 27, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4723 ∧
    (⟨15, 23, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4723 ∧
    (⟨3, 15, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 27, 63⟩ ∧
    (⟨3, 15, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 23, 63⟩ ∧
    (⟨5, 27, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 23, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4731 :
    (⟨5, 35, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4731 ∧
    (⟨5, 41, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4731 ∧
    (⟨7, 31, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4731 ∧
    (⟨5, 35, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 41, 55⟩ ∧
    (⟨5, 35, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 31, 61⟩ ∧
    (⟨5, 41, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 31, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4739 :
    (⟨5, 15, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4739 ∧
    (⟨9, 13, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4739 ∧
    (⟨9, 43, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4739 ∧
    (⟨5, 15, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 13, 67⟩ ∧
    (⟨5, 15, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 43, 53⟩ ∧
    (⟨9, 13, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 43, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4747 :
    (⟨7, 27, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4747 ∧
    (⟨9, 21, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4747 ∧
    (⟨11, 45, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4747 ∧
    (⟨7, 27, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 21, 65⟩ ∧
    (⟨7, 27, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 45, 51⟩ ∧
    (⟨9, 21, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 45, 51⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4755 :
    (⟨1, 23, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4755 ∧
    (⟨7, 35, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4755 ∧
    (⟨7, 41, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4755 ∧
    (⟨1, 23, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 35, 59⟩ ∧
    (⟨1, 23, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 41, 55⟩ ∧
    (⟨7, 35, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 41, 55⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4763 :
    (⟨1, 1, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4763 ∧
    (⟨3, 23, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4763 ∧
    (⟨7, 15, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4763 ∧
    (⟨1, 1, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 23, 65⟩ ∧
    (⟨1, 1, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 15, 67⟩ ∧
    (⟨3, 23, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 15, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4771 :
    (⟨1, 3, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4771 ∧
    (⟨1, 39, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4771 ∧
    (⟨15, 39, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4771 ∧
    (⟨1, 3, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 39, 57⟩ ∧
    (⟨1, 3, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 39, 55⟩ ∧
    (⟨1, 39, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 39, 55⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4779 :
    (⟨1, 17, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4779 ∧
    (⟨5, 23, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4779 ∧
    (⟨11, 13, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4779 ∧
    (⟨1, 17, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 23, 65⟩ ∧
    (⟨1, 17, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 13, 67⟩ ∧
    (⟨5, 23, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 13, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4787 :
    (⟨1, 5, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4787 ∧
    (⟨3, 17, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4787 ∧
    (⟨9, 35, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4787 ∧
    (⟨1, 5, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 17, 67⟩ ∧
    (⟨1, 5, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 35, 59⟩ ∧
    (⟨3, 17, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 35, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4795 :
    (⟨3, 5, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4795 ∧
    (⟨5, 39, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4795 ∧
    (⟨9, 15, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4795 ∧
    (⟨3, 5, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 39, 57⟩ ∧
    (⟨3, 5, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 15, 67⟩ ∧
    (⟨5, 39, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 15, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4803 :
    (⟨1, 49, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4803 ∧
    (⟨5, 17, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4803 ∧
    (⟨7, 23, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4803 ∧
    (⟨1, 49, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 17, 67⟩ ∧
    (⟨1, 49, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 23, 65⟩ ∧
    (⟨5, 17, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 23, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4811 :
    (⟨1, 7, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4811 ∧
    (⟨1, 29, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4811 ∧
    (⟨1, 33, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4811 ∧
    (⟨1, 7, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 29, 63⟩ ∧
    (⟨1, 7, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 33, 61⟩ ∧
    (⟨1, 29, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 33, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4819 :
    (⟨3, 7, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4819 ∧
    (⟨3, 29, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4819 ∧
    (⟨3, 33, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4819 ∧
    (⟨3, 7, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 29, 63⟩ ∧
    (⟨3, 7, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 33, 61⟩ ∧
    (⟨3, 29, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 33, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4827 :
    (⟨5, 49, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4827 ∧
    (⟨7, 17, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4827 ∧
    (⟨11, 35, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4827 ∧
    (⟨5, 49, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 17, 67⟩ ∧
    (⟨5, 49, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 35, 59⟩ ∧
    (⟨7, 17, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 35, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4835 :
    (⟨1, 45, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4835 ∧
    (⟨5, 7, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4835 ∧
    (⟨5, 29, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4835 ∧
    (⟨1, 45, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 7, 69⟩ ∧
    (⟨1, 45, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 29, 63⟩ ∧
    (⟨5, 7, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 29, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4843 :
    (⟨1, 9, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4843 ∧
    (⟨3, 45, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4843 ∧
    (⟨15, 37, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4843 ∧
    (⟨1, 9, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 45, 53⟩ ∧
    (⟨1, 9, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 37, 57⟩ ∧
    (⟨3, 45, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 37, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4851 :
    (⟨1, 19, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4851 ∧
    (⟨1, 25, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4851 ∧
    (⟨1, 37, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4851 ∧
    (⟨1, 19, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 25, 65⟩ ∧
    (⟨1, 19, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 37, 59⟩ ∧
    (⟨1, 25, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 37, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4859 :
    (⟨3, 19, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4859 ∧
    (⟨3, 25, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4859 ∧
    (⟨3, 37, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4859 ∧
    (⟨3, 19, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 25, 65⟩ ∧
    (⟨3, 19, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 37, 59⟩ ∧
    (⟨3, 25, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 37, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4867 :
    (⟨5, 9, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4867 ∧
    (⟨13, 27, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4867 ∧
    (⟨21, 45, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4867 ∧
    (⟨5, 9, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 27, 63⟩ ∧
    (⟨5, 9, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 45, 49⟩ ∧
    (⟨13, 27, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 45, 49⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4875 :
    (⟨1, 43, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4875 ∧
    (⟨5, 19, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4875 ∧
    (⟨5, 37, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4875 ∧
    (⟨1, 43, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 19, 67⟩ ∧
    (⟨1, 43, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 37, 59⟩ ∧
    (⟨5, 19, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 37, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4883 :
    (⟨1, 11, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4883 ∧
    (⟨3, 43, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4883 ∧
    (⟨7, 45, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4883 ∧
    (⟨1, 11, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 43, 55⟩ ∧
    (⟨1, 11, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 45, 53⟩ ∧
    (⟨3, 43, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 45, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4891 :
    (⟨3, 11, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4891 ∧
    (⟨7, 9, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4891 ∧
    (⟨9, 29, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4891 ∧
    (⟨3, 11, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 9, 69⟩ ∧
    (⟨3, 11, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 29, 63⟩ ∧
    (⟨7, 9, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 29, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4899 :
    (⟨5, 43, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4899 ∧
    (⟨7, 19, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4899 ∧
    (⟨7, 25, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4899 ∧
    (⟨5, 43, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 19, 67⟩ ∧
    (⟨5, 43, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 25, 65⟩ ∧
    (⟨7, 19, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 25, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4907 :
    (⟨5, 11, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4907 ∧
    (⟨15, 31, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4907 ∧
    (⟨17, 37, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4907 ∧
    (⟨5, 11, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 31, 61⟩ ∧
    (⟨5, 11, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 37, 57⟩ ∧
    (⟨15, 31, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 37, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4915 :
    (⟨9, 45, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4915 ∧
    (⟨17, 45, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4915 ∧
    (⟨21, 35, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4915 ∧
    (⟨9, 45, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 45, 51⟩ ∧
    (⟨9, 45, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 35, 57⟩ ∧
    (⟨17, 45, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 35, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4923 :
    (⟨7, 43, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4923 ∧
    (⟨11, 49, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4923 ∧
    (⟨13, 23, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4923 ∧
    (⟨7, 43, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 49, 49⟩ ∧
    (⟨7, 43, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 23, 65⟩ ∧
    (⟨11, 49, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 23, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4931 :
    (⟨1, 13, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4931 ∧
    (⟨1, 21, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4931 ∧
    (⟨1, 31, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4931 ∧
    (⟨1, 13, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 21, 67⟩ ∧
    (⟨1, 13, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 31, 63⟩ ∧
    (⟨1, 21, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 31, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4939 :
    (⟨3, 13, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4939 ∧
    (⟨3, 21, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4939 ∧
    (⟨3, 31, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4939 ∧
    (⟨3, 13, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 21, 67⟩ ∧
    (⟨3, 13, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 31, 63⟩ ∧
    (⟨3, 21, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 31, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4947 :
    (⟨1, 35, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4947 ∧
    (⟨13, 17, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4947 ∧
    (⟨17, 43, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4947 ∧
    (⟨1, 35, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 17, 67⟩ ∧
    (⟨1, 35, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 43, 53⟩ ∧
    (⟨13, 17, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 43, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4955 :
    (⟨1, 27, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4955 ∧
    (⟨3, 35, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4955 ∧
    (⟨5, 13, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4955 ∧
    (⟨1, 27, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 35, 61⟩ ∧
    (⟨1, 27, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 13, 69⟩ ∧
    (⟨3, 35, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 13, 69⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4963 :
    (⟨3, 27, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4963 ∧
    (⟨9, 11, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4963 ∧
    (⟨25, 33, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 4963 ∧
    (⟨3, 27, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 11, 69⟩ ∧
    (⟨3, 27, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 33, 57⟩ ∧
    (⟨9, 11, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 33, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4971 :
    (⟨5, 35, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4971 ∧
    (⟨11, 19, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4971 ∧
    (⟨11, 25, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4971 ∧
    (⟨5, 35, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 19, 67⟩ ∧
    (⟨5, 35, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 25, 65⟩ ∧
    (⟨11, 19, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 25, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4979 :
    (⟨5, 27, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 4979 ∧
    (⟨7, 13, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4979 ∧
    (⟨7, 21, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 4979 ∧
    (⟨5, 27, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 13, 69⟩ ∧
    (⟨5, 27, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 21, 67⟩ ∧
    (⟨7, 13, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 21, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4987 :
    (⟨1, 15, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 4987 ∧
    (⟨17, 27, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 4987 ∧
    (⟨19, 45, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4987 ∧
    (⟨1, 15, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 27, 63⟩ ∧
    (⟨1, 15, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 45, 51⟩ ∧
    (⟨17, 27, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 45, 51⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_4995 :
    (⟨7, 35, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 4995 ∧
    (⟨11, 43, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4995 ∧
    (⟨17, 35, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 4995 ∧
    (⟨7, 35, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 43, 55⟩ ∧
    (⟨7, 35, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 35, 59⟩ ∧
    (⟨11, 43, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 35, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5003 :
    (⟨1, 39, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 5003 ∧
    (⟨1, 49, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 5003 ∧
    (⟨7, 27, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 5003 ∧
    (⟨1, 39, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 49, 51⟩ ∧
    (⟨1, 39, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 27, 65⟩ ∧
    (⟨1, 49, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 27, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5011 :
    (⟨3, 39, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 5011 ∧
    (⟨3, 49, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 5011 ∧
    (⟨5, 15, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5011 ∧
    (⟨3, 39, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 49, 51⟩ ∧
    (⟨3, 39, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 15, 69⟩ ∧
    (⟨3, 49, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 15, 69⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5019 :
    (⟨1, 23, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5019 ∧
    (⟨1, 47, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 5019 ∧
    (⟨13, 19, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5019 ∧
    (⟨1, 23, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 47, 53⟩ ∧
    (⟨1, 23, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 19, 67⟩ ∧
    (⟨1, 47, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 19, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5027 :
    (⟨3, 23, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5027 ∧
    (⟨3, 47, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 5027 ∧
    (⟨5, 39, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 5027 ∧
    (⟨3, 23, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 47, 53⟩ ∧
    (⟨3, 23, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 39, 59⟩ ∧
    (⟨3, 47, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 39, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5035 :
    (⟨7, 15, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5035 ∧
    (⟨9, 27, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 5035 ∧
    (⟨15, 29, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 5035 ∧
    (⟨7, 15, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 27, 65⟩ ∧
    (⟨7, 15, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 29, 63⟩ ∧
    (⟨9, 27, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 29, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5043 :
    (⟨1, 1, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5043 ∧
    (⟨5, 23, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5043 ∧
    (⟨5, 47, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 5043 ∧
    (⟨1, 1, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 23, 67⟩ ∧
    (⟨1, 1, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 47, 53⟩ ∧
    (⟨5, 23, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 47, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5051 :
    (⟨1, 3, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5051 ∧
    (⟨1, 17, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5051 ∧
    (⟨1, 45, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 5051 ∧
    (⟨1, 3, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 17, 69⟩ ∧
    (⟨1, 3, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 45, 55⟩ ∧
    (⟨1, 17, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 45, 55⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5059 :
    (⟨1, 33, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 5059 ∧
    (⟨3, 3, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5059 ∧
    (⟨3, 17, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5059 ∧
    (⟨1, 33, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 3, 71⟩ ∧
    (⟨1, 33, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 17, 69⟩ ∧
    (⟨3, 3, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 17, 69⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5067 :
    (⟨1, 5, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5067 ∧
    (⟨1, 29, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 5067 ∧
    (⟨7, 23, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5067 ∧
    (⟨1, 5, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 29, 65⟩ ∧
    (⟨1, 5, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 23, 67⟩ ∧
    (⟨1, 29, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 23, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5075 :
    (⟨3, 5, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5075 ∧
    (⟨3, 29, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 5075 ∧
    (⟨5, 17, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5075 ∧
    (⟨3, 5, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 29, 65⟩ ∧
    (⟨3, 5, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 17, 69⟩ ∧
    (⟨3, 29, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 17, 69⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5083 :
    (⟨5, 33, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 5083 ∧
    (⟨9, 39, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 5083 ∧
    (⟨9, 49, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 5083 ∧
    (⟨5, 33, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 39, 59⟩ ∧
    (⟨5, 33, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 49, 51⟩ ∧
    (⟨9, 39, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 49, 51⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5091 :
    (⟨1, 7, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5091 ∧
    (⟨1, 37, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 5091 ∧
    (⟨5, 5, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5091 ∧
    (⟨1, 7, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 37, 61⟩ ∧
    (⟨1, 7, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 5, 71⟩ ∧
    (⟨1, 37, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 5, 71⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5099 :
    (⟨1, 43, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 5099 ∧
    (⟨3, 7, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5099 ∧
    (⟨3, 37, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 5099 ∧
    (⟨1, 43, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 7, 71⟩ ∧
    (⟨1, 43, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 37, 61⟩ ∧
    (⟨3, 7, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 37, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5107 :
    (⟨3, 43, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 5107 ∧
    (⟨7, 33, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 5107 ∧
    (⟨11, 15, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5107 ∧
    (⟨3, 43, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 33, 63⟩ ∧
    (⟨3, 43, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 15, 69⟩ ∧
    (⟨7, 33, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 15, 69⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5115 :
    (⟨1, 25, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5115 ∧
    (⟨5, 7, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5115 ∧
    (⟨5, 37, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 5115 ∧
    (⟨1, 25, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 7, 71⟩ ∧
    (⟨1, 25, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 37, 61⟩ ∧
    (⟨5, 7, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 37, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5123 :
    (⟨1, 9, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5123 ∧
    (⟨1, 19, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5123 ∧
    (⟨3, 25, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5123 ∧
    (⟨1, 9, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 19, 69⟩ ∧
    (⟨1, 9, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 25, 67⟩ ∧
    (⟨1, 19, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 25, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5131 :
    (⟨3, 9, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5131 ∧
    (⟨3, 19, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5131 ∧
    (⟨9, 17, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5131 ∧
    (⟨3, 9, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 19, 69⟩ ∧
    (⟨3, 9, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 17, 69⟩ ∧
    (⟨3, 19, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 17, 69⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5139 :
    (⟨5, 25, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5139 ∧
    (⟨7, 7, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5139 ∧
    (⟨7, 37, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 5139 ∧
    (⟨5, 25, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 7, 71⟩ ∧
    (⟨5, 25, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 37, 61⟩ ∧
    (⟨7, 7, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 37, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5147 :
    (⟨5, 9, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5147 ∧
    (⟨5, 19, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5147 ∧
    (⟨7, 43, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 5147 ∧
    (⟨5, 9, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 19, 69⟩ ∧
    (⟨5, 9, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 43, 57⟩ ∧
    (⟨5, 19, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 43, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5155 :
    (⟨13, 15, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5155 ∧
    (⟨15, 21, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5155 ∧
    (⟨15, 31, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 5155 ∧
    (⟨13, 15, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 21, 67⟩ ∧
    (⟨13, 15, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 31, 63⟩ ∧
    (⟨15, 21, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 31, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5163 :
    (⟨1, 11, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5163 ∧
    (⟨1, 41, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 5163 ∧
    (⟨7, 25, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5163 ∧
    (⟨1, 11, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 41, 59⟩ ∧
    (⟨1, 11, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 25, 67⟩ ∧
    (⟨1, 41, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 25, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5171 :
    (⟨3, 11, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5171 ∧
    (⟨3, 41, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 5171 ∧
    (⟨7, 9, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5171 ∧
    (⟨3, 11, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 41, 59⟩ ∧
    (⟨3, 11, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 9, 71⟩ ∧
    (⟨3, 41, 59⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 9, 71⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5179 :
    (⟨9, 43, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 5179 ∧
    (⟨11, 33, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 5179 ∧
    (⟨15, 27, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 5179 ∧
    (⟨9, 43, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 33, 63⟩ ∧
    (⟨9, 43, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 27, 65⟩ ∧
    (⟨11, 33, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 27, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5187 :
    (⟨1, 31, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 5187 ∧
    (⟨5, 11, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5187 ∧
    (⟨5, 41, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 5187 ∧
    (⟨1, 31, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 11, 71⟩ ∧
    (⟨1, 31, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 41, 59⟩ ∧
    (⟨5, 11, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 41, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5195 :
    (⟨1, 35, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 5195 ∧
    (⟨3, 31, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 5195 ∧
    (⟨9, 25, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5195 ∧
    (⟨1, 35, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 31, 65⟩ ∧
    (⟨1, 35, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 25, 67⟩ ∧
    (⟨3, 31, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 25, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5203 :
    (⟨1, 21, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5203 ∧
    (⟨1, 51, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 5203 ∧
    (⟨3, 35, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 5203 ∧
    (⟨1, 21, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 51, 51⟩ ∧
    (⟨1, 21, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 35, 63⟩ ∧
    (⟨1, 51, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 35, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5211 :
    (⟨1, 13, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5211 ∧
    (⟨1, 49, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 5211 ∧
    (⟨5, 31, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 5211 ∧
    (⟨1, 13, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 49, 53⟩ ∧
    (⟨1, 13, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 31, 65⟩ ∧
    (⟨1, 49, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 31, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5219 :
    (⟨1, 27, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5219 ∧
    (⟨3, 13, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5219 ∧
    (⟨3, 49, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 5219 ∧
    (⟨1, 27, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 13, 71⟩ ∧
    (⟨1, 27, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 49, 53⟩ ∧
    (⟨3, 13, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 49, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5227 :
    (⟨3, 27, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5227 ∧
    (⟨5, 21, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5227 ∧
    (⟨5, 51, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 5227 ∧
    (⟨3, 27, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 21, 69⟩ ∧
    (⟨3, 27, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 51, 51⟩ ∧
    (⟨5, 21, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 51, 51⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5235 :
    (⟨1, 47, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 5235 ∧
    (⟨5, 13, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5235 ∧
    (⟨5, 49, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 5235 ∧
    (⟨1, 47, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 13, 71⟩ ∧
    (⟨1, 47, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 49, 53⟩ ∧
    (⟨5, 13, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 49, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5243 :
    (⟨1, 39, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 5243 ∧
    (⟨3, 47, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 5243 ∧
    (⟨5, 27, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5243 ∧
    (⟨1, 39, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 47, 55⟩ ∧
    (⟨1, 39, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 27, 67⟩ ∧
    (⟨3, 47, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 27, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5251 :
    (⟨3, 39, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 5251 ∧
    (⟨7, 21, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5251 ∧
    (⟨7, 51, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 5251 ∧
    (⟨3, 39, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 21, 69⟩ ∧
    (⟨3, 39, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 51, 51⟩ ∧
    (⟨7, 21, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 51, 51⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5259 :
    (⟨5, 47, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 5259 ∧
    (⟨7, 13, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5259 ∧
    (⟨7, 49, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 5259 ∧
    (⟨5, 47, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 13, 71⟩ ∧
    (⟨5, 47, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 49, 53⟩ ∧
    (⟨7, 13, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 49, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5267 :
    (⟨1, 15, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5267 ∧
    (⟨5, 39, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 5267 ∧
    (⟨7, 27, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5267 ∧
    (⟨1, 15, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 39, 61⟩ ∧
    (⟨1, 15, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 27, 67⟩ ∧
    (⟨5, 39, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 27, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5275 :
    (⟨1, 45, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 5275 ∧
    (⟨3, 15, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5275 ∧
    (⟨9, 35, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 5275 ∧
    (⟨1, 45, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 15, 71⟩ ∧
    (⟨1, 45, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 35, 63⟩ ∧
    (⟨3, 15, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 35, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5283 :
    (⟨7, 47, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 5283 ∧
    (⟨11, 11, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5283 ∧
    (⟨11, 41, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 5283 ∧
    (⟨7, 47, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 11, 71⟩ ∧
    (⟨7, 47, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 41, 59⟩ ∧
    (⟨11, 11, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 41, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5291 :
    (⟨1, 23, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5291 ∧
    (⟨5, 15, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5291 ∧
    (⟨7, 39, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 5291 ∧
    (⟨1, 23, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 15, 71⟩ ∧
    (⟨1, 23, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 39, 61⟩ ∧
    (⟨5, 15, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 39, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5299 :
    (⟨3, 23, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5299 ∧
    (⟨5, 45, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 5299 ∧
    (⟨9, 27, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5299 ∧
    (⟨3, 23, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 45, 57⟩ ∧
    (⟨3, 23, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 27, 67⟩ ∧
    (⟨5, 45, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 27, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5307 :
    (⟨11, 31, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 5307 ∧
    (⟨17, 23, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5307 ∧
    (⟨17, 47, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 5307 ∧
    (⟨11, 31, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 23, 67⟩ ∧
    (⟨11, 31, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 47, 53⟩ ∧
    (⟨17, 23, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 47, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5315 :
    (⟨1, 33, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 5315 ∧
    (⟨5, 23, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5315 ∧
    (⟨7, 15, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5315 ∧
    (⟨1, 33, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 23, 69⟩ ∧
    (⟨1, 33, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 15, 71⟩ ∧
    (⟨5, 23, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 15, 71⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5323 :
    (⟨3, 33, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 5323 ∧
    (⟨7, 45, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 5323 ∧
    (⟨9, 39, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 5323 ∧
    (⟨3, 33, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 45, 57⟩ ∧
    (⟨3, 33, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 39, 61⟩ ∧
    (⟨7, 45, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 39, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5331 :
    (⟨1, 1, 73⟩ : ℕ × ℕ × ℕ) ∈ reps 5331 ∧
    (⟨1, 17, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5331 ∧
    (⟨1, 29, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5331 ∧
    (⟨1, 1, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 17, 71⟩ ∧
    (⟨1, 1, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 29, 67⟩ ∧
    (⟨1, 17, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 29, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5339 :
    (⟨1, 3, 73⟩ : ℕ × ℕ × ℕ) ∈ reps 5339 ∧
    (⟨1, 37, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 5339 ∧
    (⟨3, 17, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5339 ∧
    (⟨1, 3, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 37, 63⟩ ∧
    (⟨1, 3, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 17, 71⟩ ∧
    (⟨1, 37, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 17, 71⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5347 :
    (⟨3, 3, 73⟩ : ℕ × ℕ × ℕ) ∈ reps 5347 ∧
    (⟨3, 37, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 5347 ∧
    (⟨9, 15, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5347 ∧
    (⟨3, 3, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 37, 63⟩ ∧
    (⟨3, 3, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 15, 71⟩ ∧
    (⟨3, 37, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 15, 71⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5355 :
    (⟨1, 5, 73⟩ : ℕ × ℕ × ℕ) ∈ reps 5355 ∧
    (⟨5, 17, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5355 ∧
    (⟨5, 29, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5355 ∧
    (⟨1, 5, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 17, 71⟩ ∧
    (⟨1, 5, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 29, 67⟩ ∧
    (⟨5, 17, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 29, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5363 :
    (⟨3, 5, 73⟩ : ℕ × ℕ × ℕ) ∈ reps 5363 ∧
    (⟨5, 37, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 5363 ∧
    (⟨7, 33, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 5363 ∧
    (⟨3, 5, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 37, 63⟩ ∧
    (⟨3, 5, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 33, 65⟩ ∧
    (⟨5, 37, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 33, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5371 :
    (⟨9, 23, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5371 ∧
    (⟨13, 21, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5371 ∧
    (⟨13, 51, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 5371 ∧
    (⟨9, 23, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 21, 69⟩ ∧
    (⟨9, 23, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 51, 51⟩ ∧
    (⟨13, 21, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 51, 51⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5379 :
    (⟨1, 7, 73⟩ : ℕ × ℕ × ℕ) ∈ reps 5379 ∧
    (⟨5, 5, 73⟩ : ℕ × ℕ × ℕ) ∈ reps 5379 ∧
    (⟨7, 17, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5379 ∧
    (⟨1, 7, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 5, 73⟩ ∧
    (⟨1, 7, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 17, 71⟩ ∧
    (⟨5, 5, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 17, 71⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5387 :
    (⟨1, 25, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5387 ∧
    (⟨3, 7, 73⟩ : ℕ × ℕ × ℕ) ∈ reps 5387 ∧
    (⟨7, 37, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 5387 ∧
    (⟨1, 25, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 7, 73⟩ ∧
    (⟨1, 25, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 37, 63⟩ ∧
    (⟨3, 7, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 37, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5395 :
    (⟨3, 25, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5395 ∧
    (⟨9, 33, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 5395 ∧
    (⟨11, 45, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 5395 ∧
    (⟨3, 25, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 33, 65⟩ ∧
    (⟨3, 25, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 45, 57⟩ ∧
    (⟨9, 33, 65⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 45, 57⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5403 :
    (⟨1, 19, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5403 ∧
    (⟨1, 41, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 5403 ∧
    (⟨5, 7, 73⟩ : ℕ × ℕ × ℕ) ∈ reps 5403 ∧
    (⟨1, 19, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 41, 61⟩ ∧
    (⟨1, 19, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 7, 73⟩ ∧
    (⟨1, 41, 61⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 7, 73⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5411 :
    (⟨1, 9, 73⟩ : ℕ × ℕ × ℕ) ∈ reps 5411 ∧
    (⟨1, 51, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 5411 ∧
    (⟨3, 19, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5411 ∧
    (⟨1, 9, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 51, 53⟩ ∧
    (⟨1, 9, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 19, 71⟩ ∧
    (⟨1, 51, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 19, 71⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5419 :
    (⟨3, 9, 73⟩ : ℕ × ℕ × ℕ) ∈ reps 5419 ∧
    (⟨3, 51, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 5419 ∧
    (⟨9, 37, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 5419 ∧
    (⟨3, 9, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 51, 53⟩ ∧
    (⟨3, 9, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 37, 63⟩ ∧
    (⟨3, 51, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 37, 63⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5427 :
    (⟨1, 49, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 5427 ∧
    (⟨5, 19, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5427 ∧
    (⟨5, 41, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 5427 ∧
    (⟨1, 49, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 19, 71⟩ ∧
    (⟨1, 49, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 41, 61⟩ ∧
    (⟨5, 19, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 41, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5435 :
    (⟨3, 49, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 5435 ∧
    (⟨5, 9, 73⟩ : ℕ × ℕ × ℕ) ∈ reps 5435 ∧
    (⟨5, 51, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 5435 ∧
    (⟨3, 49, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 9, 73⟩ ∧
    (⟨3, 49, 55⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 51, 53⟩ ∧
    (⟨5, 9, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 51, 53⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5443 :
    (⟨13, 45, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 5443 ∧
    (⟨15, 27, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5443 ∧
    (⟨21, 39, 59⟩ : ℕ × ℕ × ℕ) ∈ reps 5443 ∧
    (⟨13, 45, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 27, 67⟩ ∧
    (⟨13, 45, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 39, 59⟩ ∧
    (⟨15, 27, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 39, 59⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5451 :
    (⟨1, 11, 73⟩ : ℕ × ℕ × ℕ) ∈ reps 5451 ∧
    (⟨1, 31, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5451 ∧
    (⟨1, 35, 65⟩ : ℕ × ℕ × ℕ) ∈ reps 5451 ∧
    (⟨1, 11, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 31, 67⟩ ∧
    (⟨1, 11, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 35, 65⟩ ∧
    (⟨1, 31, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 35, 65⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5459 :
    (⟨1, 47, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 5459 ∧
    (⟨3, 11, 73⟩ : ℕ × ℕ × ℕ) ∈ reps 5459 ∧
    (⟨3, 31, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5459 ∧
    (⟨1, 47, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 11, 73⟩ ∧
    (⟨1, 47, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 31, 67⟩ ∧
    (⟨3, 11, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 31, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5467 :
    (⟨3, 47, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 5467 ∧
    (⟨9, 25, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5467 ∧
    (⟨15, 39, 61⟩ : ℕ × ℕ × ℕ) ∈ reps 5467 ∧
    (⟨3, 47, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 25, 69⟩ ∧
    (⟨3, 47, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 39, 61⟩ ∧
    (⟨9, 25, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 39, 61⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5475 :
    (⟨5, 11, 73⟩ : ℕ × ℕ × ℕ) ∈ reps 5475 ∧
    (⟨5, 31, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5475 ∧
    (⟨7, 49, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 5475 ∧
    (⟨5, 11, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 31, 67⟩ ∧
    (⟨5, 11, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 49, 55⟩ ∧
    (⟨5, 31, 67⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 49, 55⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5483 :
    (⟨1, 21, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5483 ∧
    (⟨5, 47, 57⟩ : ℕ × ℕ × ℕ) ∈ reps 5483 ∧
    (⟨9, 19, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5483 ∧
    (⟨1, 21, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 47, 57⟩ ∧
    (⟨1, 21, 71⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 19, 71⟩ ∧
    (⟨5, 47, 57⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 19, 71⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5491 :
    (⟨1, 27, 69⟩ : ℕ × ℕ × ℕ) ∈ reps 5491 ∧
    (⟨1, 39, 63⟩ : ℕ × ℕ × ℕ) ∈ reps 5491 ∧
    (⟨3, 21, 71⟩ : ℕ × ℕ × ℕ) ∈ reps 5491 ∧
    (⟨1, 27, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 39, 63⟩ ∧
    (⟨1, 27, 69⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 21, 71⟩ ∧
    (⟨1, 39, 63⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 21, 71⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide
private theorem three_reps_5499 :
    (⟨1, 13, 73⟩ : ℕ × ℕ × ℕ) ∈ reps 5499 ∧
    (⟨7, 11, 73⟩ : ℕ × ℕ × ℕ) ∈ reps 5499 ∧
    (⟨7, 31, 67⟩ : ℕ × ℕ × ℕ) ∈ reps 5499 ∧
    (⟨1, 13, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 11, 73⟩ ∧
    (⟨1, 13, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 31, 67⟩ ∧
    (⟨7, 11, 73⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 31, 67⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
  · decide
  · decide

private theorem not_term_block_500_519 (k : ℕ) (hlo : 500 ≤ k) (hhi : k ≤ 519) :
    ¬ IsTerm (8 * k + 3) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4003
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4011
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4019
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4027
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4035
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4043
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4051
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4059
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4067
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4075
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4083
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4091
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4099
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4107
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4115
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4123
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4131
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4139
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4147
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4155
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_520_539 (k : ℕ) (hlo : 520 ≤ k) (hhi : k ≤ 539) :
    ¬ IsTerm (8 * k + 3) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4163
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4171
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4179
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4187
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4195
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4203
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4211
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4219
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4227
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4235
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4243
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4251
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4259
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4267
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4275
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4283
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4291
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4299
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4307
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4315
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_540_559 (k : ℕ) (hlo : 540 ≤ k) (hhi : k ≤ 559) :
    ¬ IsTerm (8 * k + 3) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4323
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4331
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4339
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4347
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4355
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4363
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4371
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4379
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4387
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4395
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4403
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4411
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4419
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4427
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4435
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4443
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4451
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4459
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4467
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4475
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_560_579 (k : ℕ) (hlo : 560 ≤ k) (hhi : k ≤ 579) :
    ¬ IsTerm (8 * k + 3) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4483
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4491
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4499
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4507
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4515
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4523
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4531
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4539
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4547
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4555
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4563
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4571
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4579
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4587
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4595
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4603
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4611
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4619
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4627
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4635
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_580_599 (k : ℕ) (hlo : 580 ≤ k) (hhi : k ≤ 599) :
    ¬ IsTerm (8 * k + 3) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4643
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4651
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4659
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4667
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4675
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4683
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4691
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4699
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4707
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4715
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4723
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4731
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4739
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4747
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4755
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4763
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4771
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4779
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4787
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4795
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_600_619 (k : ℕ) (hlo : 600 ≤ k) (hhi : k ≤ 619) :
    ¬ IsTerm (8 * k + 3) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4803
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4811
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4819
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4827
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4835
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4843
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4851
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4859
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4867
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4875
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4883
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4891
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4899
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4907
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4915
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4923
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4931
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4939
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4947
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4955
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_620_639 (k : ℕ) (hlo : 620 ≤ k) (hhi : k ≤ 639) :
    ¬ IsTerm (8 * k + 3) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4963
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4971
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4979
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4987
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_4995
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5003
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5011
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5019
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5027
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5035
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5043
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5051
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5059
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5067
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5075
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5083
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5091
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5099
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5107
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5115
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_640_659 (k : ℕ) (hlo : 640 ≤ k) (hhi : k ≤ 659) :
    ¬ IsTerm (8 * k + 3) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5123
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5131
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5139
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5147
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5155
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5163
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5171
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5179
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5187
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5195
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5203
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5211
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5219
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5227
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5235
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5243
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5251
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5259
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5267
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5275
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_660_679 (k : ℕ) (hlo : 660 ≤ k) (hhi : k ≤ 679) :
    ¬ IsTerm (8 * k + 3) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5283
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5291
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5299
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5307
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5315
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5323
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5331
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5339
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5347
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5355
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5363
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5371
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5379
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5387
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5395
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5403
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5411
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5419
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5427
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5435
    exact not_term_of_three ht hu hv htu htv huv
private theorem not_term_block_680_687 (k : ℕ) (hlo : 680 ≤ k) (hhi : k ≤ 687) :
    ¬ IsTerm (8 * k + 3) := by
  interval_cases k
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5443
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5451
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5459
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5467
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5475
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5483
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5491
    exact not_term_of_three ht hu hv htu htv huv
  · obtain ⟨ht, hu, hv, htu, htv, huv⟩ := three_reps_5499
    exact not_term_of_three ht hu hv htu htv huv

private theorem not_term_of_range {n : ℕ} (hn : 4000 < n) (hN : n ≤ 5500) (hr : n % 8 = 3) :
    ¬ IsTerm n := by
  have heq : n = 8 * (n / 8) + 3 := by omega
  have hlo : 500 ≤ n / 8 := by omega
  have hhi : n / 8 ≤ 687 := by omega
  generalize hq : n / 8 = k
  have heqk : n = 8 * k + 3 := by omega
  have hlok : 500 ≤ k := by omega
  have hhik : k ≤ 687 := by omega
  subst n
  rcases Nat.lt_or_ge k 520 with hcut520 | hcut520
  · exact not_term_block_500_519 k hlok (Nat.lt_succ_iff.mp hcut520)
  rcases Nat.lt_or_ge k 540 with hcut540 | hcut540
  · exact not_term_block_520_539 k hcut520 (Nat.lt_succ_iff.mp hcut540)
  rcases Nat.lt_or_ge k 560 with hcut560 | hcut560
  · exact not_term_block_540_559 k hcut540 (Nat.lt_succ_iff.mp hcut560)
  rcases Nat.lt_or_ge k 580 with hcut580 | hcut580
  · exact not_term_block_560_579 k hcut560 (Nat.lt_succ_iff.mp hcut580)
  rcases Nat.lt_or_ge k 600 with hcut600 | hcut600
  · exact not_term_block_580_599 k hcut580 (Nat.lt_succ_iff.mp hcut600)
  rcases Nat.lt_or_ge k 620 with hcut620 | hcut620
  · exact not_term_block_600_619 k hcut600 (Nat.lt_succ_iff.mp hcut620)
  rcases Nat.lt_or_ge k 640 with hcut640 | hcut640
  · exact not_term_block_620_639 k hcut620 (Nat.lt_succ_iff.mp hcut640)
  rcases Nat.lt_or_ge k 660 with hcut660 | hcut660
  · exact not_term_block_640_659 k hcut640 (Nat.lt_succ_iff.mp hcut660)
  rcases Nat.lt_or_ge k 680 with hcut680 | hcut680
  · exact not_term_block_660_679 k hcut660 (Nat.lt_succ_iff.mp hcut680)
  exact not_term_block_680_687 k hcut680 hhik

/-- No term in (4000, 5500] is congruent to 3 (mod 8). -/
def H1 : Prop := ∀ n : ℕ, 4000 < n → n ≤ 5500 → n % 8 = 3 → ¬ IsTerm n

/-- No term greater than 5500 is congruent to 3 (mod 8). -/
def H2 : Prop := ∀ n : ℕ, 5500 < n → n % 8 = 3 → ¬ IsTerm n

theorem H1_holds : H1 := by
  intro n hn hN hr
  exact not_term_of_range hn hN hr

theorem main : H1 → H2 → OMA.R_oeis_a223733_R1_H3_R1.H1 := by
  intro h1 h2 n hn hr
  rcases le_or_gt n 5500 with hN | hN
  · exact h1 n hn hN hr
  · exact h2 n hN hr

end OMA.R_oeis_a223733_R1_H3_R1_H1_R1
