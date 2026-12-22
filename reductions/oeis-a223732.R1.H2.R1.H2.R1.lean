import OMAReductions.R_oeis_a223732_R1_H2_R1
import Mathlib

/-
  Every n with 3000 < n ≤ 4500 and n ≡ 1 (mod 4) has at least two
  representations as a sum of three nonzero coprime squares, exhibited
  explicitly, so none of these n is a term.  The leftover is the same
  claim for n > 4500 congruent to 1 (mod 4).
-/

namespace OMA.R_oeis_a223732_R1_H2_R1_H2_R1

open OMA.S_oeis_a223732

private theorem not_term_of_two {n : ℕ} {t u : ℕ × ℕ × ℕ}
    (ht : t ∈ reps n) (hu : u ∈ reps n) (hne : t ≠ u) : ¬ IsTerm n := by
  intro hT
  obtain ⟨w, hw⟩ := Set.encard_eq_one.mp hT.2
  have ht' : t ∈ ({w} : Set (ℕ × ℕ × ℕ)) := by
    rw [← hw]
    exact ht
  have hu' : u ∈ ({w} : Set (ℕ × ℕ × ℕ)) := by
    rw [← hw]
    exact hu
  have ht2 : t = w := by simpa using ht'
  have hu2 : u = w := by simpa using hu'
  exact hne (ht2.trans hu2.symm)

private theorem two_reps_3001 :
    (⟨18, 34, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3001 ∧
    (⟨6, 38, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3001 ∧
    (⟨18, 34, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 38, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3005 :
    (⟨22, 35, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3005 ∧
    (⟨26, 27, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3005 ∧
    (⟨22, 35, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 27, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3009 :
    (⟨31, 32, 32⟩ : ℕ × ℕ × ℕ) ∈ reps 3009 ∧
    (⟨22, 34, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3009 ∧
    (⟨31, 32, 32⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 34, 37⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3013 :
    (⟨30, 32, 33⟩ : ℕ × ℕ × ℕ) ∈ reps 3013 ∧
    (⟨14, 36, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3013 ∧
    (⟨30, 32, 33⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 36, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3017 :
    (⟨30, 31, 34⟩ : ℕ × ℕ × ℕ) ∈ reps 3017 ∧
    (⟨22, 33, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3017 ∧
    (⟨30, 31, 34⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 33, 38⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3021 :
    (⟨29, 32, 34⟩ : ℕ × ℕ × ℕ) ∈ reps 3021 ∧
    (⟨14, 35, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3021 ∧
    (⟨29, 32, 34⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 35, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3025 :
    (⟨19, 30, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3025 ∧
    (⟨6, 35, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3025 ∧
    (⟨19, 30, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 35, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3029 :
    (⟨28, 33, 34⟩ : ℕ × ℕ × ℕ) ∈ reps 3029 ∧
    (⟨17, 36, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3029 ∧
    (⟨28, 33, 34⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 36, 38⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3033 :
    (⟨28, 32, 35⟩ : ℕ × ℕ × ℕ) ∈ reps 3033 ∧
    (⟨8, 37, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3033 ∧
    (⟨28, 32, 35⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 37, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3037 :
    (⟨29, 30, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3037 ∧
    (⟨2, 27, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 3037 ∧
    (⟨29, 30, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 27, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3041 :
    (⟨27, 34, 34⟩ : ℕ × ℕ × ℕ) ∈ reps 3041 ∧
    (⟨28, 31, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3041 ∧
    (⟨27, 34, 34⟩ : ℕ × ℕ × ℕ) ≠ ⟨28, 31, 36⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3045 :
    (⟨22, 31, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3045 ∧
    (⟨17, 34, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3045 ∧
    (⟨22, 31, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 34, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3049 :
    (⟨27, 32, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3049 ∧
    (⟨18, 31, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3049 ∧
    (⟨27, 32, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 31, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3053 :
    (⟨28, 30, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3053 ∧
    (⟨3, 38, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3053 ∧
    (⟨28, 30, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 38, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3057 :
    (⟨26, 34, 35⟩ : ℕ × ℕ × ℕ) ∈ reps 3057 ∧
    (⟨13, 38, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3057 ∧
    (⟨26, 34, 35⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 38, 38⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3061 :
    (⟨26, 33, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3061 ∧
    (⟨1, 36, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3061 ∧
    (⟨26, 33, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 36, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3065 :
    (⟨20, 36, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3065 ∧
    (⟨10, 38, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3065 ∧
    (⟨20, 36, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 38, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3069 :
    (⟨26, 32, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3069 ∧
    (⟨28, 29, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3069 ∧
    (⟨26, 32, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨28, 29, 38⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3073 :
    (⟨27, 30, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3073 ∧
    (⟨16, 36, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3073 ∧
    (⟨27, 30, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨16, 36, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3077 :
    (⟨25, 34, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3077 ∧
    (⟨20, 34, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3077 ∧
    (⟨25, 34, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 34, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3081 :
    (⟨26, 31, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3081 ∧
    (⟨16, 35, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3081 ∧
    (⟨26, 31, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨16, 35, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3085 :
    (⟨5, 36, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3085 ∧
    (⟨22, 24, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3085 ∧
    (⟨5, 36, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 24, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3089 :
    (⟨28, 28, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3089 ∧
    (⟨20, 33, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3089 ∧
    (⟨28, 28, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 33, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3093 :
    (⟨25, 32, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3093 ∧
    (⟨7, 38, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3093 ∧
    (⟨25, 32, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 38, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3097 :
    (⟨24, 35, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3097 ∧
    (⟨26, 30, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3097 ∧
    (⟨24, 35, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 30, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3101 :
    (⟨24, 34, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3101 ∧
    (⟨19, 36, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3101 ∧
    (⟨24, 34, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 36, 38⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3105 :
    (⟨20, 32, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3105 ∧
    (⟨10, 34, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3105 ∧
    (⟨20, 32, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 34, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3109 :
    (⟨24, 33, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3109 ∧
    (⟨12, 38, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3109 ∧
    (⟨24, 33, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 38, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3113 :
    (⟨15, 38, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3113 ∧
    (⟨27, 28, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3113 ∧
    (⟨15, 38, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 28, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3117 :
    (⟨26, 29, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3117 ∧
    (⟨19, 34, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3117 ∧
    (⟨26, 29, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 34, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3121 :
    (⟨23, 36, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3121 ∧
    (⟨24, 32, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3121 ∧
    (⟨23, 36, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 32, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3125 :
    (⟨9, 38, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3125 ∧
    (⟨2, 39, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3125 ∧
    (⟨9, 38, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 39, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3129 :
    (⟨23, 34, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3129 ∧
    (⟨2, 38, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3129 ∧
    (⟨23, 34, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 38, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3133 :
    (⟨12, 35, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3133 ∧
    (⟨18, 28, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3133 ∧
    (⟨12, 35, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 28, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3137 :
    (⟨32, 32, 33⟩ : ℕ × ℕ × ℕ) ∈ reps 3137 ∧
    (⟨18, 37, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3137 ∧
    (⟨32, 32, 33⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 37, 38⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3141 :
    (⟨31, 32, 34⟩ : ℕ × ℕ × ℕ) ∈ reps 3141 ∧
    (⟨26, 28, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3141 ∧
    (⟨31, 32, 34⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 28, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3145 :
    (⟨30, 33, 34⟩ : ℕ × ℕ × ℕ) ∈ reps 3145 ∧
    (⟨15, 34, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3145 ∧
    (⟨30, 33, 34⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 34, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3149 :
    (⟨30, 32, 35⟩ : ℕ × ℕ × ℕ) ∈ reps 3149 ∧
    (⟨22, 36, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3149 ∧
    (⟨30, 32, 35⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 36, 37⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3153 :
    (⟨29, 34, 34⟩ : ℕ × ℕ × ℕ) ∈ reps 3153 ∧
    (⟨22, 35, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3153 ∧
    (⟨29, 34, 34⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 35, 38⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3157 :
    (⟨30, 31, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3157 ∧
    (⟨6, 39, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3157 ∧
    (⟨30, 31, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 39, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3161 :
    (⟨29, 32, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3161 ∧
    (⟨22, 34, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3161 ∧
    (⟨29, 32, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 34, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3165 :
    (⟨28, 34, 35⟩ : ℕ × ℕ × ℕ) ∈ reps 3165 ∧
    (⟨14, 37, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3165 ∧
    (⟨28, 34, 35⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 37, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3169 :
    (⟨28, 33, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3169 ∧
    (⟨30, 30, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3169 ∧
    (⟨28, 33, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨30, 30, 37⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3173 :
    (⟨22, 33, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3173 ∧
    (⟨14, 36, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3173 ∧
    (⟨22, 33, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 36, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3177 :
    (⟨28, 32, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3177 ∧
    (⟨17, 38, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3177 ∧
    (⟨28, 32, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 38, 38⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3181 :
    (⟨27, 34, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3181 ∧
    (⟨21, 36, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3181 ∧
    (⟨27, 34, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 36, 38⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3185 :
    (⟨29, 30, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3185 ∧
    (⟨17, 36, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3185 ∧
    (⟨29, 30, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 36, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3189 :
    (⟨28, 31, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3189 ∧
    (⟨22, 32, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3189 ∧
    (⟨28, 31, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 32, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3193 :
    (⟨23, 30, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3193 ∧
    (⟨12, 32, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3193 ∧
    (⟨23, 30, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 32, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3197 :
    (⟨26, 35, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3197 ∧
    (⟨27, 32, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3197 ∧
    (⟨26, 35, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 32, 38⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3201 :
    (⟨26, 34, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3201 ∧
    (⟨1, 40, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3201 ∧
    (⟨26, 34, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 40, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3205 :
    (⟨28, 30, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3205 ∧
    (⟨15, 26, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 3205 ∧
    (⟨28, 30, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 26, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3209 :
    (⟨26, 33, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3209 ∧
    (⟨3, 40, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3209 ∧
    (⟨26, 33, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 40, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3213 :
    (⟨20, 37, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3213 ∧
    (⟨13, 38, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3213 ∧
    (⟨20, 37, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 38, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3217 :
    (⟨25, 36, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3217 ∧
    (⟨20, 36, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3217 ∧
    (⟨25, 36, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 36, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3221 :
    (⟨26, 32, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3221 ∧
    (⟨16, 38, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3221 ∧
    (⟨26, 32, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨16, 38, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3225 :
    (⟨25, 34, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3225 ∧
    (⟨28, 29, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3225 ∧
    (⟨25, 34, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨28, 29, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3229 :
    (⟨27, 30, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3229 ∧
    (⟨21, 32, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3229 ∧
    (⟨27, 30, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 32, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3233 :
    (⟨16, 36, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3233 ∧
    (⟨10, 37, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3233 ∧
    (⟨16, 36, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 37, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3237 :
    (⟨26, 31, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3237 ∧
    (⟨20, 34, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3237 ∧
    (⟨26, 31, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 34, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3241 :
    (⟨24, 36, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3241 ∧
    (⟨24, 27, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3241 ∧
    (⟨24, 36, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 27, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3245 :
    (⟨24, 35, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3245 ∧
    (⟨16, 35, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3245 ∧
    (⟨24, 35, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨16, 35, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3249 :
    (⟨25, 32, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3249 ∧
    (⟨7, 40, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3249 ∧
    (⟨25, 32, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 40, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3253 :
    (⟨24, 34, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3253 ∧
    (⟨20, 33, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3253 ∧
    (⟨24, 34, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 33, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3257 :
    (⟨19, 36, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3257 ∧
    (⟨26, 30, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3257 ∧
    (⟨19, 36, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 30, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3261 :
    (⟨16, 34, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3261 ∧
    (⟨22, 29, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3261 ∧
    (⟨16, 34, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 29, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3265 :
    (⟨24, 33, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3265 ∧
    (⟨12, 39, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3265 ∧
    (⟨24, 33, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 39, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3269 :
    (⟨32, 33, 34⟩ : ℕ × ℕ × ℕ) ∈ reps 3269 ∧
    (⟨23, 36, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3269 ∧
    (⟨32, 33, 34⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 36, 38⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3273 :
    (⟨31, 34, 34⟩ : ℕ × ℕ × ℕ) ∈ reps 3273 ∧
    (⟨32, 32, 35⟩ : ℕ × ℕ × ℕ) ∈ reps 3273 ∧
    (⟨31, 34, 34⟩ : ℕ × ℕ × ℕ) ≠ ⟨32, 32, 35⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3277 :
    (⟨27, 28, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3277 ∧
    (⟨12, 37, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3277 ∧
    (⟨27, 28, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 37, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3281 :
    (⟨30, 34, 35⟩ : ℕ × ℕ × ℕ) ∈ reps 3281 ∧
    (⟨31, 32, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3281 ∧
    (⟨30, 34, 35⟩ : ℕ × ℕ × ℕ) ≠ ⟨31, 32, 36⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3285 :
    (⟨23, 34, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3285 ∧
    (⟨2, 40, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3285 ∧
    (⟨23, 34, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 40, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3289 :
    (⟨18, 38, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3289 ∧
    (⟨25, 30, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3289 ∧
    (⟨18, 38, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 30, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3293 :
    (⟨29, 34, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3293 ∧
    (⟨30, 32, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3293 ∧
    (⟨29, 34, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨30, 32, 37⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3297 :
    (⟨22, 37, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3297 ∧
    (⟨4, 40, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3297 ∧
    (⟨22, 37, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 40, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3301 :
    (⟨22, 36, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3301 ∧
    (⟨18, 36, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3301 ∧
    (⟨22, 36, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 36, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3305 :
    (⟨28, 35, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3305 ∧
    (⟨30, 31, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3305 ∧
    (⟨28, 35, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨30, 31, 38⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3309 :
    (⟨28, 34, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3309 ∧
    (⟨29, 32, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3309 ∧
    (⟨28, 34, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨29, 32, 38⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3313 :
    (⟨18, 35, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3313 ∧
    (⟨9, 36, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3313 ∧
    (⟨18, 35, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 36, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3317 :
    (⟨28, 33, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3317 ∧
    (⟨14, 39, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3317 ∧
    (⟨28, 33, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 39, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3321 :
    (⟨11, 40, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3321 ∧
    (⟨22, 34, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3321 ∧
    (⟨11, 40, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 34, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3325 :
    (⟨24, 30, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3325 ∧
    (⟨12, 34, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3325 ∧
    (⟨24, 30, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 34, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3329 :
    (⟨27, 34, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3329 ∧
    (⟨21, 38, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3329 ∧
    (⟨27, 34, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 38, 38⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3333 :
    (⟨17, 38, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3333 ∧
    (⟨16, 31, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 3333 ∧
    (⟨17, 38, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨16, 31, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3337 :
    (⟨21, 36, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3337 ∧
    (⟨22, 33, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3337 ∧
    (⟨21, 36, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 33, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3341 :
    (⟨26, 36, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3341 ∧
    (⟨29, 30, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3341 ∧
    (⟨26, 36, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨29, 30, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3345 :
    (⟨26, 35, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3345 ∧
    (⟨28, 31, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3345 ∧
    (⟨26, 35, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨28, 31, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3349 :
    (⟨17, 36, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3349 ∧
    (⟨8, 39, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3349 ∧
    (⟨17, 36, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 39, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3353 :
    (⟨26, 34, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3353 ∧
    (⟨27, 32, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3353 ∧
    (⟨26, 34, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 32, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3357 :
    (⟨22, 32, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3357 ∧
    (⟨8, 38, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3357 ∧
    (⟨22, 32, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 38, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3361 :
    (⟨21, 34, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3361 ∧
    (⟨24, 24, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 3361 ∧
    (⟨21, 34, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 24, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3365 :
    (⟨25, 36, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3365 ∧
    (⟨20, 38, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3365 ∧
    (⟨25, 36, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 38, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3369 :
    (⟨20, 37, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3369 ∧
    (⟨13, 40, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3369 ∧
    (⟨20, 37, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 40, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3373 :
    (⟨3, 40, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3373 ∧
    (⟨18, 32, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3373 ∧
    (⟨3, 40, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 32, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3377 :
    (⟨16, 39, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3377 ∧
    (⟨20, 36, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3377 ∧
    (⟨16, 39, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 36, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3381 :
    (⟨25, 34, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3381 ∧
    (⟨26, 32, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3381 ∧
    (⟨25, 34, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 32, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3385 :
    (⟨10, 39, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3385 ∧
    (⟨24, 28, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3385 ∧
    (⟨10, 39, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 28, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3389 :
    (⟨24, 37, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3389 ∧
    (⟨28, 29, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3389 ∧
    (⟨24, 37, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨28, 29, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3393 :
    (⟨10, 38, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3393 ∧
    (⟨11, 34, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 3393 ∧
    (⟨10, 38, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 34, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3397 :
    (⟨2, 33, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 3397 ∧
    (⟨15, 16, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 3397 ∧
    (⟨2, 33, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 16, 54⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3401 :
    (⟨33, 34, 34⟩ : ℕ × ℕ × ℕ) ∈ reps 3401 ∧
    (⟨24, 35, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3401 ∧
    (⟨33, 34, 34⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 35, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3405 :
    (⟨32, 34, 35⟩ : ℕ × ℕ × ℕ) ∈ reps 3405 ∧
    (⟨19, 38, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3405 ∧
    (⟨32, 34, 35⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 38, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3409 :
    (⟨32, 33, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3409 ∧
    (⟨22, 30, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3409 ∧
    (⟨32, 33, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 30, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3413 :
    (⟨31, 34, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3413 ∧
    (⟨24, 34, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3413 ∧
    (⟨31, 34, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 34, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3417 :
    (⟨32, 32, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3417 ∧
    (⟨23, 38, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3417 ∧
    (⟨32, 32, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 38, 38⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3421 :
    (⟨30, 35, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3421 ∧
    (⟨19, 36, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3421 ∧
    (⟨30, 35, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 36, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3425 :
    (⟨30, 34, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3425 ∧
    (⟨23, 36, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3425 ∧
    (⟨30, 34, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 36, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3429 :
    (⟨31, 32, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3429 ∧
    (⟨7, 38, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3429 ∧
    (⟨31, 32, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 38, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3433 :
    (⟨29, 36, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3433 ∧
    (⟨30, 33, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3433 ∧
    (⟨29, 36, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨30, 33, 38⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3437 :
    (⟨12, 38, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3437 ∧
    (⟨16, 34, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3437 ∧
    (⟨12, 38, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨16, 34, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3441 :
    (⟨29, 34, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3441 ∧
    (⟨22, 29, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 3441 ∧
    (⟨29, 34, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 29, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3445 :
    (⟨30, 32, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3445 ∧
    (⟨18, 39, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3445 ∧
    (⟨30, 32, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 39, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3449 :
    (⟨28, 36, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3449 ∧
    (⟨22, 38, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3449 ∧
    (⟨28, 36, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 38, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3453 :
    (⟨28, 35, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3453 ∧
    (⟨22, 37, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3453 ∧
    (⟨28, 35, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 37, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3457 :
    (⟨18, 37, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3457 ∧
    (⟨15, 36, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3457 ∧
    (⟨18, 37, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 36, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3461 :
    (⟨28, 34, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3461 ∧
    (⟨30, 31, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3461 ∧
    (⟨28, 34, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨30, 31, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3465 :
    (⟨29, 32, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3465 ∧
    (⟨4, 40, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3465 ∧
    (⟨29, 32, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 40, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3469 :
    (⟨27, 36, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3469 ∧
    (⟨18, 36, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3469 ∧
    (⟨27, 36, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 36, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3473 :
    (⟨28, 33, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3473 ∧
    (⟨22, 35, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3473 ∧
    (⟨28, 33, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 35, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3477 :
    (⟨14, 40, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3477 ∧
    (⟨20, 31, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 3477 ∧
    (⟨14, 40, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 31, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3481 :
    (⟨30, 30, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3481 ∧
    (⟨14, 39, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3481 ∧
    (⟨30, 30, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 39, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3485 :
    (⟨27, 34, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3485 ∧
    (⟨21, 38, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3485 ∧
    (⟨27, 34, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 38, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3489 :
    (⟨26, 37, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3489 ∧
    (⟨17, 40, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3489 ∧
    (⟨26, 37, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 40, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3493 :
    (⟨26, 36, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3493 ∧
    (⟨6, 39, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3493 ∧
    (⟨26, 36, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 39, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3497 :
    (⟨17, 38, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3497 ∧
    (⟨15, 34, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 3497 ∧
    (⟨17, 38, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 34, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3501 :
    (⟨26, 35, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3501 ∧
    (⟨14, 37, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3501 ∧
    (⟨26, 35, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 37, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3505 :
    (⟨29, 30, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3505 ∧
    (⟨18, 34, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3505 ∧
    (⟨29, 30, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 34, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3509 :
    (⟨28, 31, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3509 ∧
    (⟨8, 41, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3509 ∧
    (⟨28, 31, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 41, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3513 :
    (⟨25, 38, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3513 ∧
    (⟨26, 34, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3513 ∧
    (⟨25, 38, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 34, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3517 :
    (⟨27, 32, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3517 ∧
    (⟨14, 36, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3517 ∧
    (⟨27, 32, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 36, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3521 :
    (⟨25, 36, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3521 ∧
    (⟨20, 39, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3521 ∧
    (⟨25, 36, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 39, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3525 :
    (⟨20, 38, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3525 ∧
    (⟨25, 28, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 3525 ∧
    (⟨20, 38, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 28, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3529 :
    (⟨26, 33, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3529 ∧
    (⟨1, 42, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3529 ∧
    (⟨26, 33, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 42, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3533 :
    (⟨20, 37, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3533 ∧
    (⟨13, 40, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3533 ∧
    (⟨20, 37, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 40, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3537 :
    (⟨34, 34, 35⟩ : ℕ × ℕ × ℕ) ∈ reps 3537 ∧
    (⟨16, 40, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3537 ∧
    (⟨34, 34, 35⟩ : ℕ × ℕ × ℕ) ≠ ⟨16, 40, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3541 :
    (⟨33, 34, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3541 ∧
    (⟨24, 38, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3541 ∧
    (⟨33, 34, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 38, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3545 :
    (⟨32, 35, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3545 ∧
    (⟨24, 37, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3545 ∧
    (⟨32, 35, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 37, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3549 :
    (⟨32, 34, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3549 ∧
    (⟨26, 32, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3549 ∧
    (⟨32, 34, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 32, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3553 :
    (⟨31, 36, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3553 ∧
    (⟨24, 36, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3553 ∧
    (⟨31, 36, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 36, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3557 :
    (⟨32, 33, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3557 ∧
    (⟨10, 39, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3557 ∧
    (⟨32, 33, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 39, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3561 :
    (⟨31, 34, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3561 ∧
    (⟨19, 40, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3561 ∧
    (⟨31, 34, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 40, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3565 :
    (⟨30, 36, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3565 ∧
    (⟨24, 35, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3565 ∧
    (⟨30, 36, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 35, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3569 :
    (⟨30, 35, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3569 ∧
    (⟨32, 32, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3569 ∧
    (⟨30, 35, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨32, 32, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3573 :
    (⟨23, 38, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3573 ∧
    (⟨26, 31, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3573 ∧
    (⟨23, 38, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 31, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3577 :
    (⟨30, 34, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3577 ∧
    (⟨16, 36, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3577 ∧
    (⟨30, 34, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨16, 36, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3581 :
    (⟨29, 36, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3581 ∧
    (⟨24, 34, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3581 ∧
    (⟨29, 36, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 34, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3585 :
    (⟨31, 32, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3585 ∧
    (⟨25, 32, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3585 ∧
    (⟨31, 32, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 32, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3589 :
    (⟨30, 33, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3589 ∧
    (⟨23, 36, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3589 ∧
    (⟨30, 33, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 36, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3593 :
    (⟨12, 40, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3593 ∧
    (⟨19, 36, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3593 ∧
    (⟨12, 40, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 36, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3597 :
    (⟨28, 37, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3597 ∧
    (⟨29, 34, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3597 ∧
    (⟨28, 37, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨29, 34, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3601 :
    (⟨28, 36, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3601 ∧
    (⟨24, 33, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3601 ∧
    (⟨28, 36, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 33, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3605 :
    (⟨22, 39, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3605 ∧
    (⟨30, 32, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3605 ∧
    (⟨22, 39, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨30, 32, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3609 :
    (⟨28, 35, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3609 ∧
    (⟨22, 38, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3609 ∧
    (⟨28, 35, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 38, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3613 :
    (⟨12, 38, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3613 ∧
    (⟨3, 30, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 3613 ∧
    (⟨12, 38, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 30, 52⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3617 :
    (⟨27, 38, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3617 ∧
    (⟨22, 37, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3617 ∧
    (⟨27, 38, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 37, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3621 :
    (⟨28, 34, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3621 ∧
    (⟨23, 34, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3621 ∧
    (⟨28, 34, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 34, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3625 :
    (⟨27, 36, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3625 ∧
    (⟨30, 31, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3625 ∧
    (⟨27, 36, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨30, 31, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3629 :
    (⟨29, 32, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3629 ∧
    (⟨22, 36, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3629 ∧
    (⟨29, 32, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 36, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3633 :
    (⟨4, 41, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3633 ∧
    (⟨26, 29, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 3633 ∧
    (⟨4, 41, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 29, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3637 :
    (⟨28, 33, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3637 ∧
    (⟨15, 36, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 3637 ∧
    (⟨28, 33, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 36, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3641 :
    (⟨26, 38, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3641 ∧
    (⟨21, 40, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3641 ∧
    (⟨26, 38, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 40, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3645 :
    (⟨26, 37, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3645 ∧
    (⟨14, 40, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3645 ∧
    (⟨26, 37, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 40, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3649 :
    (⟨27, 34, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3649 ∧
    (⟨21, 38, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3649 ∧
    (⟨27, 34, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 38, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3653 :
    (⟨26, 36, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3653 ∧
    (⟨17, 40, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3653 ∧
    (⟨26, 36, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 40, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3657 :
    (⟨28, 32, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3657 ∧
    (⟨11, 40, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3657 ∧
    (⟨28, 32, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 40, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3661 :
    (⟨6, 40, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3661 ∧
    (⟨22, 24, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 3661 ∧
    (⟨6, 40, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 24, 51⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3665 :
    (⟨26, 35, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3665 ∧
    (⟨22, 34, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3665 ∧
    (⟨26, 35, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 34, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3669 :
    (⟨25, 38, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3669 ∧
    (⟨17, 38, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3669 ∧
    (⟨25, 38, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 38, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3673 :
    (⟨21, 36, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3673 ∧
    (⟨6, 39, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 3673 ∧
    (⟨21, 36, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 39, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3677 :
    (⟨34, 35, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3677 ∧
    (⟨8, 42, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3677 ∧
    (⟨34, 35, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 42, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3681 :
    (⟨34, 34, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3681 ∧
    (⟨20, 40, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3681 ∧
    (⟨34, 34, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 40, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3685 :
    (⟨25, 36, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3685 ∧
    (⟨20, 39, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3685 ∧
    (⟨25, 36, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 39, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3689 :
    (⟨32, 36, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3689 ∧
    (⟨33, 34, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3689 ∧
    (⟨32, 36, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨33, 34, 38⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3693 :
    (⟨32, 35, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3693 ∧
    (⟨20, 38, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3693 ∧
    (⟨32, 35, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 38, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3697 :
    (⟨24, 39, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3697 ∧
    (⟨13, 42, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3697 ∧
    (⟨24, 39, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 42, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3701 :
    (⟨31, 36, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3701 ∧
    (⟨32, 34, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3701 ∧
    (⟨31, 36, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨32, 34, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3705 :
    (⟨16, 40, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3705 ∧
    (⟨20, 37, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3705 ∧
    (⟨16, 40, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 37, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3709 :
    (⟨24, 37, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3709 ∧
    (⟨3, 42, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3709 ∧
    (⟨24, 37, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 42, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3713 :
    (⟨30, 37, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3713 ∧
    (⟨32, 33, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3713 ∧
    (⟨30, 37, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨32, 33, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3717 :
    (⟨31, 34, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3717 ∧
    (⟨25, 34, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3717 ∧
    (⟨31, 34, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 34, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3721 :
    (⟨24, 36, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3721 ∧
    (⟨20, 36, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3721 ∧
    (⟨24, 36, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 36, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3725 :
    (⟨19, 40, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3725 ∧
    (⟨5, 42, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3725 ∧
    (⟨19, 40, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 42, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3729 :
    (⟨29, 38, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3729 ∧
    (⟨23, 40, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3729 ∧
    (⟨29, 38, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 40, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3733 :
    (⟨23, 30, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 3733 ∧
    (⟨6, 36, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 3733 ∧
    (⟨23, 30, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 36, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3737 :
    (⟨29, 36, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3737 ∧
    (⟨30, 34, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3737 ∧
    (⟨29, 36, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨30, 34, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3741 :
    (⟨19, 38, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3741 ∧
    (⟨28, 29, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 3741 ∧
    (⟨19, 38, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨28, 29, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3745 :
    (⟨27, 30, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 3745 ∧
    (⟨6, 30, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 3745 ∧
    (⟨27, 30, 46⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 30, 53⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3749 :
    (⟨28, 38, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3749 ∧
    (⟨31, 32, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3749 ∧
    (⟨28, 38, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨31, 32, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3753 :
    (⟨28, 37, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3753 ∧
    (⟨26, 31, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 3753 ∧
    (⟨28, 37, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 31, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3757 :
    (⟨12, 42, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3757 ∧
    (⟨24, 34, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3757 ∧
    (⟨12, 42, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 34, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3761 :
    (⟨28, 36, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3761 ∧
    (⟨29, 34, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3761 ∧
    (⟨28, 36, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨29, 34, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3765 :
    (⟨22, 40, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3765 ∧
    (⟨25, 32, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 3765 ∧
    (⟨22, 40, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 32, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3769 :
    (⟨22, 39, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3769 ∧
    (⟨18, 41, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3769 ∧
    (⟨22, 39, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 41, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3773 :
    (⟨27, 38, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3773 ∧
    (⟨30, 32, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3773 ∧
    (⟨27, 38, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨30, 32, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3777 :
    (⟨22, 38, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3777 ∧
    (⟨28, 28, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 3777 ∧
    (⟨22, 38, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨28, 28, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3781 :
    (⟨18, 39, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3781 ∧
    (⟨9, 42, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3781 ∧
    (⟨18, 39, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 42, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3785 :
    (⟨15, 38, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 3785 ∧
    (⟨26, 30, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 3785 ∧
    (⟨15, 38, 46⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 30, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3789 :
    (⟨28, 34, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3789 ∧
    (⟨22, 37, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3789 ∧
    (⟨28, 34, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 37, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3793 :
    (⟨18, 38, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3793 ∧
    (⟨2, 42, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3793 ∧
    (⟨18, 38, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨2, 42, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3797 :
    (⟨26, 39, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3797 ∧
    (⟨30, 31, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3797 ∧
    (⟨26, 39, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨30, 31, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3801 :
    (⟨26, 38, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3801 ∧
    (⟨29, 32, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3801 ∧
    (⟨26, 38, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨29, 32, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3805 :
    (⟨21, 40, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3805 ∧
    (⟨22, 36, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3805 ∧
    (⟨21, 40, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 36, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3809 :
    (⟨26, 37, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3809 ∧
    (⟨14, 42, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3809 ∧
    (⟨26, 37, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 42, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3813 :
    (⟨14, 41, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3813 ∧
    (⟨4, 41, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 3813 ∧
    (⟨14, 41, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 41, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3817 :
    (⟨35, 36, 36⟩ : ℕ × ℕ × ℕ) ∈ reps 3817 ∧
    (⟨17, 42, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3817 ∧
    (⟨35, 36, 36⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 42, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3821 :
    (⟨34, 36, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3821 ∧
    (⟨26, 36, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3821 ∧
    (⟨34, 36, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 36, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3825 :
    (⟨34, 35, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3825 ∧
    (⟨17, 40, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3825 ∧
    (⟨34, 35, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 40, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3829 :
    (⟨33, 36, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3829 ∧
    (⟨18, 36, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 3829 ∧
    (⟨33, 36, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 36, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3833 :
    (⟨34, 34, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3833 ∧
    (⟨25, 38, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3833 ∧
    (⟨34, 34, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 38, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3837 :
    (⟨32, 37, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3837 ∧
    (⟨26, 35, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3837 ∧
    (⟨32, 37, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 35, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3841 :
    (⟨32, 36, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3841 ∧
    (⟨24, 31, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 3841 ∧
    (⟨32, 36, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 31, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3845 :
    (⟨33, 34, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3845 ∧
    (⟨20, 41, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3845 ∧
    (⟨33, 34, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 41, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3849 :
    (⟨31, 38, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3849 ∧
    (⟨32, 35, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3849 ∧
    (⟨31, 38, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨32, 35, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3853 :
    (⟨8, 42, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3853 ∧
    (⟨21, 36, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 3853 ∧
    (⟨8, 42, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 36, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3857 :
    (⟨31, 36, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3857 ∧
    (⟨24, 40, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3857 ∧
    (⟨31, 36, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 40, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3861 :
    (⟨32, 34, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3861 ∧
    (⟨28, 31, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 3861 ∧
    (⟨32, 34, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨28, 31, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3865 :
    (⟨30, 38, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3865 ∧
    (⟨18, 25, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 3865 ∧
    (⟨30, 38, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 25, 54⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3869 :
    (⟨30, 37, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3869 ∧
    (⟨24, 38, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3869 ∧
    (⟨30, 37, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 38, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3873 :
    (⟨16, 41, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3873 ∧
    (⟨1, 44, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3873 ∧
    (⟨16, 41, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 44, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3877 :
    (⟨30, 36, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3877 ∧
    (⟨32, 33, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3877 ∧
    (⟨30, 36, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨32, 33, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3881 :
    (⟨31, 34, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3881 ∧
    (⟨24, 37, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3881 ∧
    (⟨31, 34, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 37, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3885 :
    (⟨29, 38, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3885 ∧
    (⟨10, 43, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3885 ∧
    (⟨29, 38, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 43, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3889 :
    (⟨30, 35, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3889 ∧
    (⟨19, 42, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3889 ∧
    (⟨30, 35, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 42, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3893 :
    (⟨23, 40, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3893 ∧
    (⟨16, 39, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 3893 ∧
    (⟨23, 40, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨16, 39, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3897 :
    (⟨32, 32, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3897 ∧
    (⟨19, 40, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3897 ∧
    (⟨32, 32, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 40, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3901 :
    (⟨29, 36, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3901 ∧
    (⟨21, 34, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 3901 ∧
    (⟨29, 36, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 34, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3905 :
    (⟨28, 39, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3905 ∧
    (⟨30, 34, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3905 ∧
    (⟨28, 39, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨30, 34, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3909 :
    (⟨28, 38, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3909 ∧
    (⟨23, 38, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3909 ∧
    (⟨28, 38, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 38, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3913 :
    (⟨3, 40, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 3913 ∧
    (⟨18, 33, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 3913 ∧
    (⟨3, 40, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 33, 50⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3917 :
    (⟨28, 37, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3917 ∧
    (⟨24, 35, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 3917 ∧
    (⟨28, 37, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 35, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3921 :
    (⟨31, 32, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3921 ∧
    (⟨7, 44, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3921 ∧
    (⟨31, 32, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 44, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3925 :
    (⟨30, 33, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3925 ∧
    (⟨15, 42, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3925 ∧
    (⟨30, 33, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 42, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3929 :
    (⟨27, 40, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3929 ∧
    (⟨22, 41, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3929 ∧
    (⟨27, 40, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 41, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3933 :
    (⟨22, 40, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3933 ∧
    (⟨29, 34, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3933 ∧
    (⟨22, 40, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨29, 34, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3937 :
    (⟨27, 38, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3937 ∧
    (⟨18, 42, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3937 ∧
    (⟨27, 38, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 42, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3941 :
    (⟨22, 39, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3941 ∧
    (⟨18, 41, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3941 ∧
    (⟨22, 39, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 41, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3945 :
    (⟨28, 35, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3945 ∧
    (⟨10, 38, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 3945 ∧
    (⟨28, 35, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 38, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3949 :
    (⟨30, 32, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3949 ∧
    (⟨18, 40, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3949 ∧
    (⟨30, 32, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 40, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3953 :
    (⟨9, 44, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3953 ∧
    (⟨22, 38, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3953 ∧
    (⟨9, 44, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 38, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3957 :
    (⟨26, 40, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3957 ∧
    (⟨20, 34, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 3957 ∧
    (⟨26, 40, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 34, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3961 :
    (⟨36, 36, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3961 ∧
    (⟨26, 39, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3961 ∧
    (⟨36, 36, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 39, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3965 :
    (⟨35, 36, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3965 ∧
    (⟨28, 34, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3965 ∧
    (⟨35, 36, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨28, 34, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3969 :
    (⟨34, 37, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3969 ∧
    (⟨26, 38, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3969 ∧
    (⟨34, 37, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 38, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3973 :
    (⟨34, 36, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3973 ∧
    (⟨15, 38, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 3973 ∧
    (⟨34, 36, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 38, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3977 :
    (⟨33, 38, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 3977 ∧
    (⟨21, 40, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3977 ∧
    (⟨33, 38, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 40, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3981 :
    (⟨34, 35, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3981 ∧
    (⟨26, 37, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 3981 ∧
    (⟨34, 35, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 37, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3985 :
    (⟨33, 36, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3985 ∧
    (⟨14, 42, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3985 ∧
    (⟨33, 36, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 42, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3989 :
    (⟨32, 38, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3989 ∧
    (⟨25, 40, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 3989 ∧
    (⟨32, 38, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 40, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3993 :
    (⟨32, 37, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 3993 ∧
    (⟨34, 34, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3993 ∧
    (⟨32, 37, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨34, 34, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3997 :
    (⟨26, 36, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3997 ∧
    (⟨6, 44, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3997 ∧
    (⟨26, 36, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 44, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4001 :
    (⟨32, 36, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4001 ∧
    (⟨27, 34, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4001 ∧
    (⟨32, 36, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 34, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4005 :
    (⟨31, 38, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 4005 ∧
    (⟨25, 38, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4005 ∧
    (⟨31, 38, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 38, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4009 :
    (⟨33, 34, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4009 ∧
    (⟨30, 30, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4009 ∧
    (⟨33, 34, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨30, 30, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4013 :
    (⟨32, 35, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4013 ∧
    (⟨20, 42, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4013 ∧
    (⟨32, 35, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 42, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4017 :
    (⟨20, 41, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4017 ∧
    (⟨26, 35, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4017 ∧
    (⟨20, 41, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 35, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4021 :
    (⟨30, 39, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 4021 ∧
    (⟨31, 36, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4021 ∧
    (⟨30, 39, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨31, 36, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4025 :
    (⟨30, 38, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4025 ∧
    (⟨24, 40, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4025 ∧
    (⟨30, 38, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 40, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4029 :
    (⟨32, 34, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4029 ∧
    (⟨8, 43, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4029 ∧
    (⟨32, 34, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 43, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4033 :
    (⟨30, 37, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4033 ∧
    (⟨24, 39, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4033 ∧
    (⟨30, 37, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 39, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4037 :
    (⟨25, 36, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4037 ∧
    (⟨20, 39, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4037 ∧
    (⟨25, 36, 46⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 39, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4041 :
    (⟨29, 40, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 4041 ∧
    (⟨16, 43, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4041 ∧
    (⟨29, 40, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨16, 43, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4045 :
    (⟨30, 36, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4045 ∧
    (⟨24, 38, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4045 ∧
    (⟨30, 36, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 38, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4049 :
    (⟨29, 38, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4049 ∧
    (⟨32, 33, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4049 ∧
    (⟨29, 38, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨32, 33, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4053 :
    (⟨31, 34, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4053 ∧
    (⟨16, 41, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4053 ∧
    (⟨31, 34, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨16, 41, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4057 :
    (⟨23, 42, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4057 ∧
    (⟨27, 32, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4057 ∧
    (⟨23, 42, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 32, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4061 :
    (⟨30, 35, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4061 ∧
    (⟨19, 42, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4061 ∧
    (⟨30, 35, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 42, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4065 :
    (⟨28, 40, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4065 ∧
    (⟨23, 40, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4065 ∧
    (⟨28, 40, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 40, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4069 :
    (⟨28, 39, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4069 ∧
    (⟨26, 33, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4069 ∧
    (⟨28, 39, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 33, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4073 :
    (⟨29, 36, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4073 ∧
    (⟨32, 32, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4073 ∧
    (⟨29, 36, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨32, 32, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4077 :
    (⟨28, 38, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4077 ∧
    (⟨19, 40, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4077 ∧
    (⟨28, 38, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 40, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4081 :
    (⟨30, 34, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4081 ∧
    (⟨24, 36, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4081 ∧
    (⟨30, 34, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 36, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4085 :
    (⟨25, 34, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4085 ∧
    (⟨10, 41, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4085 ∧
    (⟨25, 34, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 41, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4089 :
    (⟨28, 37, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4089 ∧
    (⟨23, 38, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4089 ∧
    (⟨28, 37, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 38, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4093 :
    (⟨27, 40, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4093 ∧
    (⟨5, 42, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4093 ∧
    (⟨27, 40, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 42, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4097 :
    (⟨22, 42, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4097 ∧
    (⟨15, 44, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4097 ∧
    (⟨22, 42, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 44, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4101 :
    (⟨22, 41, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4101 ∧
    (⟨31, 32, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4101 ∧
    (⟨22, 41, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨31, 32, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4105 :
    (⟨28, 36, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4105 ∧
    (⟨12, 44, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4105 ∧
    (⟨28, 36, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨12, 44, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4109 :
    (⟨36, 37, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 4109 ∧
    (⟨27, 38, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4109 ∧
    (⟨36, 37, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 38, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4113 :
    (⟨35, 38, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 4113 ∧
    (⟨29, 34, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4113 ∧
    (⟨35, 38, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨29, 34, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4117 :
    (⟨12, 42, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4117 ∧
    (⟨7, 42, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4117 ∧
    (⟨12, 42, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 42, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4121 :
    (⟨34, 38, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 4121 ∧
    (⟨35, 36, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 4121 ∧
    (⟨34, 38, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨35, 36, 40⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4125 :
    (⟨34, 37, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 4125 ∧
    (⟨26, 40, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4125 ∧
    (⟨34, 37, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 40, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4129 :
    (⟨23, 36, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4129 ∧
    (⟨15, 40, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4129 ∧
    (⟨23, 36, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 40, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4133 :
    (⟨33, 38, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 4133 ∧
    (⟨34, 36, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4133 ∧
    (⟨33, 38, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨34, 36, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4137 :
    (⟨22, 38, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4137 ∧
    (⟨26, 31, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4137 ∧
    (⟨22, 38, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 31, 50⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4141 :
    (⟨21, 42, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4141 ∧
    (⟨27, 36, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4141 ∧
    (⟨21, 42, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 36, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4145 :
    (⟨32, 39, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 4145 ∧
    (⟨34, 35, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4145 ∧
    (⟨32, 39, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨34, 35, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4149 :
    (⟨32, 38, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4149 ∧
    (⟨28, 34, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4149 ∧
    (⟨32, 38, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨28, 34, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4153 :
    (⟨25, 42, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4153 ∧
    (⟨16, 36, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4153 ∧
    (⟨25, 42, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨16, 36, 51⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4157 :
    (⟨32, 37, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4157 ∧
    (⟨14, 44, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4157 ∧
    (⟨32, 37, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 44, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4161 :
    (⟨31, 40, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 4161 ∧
    (⟨34, 34, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4161 ∧
    (⟨31, 40, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨34, 34, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4165 :
    (⟨30, 31, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4165 ∧
    (⟨24, 33, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4165 ∧
    (⟨30, 31, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 33, 50⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4169 :
    (⟨31, 38, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4169 ∧
    (⟨32, 36, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4169 ∧
    (⟨31, 38, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨32, 36, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4173 :
    (⟨11, 44, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4173 ∧
    (⟨10, 37, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4173 ∧
    (⟨11, 44, 46⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 37, 52⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4177 :
    (⟨6, 45, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4177 ∧
    (⟨28, 33, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4177 ∧
    (⟨6, 45, 46⟩ : ℕ × ℕ × ℕ) ≠ ⟨28, 33, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4181 :
    (⟨30, 40, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4181 ∧
    (⟨33, 34, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4181 ∧
    (⟨30, 40, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨33, 34, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4185 :
    (⟨32, 35, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4185 ∧
    (⟨20, 43, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4185 ∧
    (⟨32, 35, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 43, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4189 :
    (⟨24, 42, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4189 ∧
    (⟨20, 42, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4189 ∧
    (⟨24, 42, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 42, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4193 :
    (⟨30, 38, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4193 ∧
    (⟨31, 36, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4193 ∧
    (⟨30, 38, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨31, 36, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4197 :
    (⟨20, 41, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4197 ∧
    (⟨14, 40, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4197 ∧
    (⟨20, 41, 46⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 40, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4201 :
    (⟨24, 40, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4201 ∧
    (⟨30, 30, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4201 ∧
    (⟨24, 40, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨30, 30, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4205 :
    (⟨29, 40, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4205 ∧
    (⟨30, 37, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4205 ∧
    (⟨29, 40, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨30, 37, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4209 :
    (⟨20, 40, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4209 ∧
    (⟨8, 44, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4209 ∧
    (⟨20, 40, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 44, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4213 :
    (⟨24, 39, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4213 ∧
    (⟨1, 36, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4213 ∧
    (⟨24, 39, 46⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 36, 54⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4217 :
    (⟨16, 44, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4217 ∧
    (⟨8, 43, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4217 ∧
    (⟨16, 44, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 43, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4221 :
    (⟨29, 38, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4221 ∧
    (⟨16, 43, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4221 ∧
    (⟨29, 38, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨16, 43, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4225 :
    (⟨25, 36, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4225 ∧
    (⟨20, 39, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4225 ∧
    (⟨25, 36, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 39, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4229 :
    (⟨28, 41, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4229 ∧
    (⟨23, 42, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4229 ∧
    (⟨28, 41, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 42, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4233 :
    (⟨28, 40, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4233 ∧
    (⟨19, 44, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4233 ∧
    (⟨28, 40, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 44, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4237 :
    (⟨13, 42, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4237 ∧
    (⟨21, 36, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4237 ∧
    (⟨13, 42, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 36, 50⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4241 :
    (⟨28, 39, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4241 ∧
    (⟨30, 35, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4241 ∧
    (⟨28, 39, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨30, 35, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4245 :
    (⟨23, 40, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4245 ∧
    (⟨10, 44, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4245 ∧
    (⟨23, 40, 46⟩ : ℕ × ℕ × ℕ) ≠ ⟨10, 44, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4249 :
    (⟨24, 37, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4249 ∧
    (⟨3, 44, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4249 ∧
    (⟨24, 37, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 44, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4253 :
    (⟨28, 38, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4253 ∧
    (⟨29, 36, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4253 ∧
    (⟨28, 38, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨29, 36, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4257 :
    (⟨37, 38, 38⟩ : ℕ × ℕ × ℕ) ∈ reps 4257 ∧
    (⟨5, 46, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4257 ∧
    (⟨37, 38, 38⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 46, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4261 :
    (⟨36, 38, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 4261 ∧
    (⟨6, 39, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4261 ∧
    (⟨36, 38, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨6, 39, 52⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4265 :
    (⟨36, 37, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 4265 ∧
    (⟨27, 40, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4265 ∧
    (⟨36, 37, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 40, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4269 :
    (⟨35, 38, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 4269 ∧
    (⟨22, 43, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4269 ∧
    (⟨35, 38, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 43, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4273 :
    (⟨36, 36, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4273 ∧
    (⟨22, 42, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4273 ∧
    (⟨36, 36, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 42, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4277 :
    (⟨34, 39, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 4277 ∧
    (⟨15, 44, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4277 ∧
    (⟨34, 39, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 44, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4281 :
    (⟨34, 38, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4281 ∧
    (⟨22, 41, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4281 ∧
    (⟨34, 38, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 41, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4285 :
    (⟨35, 36, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4285 ∧
    (⟨18, 44, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4285 ∧
    (⟨35, 36, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 44, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4289 :
    (⟨33, 40, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 4289 ∧
    (⟨34, 37, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4289 ∧
    (⟨33, 40, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨34, 37, 42⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4293 :
    (⟨26, 41, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4293 ∧
    (⟨22, 40, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4293 ∧
    (⟨26, 41, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 40, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4297 :
    (⟨33, 38, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4297 ∧
    (⟨18, 42, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4297 ∧
    (⟨33, 38, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 42, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4301 :
    (⟨34, 36, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4301 ∧
    (⟨26, 40, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4301 ∧
    (⟨34, 36, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 40, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4305 :
    (⟨32, 40, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4305 ∧
    (⟨19, 38, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4305 ∧
    (⟨32, 40, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 38, 50⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4309 :
    (⟨32, 39, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4309 ∧
    (⟨22, 39, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4309 ∧
    (⟨32, 39, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 39, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4313 :
    (⟨21, 44, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4313 ∧
    (⟨26, 39, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4313 ∧
    (⟨21, 44, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 39, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4317 :
    (⟨32, 38, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4317 ∧
    (⟨34, 35, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4317 ∧
    (⟨32, 38, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨34, 35, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4321 :
    (⟨33, 36, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4321 ∧
    (⟨21, 42, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4321 ∧
    (⟨33, 36, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 42, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4325 :
    (⟨31, 40, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4325 ∧
    (⟨25, 42, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4325 ∧
    (⟨31, 40, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 42, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4329 :
    (⟨32, 37, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4329 ∧
    (⟨26, 38, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4329 ∧
    (⟨32, 37, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 38, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4333 :
    (⟨2, 45, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4333 ∧
    (⟨24, 34, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4333 ∧
    (⟨2, 45, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 34, 51⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4337 :
    (⟨34, 34, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4337 ∧
    (⟨14, 45, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4337 ∧
    (⟨34, 34, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 45, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4341 :
    (⟨31, 38, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4341 ∧
    (⟨25, 40, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4341 ∧
    (⟨31, 38, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 40, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4345 :
    (⟨30, 41, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4345 ∧
    (⟨32, 36, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4345 ∧
    (⟨30, 41, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨32, 36, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4349 :
    (⟨30, 40, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4349 ∧
    (⟨26, 37, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4349 ∧
    (⟨30, 40, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 37, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4353 :
    (⟨11, 46, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4353 ∧
    (⟨4, 44, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4353 ∧
    (⟨11, 46, 46⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 44, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4357 :
    (⟨30, 39, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4357 ∧
    (⟨17, 42, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4357 ∧
    (⟨30, 39, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 42, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4361 :
    (⟨24, 43, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4361 ∧
    (⟨20, 44, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4361 ∧
    (⟨24, 43, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 44, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4365 :
    (⟨32, 35, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4365 ∧
    (⟨20, 43, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4365 ∧
    (⟨32, 35, 46⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 43, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4369 :
    (⟨29, 42, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4369 ∧
    (⟨30, 38, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4369 ∧
    (⟨29, 42, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨30, 38, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4373 :
    (⟨31, 36, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4373 ∧
    (⟨24, 41, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4373 ∧
    (⟨31, 36, 46⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 41, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4377 :
    (⟨29, 40, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4377 ∧
    (⟨14, 41, 50⟩ : ℕ × ℕ × ℕ) ∈ reps 4377 ∧
    (⟨29, 40, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨14, 41, 50⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4381 :
    (⟨22, 36, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4381 ∧
    (⟨4, 42, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4381 ∧
    (⟨22, 36, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨4, 42, 51⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4385 :
    (⟨30, 37, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4385 ∧
    (⟨24, 40, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4385 ∧
    (⟨30, 37, 46⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 40, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4389 :
    (⟨32, 34, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4389 ∧
    (⟨8, 46, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4389 ∧
    (⟨32, 34, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 46, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4393 :
    (⟨8, 45, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4393 ∧
    (⟨8, 27, 60⟩ : ℕ × ℕ × ℕ) ∈ reps 4393 ∧
    (⟨8, 45, 48⟩ : ℕ × ℕ × ℕ) ≠ ⟨8, 27, 60⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4397 :
    (⟨28, 42, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4397 ∧
    (⟨16, 45, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4397 ∧
    (⟨28, 42, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨16, 45, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4401 :
    (⟨28, 41, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4401 ∧
    (⟨23, 44, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4401 ∧
    (⟨28, 41, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 44, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4405 :
    (⟨30, 36, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4405 ∧
    (⟨20, 33, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4405 ∧
    (⟨30, 36, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨20, 33, 54⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4409 :
    (⟨38, 38, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 4409 ∧
    (⟨28, 40, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4409 ∧
    (⟨38, 38, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨28, 40, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4413 :
    (⟨37, 38, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 4413 ∧
    (⟨19, 44, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4413 ∧
    (⟨37, 38, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 44, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4417 :
    (⟨36, 39, 40⟩ : ℕ × ℕ × ℕ) ∈ reps 4417 ∧
    (⟨32, 33, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4417 ∧
    (⟨36, 39, 40⟩ : ℕ × ℕ × ℕ) ≠ ⟨32, 33, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4421 :
    (⟨36, 38, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4421 ∧
    (⟨28, 39, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4421 ∧
    (⟨36, 38, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨28, 39, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4425 :
    (⟨10, 46, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4425 ∧
    (⟨11, 40, 52⟩ : ℕ × ℕ × ℕ) ∈ reps 4425 ∧
    (⟨10, 46, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 40, 52⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4429 :
    (⟨36, 37, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4429 ∧
    (⟨27, 42, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4429 ∧
    (⟨36, 37, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 42, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4433 :
    (⟨35, 38, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4433 ∧
    (⟨23, 40, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4433 ∧
    (⟨35, 38, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 40, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4437 :
    (⟨34, 40, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4437 ∧
    (⟨28, 38, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4437 ∧
    (⟨34, 40, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨28, 38, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4441 :
    (⟨34, 39, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4441 ∧
    (⟨36, 36, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4441 ∧
    (⟨34, 39, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨36, 36, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4445 :
    (⟨22, 44, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4445 ∧
    (⟨27, 40, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4445 ∧
    (⟨22, 44, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 40, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4449 :
    (⟨34, 38, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4449 ∧
    (⟨22, 43, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4449 ∧
    (⟨34, 38, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 43, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4453 :
    (⟨33, 40, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4453 ∧
    (⟨24, 31, 54⟩ : ℕ × ℕ × ℕ) ∈ reps 4453 ∧
    (⟨33, 40, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨24, 31, 54⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4457 :
    (⟨35, 36, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4457 ∧
    (⟨15, 46, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4457 ∧
    (⟨35, 36, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 46, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4461 :
    (⟨34, 37, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4461 ∧
    (⟨26, 43, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4461 ∧
    (⟨34, 37, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 43, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4465 :
    (⟨26, 42, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4465 ∧
    (⟨18, 45, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4465 ∧
    (⟨26, 42, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 45, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4469 :
    (⟨32, 41, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4469 ∧
    (⟨33, 38, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4469 ∧
    (⟨32, 41, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨33, 38, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4473 :
    (⟨32, 40, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4473 ∧
    (⟨26, 41, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4473 ∧
    (⟨32, 40, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨26, 41, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4477 :
    (⟨34, 36, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4477 ∧
    (⟨27, 38, 48⟩ : ℕ × ℕ × ℕ) ∈ reps 4477 ∧
    (⟨34, 36, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 38, 48⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4481 :
    (⟨32, 39, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4481 ∧
    (⟨28, 36, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4481 ∧
    (⟨32, 39, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨28, 36, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4485 :
    (⟨26, 40, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4485 ∧
    (⟨22, 40, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4485 ∧
    (⟨26, 40, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨22, 40, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4489 :
    (⟨31, 42, 42⟩ : ℕ × ℕ × ℕ) ∈ reps 4489 ∧
    (⟨18, 42, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4489 ∧
    (⟨31, 42, 42⟩ : ℕ × ℕ × ℕ) ≠ ⟨18, 42, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4493 :
    (⟨32, 38, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4493 ∧
    (⟨21, 44, 46⟩ : ℕ × ℕ × ℕ) ∈ reps 4493 ∧
    (⟨32, 38, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 44, 46⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4497 :
    (⟨31, 40, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4497 ∧
    (⟨25, 44, 44⟩ : ℕ × ℕ × ℕ) ∈ reps 4497 ∧
    (⟨31, 40, 44⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 44, 44⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide

private theorem not_term_block_750_769 (k : ℕ) (hlo : 750 ≤ k) (hhi : k ≤ 769) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_3001
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3005
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3009
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3013
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3017
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3021
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3025
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3029
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3033
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3037
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3041
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3045
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3049
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3053
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3057
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3061
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3065
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3069
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3073
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3077
    exact not_term_of_two ht hu hne
private theorem not_term_block_770_789 (k : ℕ) (hlo : 770 ≤ k) (hhi : k ≤ 789) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_3081
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3085
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3089
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3093
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3097
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3101
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3105
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3109
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3113
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3117
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3121
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3125
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3129
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3133
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3137
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3141
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3145
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3149
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3153
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3157
    exact not_term_of_two ht hu hne
private theorem not_term_block_790_809 (k : ℕ) (hlo : 790 ≤ k) (hhi : k ≤ 809) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_3161
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3165
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3169
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3173
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3177
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3181
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3185
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3189
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3193
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3197
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3201
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3205
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3209
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3213
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3217
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3221
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3225
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3229
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3233
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3237
    exact not_term_of_two ht hu hne
private theorem not_term_block_810_829 (k : ℕ) (hlo : 810 ≤ k) (hhi : k ≤ 829) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_3241
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3245
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3249
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3253
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3257
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3261
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3265
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3269
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3273
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3277
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3281
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3285
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3289
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3293
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3297
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3301
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3305
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3309
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3313
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3317
    exact not_term_of_two ht hu hne
private theorem not_term_block_830_849 (k : ℕ) (hlo : 830 ≤ k) (hhi : k ≤ 849) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_3321
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3325
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3329
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3333
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3337
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3341
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3345
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3349
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3353
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3357
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3361
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3365
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3369
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3373
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3377
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3381
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3385
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3389
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3393
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3397
    exact not_term_of_two ht hu hne
private theorem not_term_block_850_869 (k : ℕ) (hlo : 850 ≤ k) (hhi : k ≤ 869) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_3401
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3405
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3409
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3413
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3417
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3421
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3425
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3429
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3433
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3437
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3441
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3445
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3449
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3453
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3457
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3461
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3465
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3469
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3473
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3477
    exact not_term_of_two ht hu hne
private theorem not_term_block_870_889 (k : ℕ) (hlo : 870 ≤ k) (hhi : k ≤ 889) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_3481
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3485
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3489
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3493
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3497
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3501
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3505
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3509
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3513
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3517
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3521
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3525
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3529
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3533
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3537
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3541
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3545
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3549
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3553
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3557
    exact not_term_of_two ht hu hne
private theorem not_term_block_890_909 (k : ℕ) (hlo : 890 ≤ k) (hhi : k ≤ 909) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_3561
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3565
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3569
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3573
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3577
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3581
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3585
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3589
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3593
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3597
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3601
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3605
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3609
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3613
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3617
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3621
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3625
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3629
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3633
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3637
    exact not_term_of_two ht hu hne
private theorem not_term_block_910_929 (k : ℕ) (hlo : 910 ≤ k) (hhi : k ≤ 929) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_3641
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3645
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3649
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3653
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3657
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3661
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3665
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3669
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3673
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3677
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3681
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3685
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3689
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3693
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3697
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3701
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3705
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3709
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3713
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3717
    exact not_term_of_two ht hu hne
private theorem not_term_block_930_949 (k : ℕ) (hlo : 930 ≤ k) (hhi : k ≤ 949) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_3721
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3725
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3729
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3733
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3737
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3741
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3745
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3749
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3753
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3757
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3761
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3765
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3769
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3773
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3777
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3781
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3785
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3789
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3793
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3797
    exact not_term_of_two ht hu hne
private theorem not_term_block_950_969 (k : ℕ) (hlo : 950 ≤ k) (hhi : k ≤ 969) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_3801
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3805
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3809
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3813
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3817
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3821
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3825
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3829
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3833
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3837
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3841
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3845
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3849
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3853
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3857
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3861
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3865
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3869
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3873
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3877
    exact not_term_of_two ht hu hne
private theorem not_term_block_970_989 (k : ℕ) (hlo : 970 ≤ k) (hhi : k ≤ 989) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_3881
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3885
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3889
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3893
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3897
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3901
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3905
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3909
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3913
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3917
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3921
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3925
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3929
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3933
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3937
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3941
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3945
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3949
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3953
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3957
    exact not_term_of_two ht hu hne
private theorem not_term_block_990_1009 (k : ℕ) (hlo : 990 ≤ k) (hhi : k ≤ 1009) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_3961
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3965
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3969
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3973
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3977
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3981
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3985
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3989
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3993
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3997
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4001
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4005
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4009
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4013
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4017
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4021
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4025
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4029
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4033
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4037
    exact not_term_of_two ht hu hne
private theorem not_term_block_1010_1029 (k : ℕ) (hlo : 1010 ≤ k) (hhi : k ≤ 1029) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_4041
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4045
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4049
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4053
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4057
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4061
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4065
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4069
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4073
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4077
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4081
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4085
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4089
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4093
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4097
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4101
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4105
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4109
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4113
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4117
    exact not_term_of_two ht hu hne
private theorem not_term_block_1030_1049 (k : ℕ) (hlo : 1030 ≤ k) (hhi : k ≤ 1049) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_4121
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4125
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4129
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4133
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4137
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4141
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4145
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4149
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4153
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4157
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4161
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4165
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4169
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4173
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4177
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4181
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4185
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4189
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4193
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4197
    exact not_term_of_two ht hu hne
private theorem not_term_block_1050_1069 (k : ℕ) (hlo : 1050 ≤ k) (hhi : k ≤ 1069) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_4201
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4205
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4209
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4213
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4217
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4221
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4225
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4229
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4233
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4237
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4241
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4245
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4249
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4253
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4257
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4261
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4265
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4269
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4273
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4277
    exact not_term_of_two ht hu hne
private theorem not_term_block_1070_1089 (k : ℕ) (hlo : 1070 ≤ k) (hhi : k ≤ 1089) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_4281
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4285
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4289
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4293
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4297
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4301
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4305
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4309
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4313
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4317
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4321
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4325
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4329
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4333
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4337
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4341
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4345
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4349
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4353
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4357
    exact not_term_of_two ht hu hne
private theorem not_term_block_1090_1109 (k : ℕ) (hlo : 1090 ≤ k) (hhi : k ≤ 1109) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_4361
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4365
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4369
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4373
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4377
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4381
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4385
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4389
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4393
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4397
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4401
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4405
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4409
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4413
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4417
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4421
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4425
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4429
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4433
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4437
    exact not_term_of_two ht hu hne
private theorem not_term_block_1110_1124 (k : ℕ) (hlo : 1110 ≤ k) (hhi : k ≤ 1124) :
    ¬ IsTerm (4 * k + 1) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_4441
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4445
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4449
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4453
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4457
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4461
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4465
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4469
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4473
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4477
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4481
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4485
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4489
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4493
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4497
    exact not_term_of_two ht hu hne

private theorem not_term_of_range {n : ℕ} (hn : 3000 < n) (hN : n ≤ 4500) (hr : n % 4 = 1) :
    ¬ IsTerm n := by
  have heq : n = 4 * (n / 4) + 1 := by omega
  have hlo : 750 ≤ n / 4 := by omega
  have hhi : n / 4 ≤ 1124 := by omega
  generalize hq : n / 4 = k
  have heqk : n = 4 * k + 1 := by omega
  have hlok : 750 ≤ k := by omega
  have hhik : k ≤ 1124 := by omega
  subst n
  rcases Nat.lt_or_ge k 770 with hcut770 | hcut770
  · exact not_term_block_750_769 k hlok (Nat.lt_succ_iff.mp hcut770)
  rcases Nat.lt_or_ge k 790 with hcut790 | hcut790
  · exact not_term_block_770_789 k hcut770 (Nat.lt_succ_iff.mp hcut790)
  rcases Nat.lt_or_ge k 810 with hcut810 | hcut810
  · exact not_term_block_790_809 k hcut790 (Nat.lt_succ_iff.mp hcut810)
  rcases Nat.lt_or_ge k 830 with hcut830 | hcut830
  · exact not_term_block_810_829 k hcut810 (Nat.lt_succ_iff.mp hcut830)
  rcases Nat.lt_or_ge k 850 with hcut850 | hcut850
  · exact not_term_block_830_849 k hcut830 (Nat.lt_succ_iff.mp hcut850)
  rcases Nat.lt_or_ge k 870 with hcut870 | hcut870
  · exact not_term_block_850_869 k hcut850 (Nat.lt_succ_iff.mp hcut870)
  rcases Nat.lt_or_ge k 890 with hcut890 | hcut890
  · exact not_term_block_870_889 k hcut870 (Nat.lt_succ_iff.mp hcut890)
  rcases Nat.lt_or_ge k 910 with hcut910 | hcut910
  · exact not_term_block_890_909 k hcut890 (Nat.lt_succ_iff.mp hcut910)
  rcases Nat.lt_or_ge k 930 with hcut930 | hcut930
  · exact not_term_block_910_929 k hcut910 (Nat.lt_succ_iff.mp hcut930)
  rcases Nat.lt_or_ge k 950 with hcut950 | hcut950
  · exact not_term_block_930_949 k hcut930 (Nat.lt_succ_iff.mp hcut950)
  rcases Nat.lt_or_ge k 970 with hcut970 | hcut970
  · exact not_term_block_950_969 k hcut950 (Nat.lt_succ_iff.mp hcut970)
  rcases Nat.lt_or_ge k 990 with hcut990 | hcut990
  · exact not_term_block_970_989 k hcut970 (Nat.lt_succ_iff.mp hcut990)
  rcases Nat.lt_or_ge k 1010 with hcut1010 | hcut1010
  · exact not_term_block_990_1009 k hcut990 (Nat.lt_succ_iff.mp hcut1010)
  rcases Nat.lt_or_ge k 1030 with hcut1030 | hcut1030
  · exact not_term_block_1010_1029 k hcut1010 (Nat.lt_succ_iff.mp hcut1030)
  rcases Nat.lt_or_ge k 1050 with hcut1050 | hcut1050
  · exact not_term_block_1030_1049 k hcut1030 (Nat.lt_succ_iff.mp hcut1050)
  rcases Nat.lt_or_ge k 1070 with hcut1070 | hcut1070
  · exact not_term_block_1050_1069 k hcut1050 (Nat.lt_succ_iff.mp hcut1070)
  rcases Nat.lt_or_ge k 1090 with hcut1090 | hcut1090
  · exact not_term_block_1070_1089 k hcut1070 (Nat.lt_succ_iff.mp hcut1090)
  rcases Nat.lt_or_ge k 1110 with hcut1110 | hcut1110
  · exact not_term_block_1090_1109 k hcut1090 (Nat.lt_succ_iff.mp hcut1110)
  exact not_term_block_1110_1124 k hcut1110 hhik

/-- No term in (3000, 4500] is congruent to 1 (mod 4). -/
def H1 : Prop := ∀ n : ℕ, 3000 < n → n ≤ 4500 → n % 4 = 1 → ¬ IsTerm n

/-- No term greater than 4500 is congruent to 1 (mod 4). -/
def H2 : Prop := ∀ n : ℕ, 4500 < n → n % 4 = 1 → ¬ IsTerm n

theorem H1_holds : H1 := by
  intro n hn hN hr
  exact not_term_of_range hn hN hr

theorem main : H1 → H2 → OMA.R_oeis_a223732_R1_H2_R1.H2 := by
  intro h1 h2 n hn hr
  rcases le_or_gt n 4500 with hN | hN
  · exact h1 n hn hN hr
  · exact h2 n hN hr

end OMA.R_oeis_a223732_R1_H2_R1_H2_R1
