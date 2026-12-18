import OMAReductions.R_oeis_a223732_R1_H2_R1
import Mathlib

/-
  Every n with 3000 < n ≤ 4500 and n ≡ 3 (mod 8) has at least two
  representations as a sum of three nonzero coprime squares, exhibited
  explicitly, so none of these n is a term.  The leftover is the same
  claim for n > 4500 congruent to 3 (mod 8).
-/

namespace OMA.R_oeis_a223732_R1_H2_R1_H1_R1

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

private theorem two_reps_3003 :
    (⟨19, 31, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3003 ∧
    (⟨23, 25, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3003 ∧
    (⟨19, 31, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 25, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3011 :
    (⟨31, 31, 33⟩ : ℕ × ℕ × ℕ) ∈ reps 3011 ∧
    (⟨23, 31, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3011 ∧
    (⟨31, 31, 33⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 31, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3019 :
    (⟨29, 33, 33⟩ : ℕ × ℕ × ℕ) ∈ reps 3019 ∧
    (⟨21, 27, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3019 ∧
    (⟨29, 33, 33⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 27, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3027 :
    (⟨29, 31, 35⟩ : ℕ × ℕ × ℕ) ∈ reps 3027 ∧
    (⟨17, 37, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3027 ∧
    (⟨29, 31, 35⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 37, 37⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3035 :
    (⟨21, 35, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3035 ∧
    (⟨17, 35, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3035 ∧
    (⟨21, 35, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 35, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3043 :
    (⟨27, 33, 35⟩ : ℕ × ℕ × ℕ) ∈ reps 3043 ∧
    (⟨1, 39, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3043 ∧
    (⟨27, 33, 35⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 39, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3051 :
    (⟨29, 29, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3051 ∧
    (⟨23, 29, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3051 ∧
    (⟨29, 29, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 29, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3059 :
    (⟨27, 31, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3059 ∧
    (⟨13, 37, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3059 ∧
    (⟨27, 31, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 37, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3067 :
    (⟨5, 39, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3067 ∧
    (⟨9, 31, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3067 ∧
    (⟨5, 39, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 31, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3075 :
    (⟨13, 35, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3075 ∧
    (⟨5, 37, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3075 ∧
    (⟨13, 35, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 37, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3083 :
    (⟨25, 33, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3083 ∧
    (⟨21, 31, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3083 ∧
    (⟨25, 33, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 31, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3091 :
    (⟨27, 29, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3091 ∧
    (⟨7, 39, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3091 ∧
    (⟨27, 29, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 39, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3099 :
    (⟨19, 37, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3099 ∧
    (⟨7, 37, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3099 ∧
    (⟨19, 37, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 37, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3107 :
    (⟨25, 31, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3107 ∧
    (⟨19, 35, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3107 ∧
    (⟨25, 31, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 35, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3115 :
    (⟨15, 37, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3115 ∧
    (⟨19, 27, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3115 ∧
    (⟨15, 37, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 27, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3123 :
    (⟨23, 35, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3123 ∧
    (⟨7, 35, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3123 ∧
    (⟨23, 35, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 35, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3131 :
    (⟨19, 33, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3131 ∧
    (⟨15, 35, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3131 ∧
    (⟨19, 33, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 35, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3139 :
    (⟨31, 33, 33⟩ : ℕ × ℕ × ℕ) ∈ reps 3139 ∧
    (⟨23, 33, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3139 ∧
    (⟨31, 33, 33⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 33, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3147 :
    (⟨31, 31, 35⟩ : ℕ × ℕ × ℕ) ∈ reps 3147 ∧
    (⟨25, 29, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3147 ∧
    (⟨31, 31, 35⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 29, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3155 :
    (⟨29, 33, 35⟩ : ℕ × ℕ × ℕ) ∈ reps 3155 ∧
    (⟨9, 35, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3155 ∧
    (⟨29, 33, 35⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 35, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3163 :
    (⟨11, 39, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3163 ∧
    (⟨15, 33, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3163 ∧
    (⟨11, 39, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 33, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3171 :
    (⟨29, 31, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3171 ∧
    (⟨23, 31, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3171 ∧
    (⟨29, 31, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 31, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3179 :
    (⟨27, 35, 35⟩ : ℕ × ℕ × ℕ) ∈ reps 3179 ∧
    (⟨21, 37, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3179 ∧
    (⟨27, 35, 35⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 37, 37⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3187 :
    (⟨27, 33, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3187 ∧
    (⟨21, 35, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3187 ∧
    (⟨27, 33, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 35, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3195 :
    (⟨17, 35, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3195 ∧
    (⟨11, 35, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3195 ∧
    (⟨17, 35, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 35, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3203 :
    (⟨29, 29, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3203 ∧
    (⟨1, 39, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3203 ∧
    (⟨29, 29, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 39, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3211 :
    (⟨27, 31, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3211 ∧
    (⟨21, 33, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3211 ∧
    (⟨27, 31, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 33, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3219 :
    (⟨25, 35, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3219 ∧
    (⟨13, 37, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3219 ∧
    (⟨25, 35, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 37, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3227 :
    (⟨5, 39, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3227 ∧
    (⟨17, 33, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3227 ∧
    (⟨5, 39, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 33, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3235 :
    (⟨25, 33, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3235 ∧
    (⟨11, 33, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3235 ∧
    (⟨25, 33, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 33, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3243 :
    (⟨13, 35, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3243 ∧
    (⟨5, 37, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3243 ∧
    (⟨13, 35, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 37, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3251 :
    (⟨19, 37, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3251 ∧
    (⟨27, 29, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3251 ∧
    (⟨19, 37, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 29, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3259 :
    (⟨3, 35, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3259 ∧
    (⟨15, 15, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 3259 ∧
    (⟨3, 35, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 15, 53⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3267 :
    (⟨23, 37, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3267 ∧
    (⟨25, 31, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3267 ∧
    (⟨23, 37, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 31, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3275 :
    (⟨31, 33, 35⟩ : ℕ × ℕ × ℕ) ∈ reps 3275 ∧
    (⟨23, 35, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3275 ∧
    (⟨31, 33, 35⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 35, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3283 :
    (⟨9, 39, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3283 ∧
    (⟨23, 27, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3283 ∧
    (⟨9, 39, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 27, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3291 :
    (⟨29, 35, 35⟩ : ℕ × ℕ × ℕ) ∈ reps 3291 ∧
    (⟨31, 31, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3291 ∧
    (⟨29, 35, 35⟩ : ℕ × ℕ × ℕ) ≠ ⟨31, 31, 37⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3299 :
    (⟨29, 33, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3299 ∧
    (⟨23, 33, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3299 ∧
    (⟨29, 33, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 33, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3307 :
    (⟨27, 27, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3307 ∧
    (⟨21, 29, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3307 ∧
    (⟨27, 27, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 29, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3315 :
    (⟨25, 29, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3315 ∧
    (⟨17, 25, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 3315 ∧
    (⟨25, 29, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 25, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3323 :
    (⟨27, 35, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3323 ∧
    (⟨29, 31, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3323 ∧
    (⟨27, 35, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨29, 31, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3331 :
    (⟨21, 37, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3331 ∧
    (⟨17, 39, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3331 ∧
    (⟨21, 37, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 39, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3339 :
    (⟨17, 37, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3339 ∧
    (⟨23, 31, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3339 ∧
    (⟨17, 37, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 31, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3347 :
    (⟨21, 35, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3347 ∧
    (⟨19, 31, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3347 ∧
    (⟨21, 35, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 31, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3355 :
    (⟨15, 27, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 3355 ∧
    (⟨15, 23, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 3355 ∧
    (⟨15, 27, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 23, 51⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3363 :
    (⟨25, 37, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3363 ∧
    (⟨29, 29, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3363 ∧
    (⟨25, 37, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨29, 29, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3371 :
    (⟨25, 35, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3371 ∧
    (⟨27, 31, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3371 ∧
    (⟨25, 35, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 31, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3379 :
    (⟨21, 33, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3379 ∧
    (⟨3, 39, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3379 ∧
    (⟨21, 33, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 39, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3387 :
    (⟨5, 41, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3387 ∧
    (⟨13, 37, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3387 ∧
    (⟨5, 41, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 37, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3395 :
    (⟨25, 33, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3395 ∧
    (⟨5, 39, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3395 ∧
    (⟨25, 33, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 39, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3403 :
    (⟨33, 33, 35⟩ : ℕ × ℕ × ℕ) ∈ reps 3403 ∧
    (⟨19, 39, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3403 ∧
    (⟨33, 33, 35⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 39, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3411 :
    (⟨31, 35, 35⟩ : ℕ × ℕ × ℕ) ∈ reps 3411 ∧
    (⟨19, 37, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3411 ∧
    (⟨31, 35, 35⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 37, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3419 :
    (⟨31, 33, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3419 ∧
    (⟨23, 37, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3419 ∧
    (⟨31, 33, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 37, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3427 :
    (⟨15, 39, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3427 ∧
    (⟨21, 31, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3427 ∧
    (⟨15, 39, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 31, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3435 :
    (⟨29, 35, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3435 ∧
    (⟨23, 35, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3435 ∧
    (⟨29, 35, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 35, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3443 :
    (⟨31, 31, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3443 ∧
    (⟨9, 41, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3443 ∧
    (⟨31, 31, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 41, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3451 :
    (⟨29, 33, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3451 ∧
    (⟨9, 39, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3451 ∧
    (⟨29, 33, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 39, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3459 :
    (⟨25, 25, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 3459 ∧
    (⟨17, 31, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 3459 ∧
    (⟨25, 25, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 31, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3467 :
    (⟨27, 37, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3467 ∧
    (⟨23, 33, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3467 ∧
    (⟨27, 37, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 33, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3475 :
    (⟨27, 35, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3475 ∧
    (⟨19, 33, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3475 ∧
    (⟨27, 35, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 33, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3483 :
    (⟨29, 31, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3483 ∧
    (⟨11, 41, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3483 ∧
    (⟨29, 31, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 41, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3491 :
    (⟨21, 37, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3491 ∧
    (⟨17, 39, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3491 ∧
    (⟨21, 37, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 39, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3499 :
    (⟨27, 33, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3499 ∧
    (⟨3, 33, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 3499 ∧
    (⟨27, 33, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 33, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3507 :
    (⟨17, 37, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3507 ∧
    (⟨13, 23, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 3507 ∧
    (⟨17, 37, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 23, 53⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3515 :
    (⟨25, 37, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3515 ∧
    (⟨21, 35, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3515 ∧
    (⟨25, 37, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 35, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3523 :
    (⟨15, 33, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 3523 ∧
    (⟨9, 29, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 3523 ∧
    (⟨15, 33, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 29, 51⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3531 :
    (⟨25, 35, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3531 ∧
    (⟨13, 41, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3531 ∧
    (⟨25, 35, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 41, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3539 :
    (⟨33, 35, 35⟩ : ℕ × ℕ × ℕ) ∈ reps 3539 ∧
    (⟨27, 31, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3539 ∧
    (⟨33, 35, 35⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 31, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3547 :
    (⟨33, 33, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3547 ∧
    (⟨1, 39, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3547 ∧
    (⟨33, 33, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 39, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3555 :
    (⟨31, 35, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3555 ∧
    (⟨5, 41, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3555 ∧
    (⟨31, 35, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 41, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3563 :
    (⟨19, 39, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3563 ∧
    (⟨25, 33, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3563 ∧
    (⟨19, 39, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 33, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3571 :
    (⟨31, 33, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3571 ∧
    (⟨23, 39, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3571 ∧
    (⟨31, 33, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 39, 39⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3579 :
    (⟨29, 37, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3579 ∧
    (⟨23, 37, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3579 ∧
    (⟨29, 37, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 37, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3587 :
    (⟨29, 35, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3587 ∧
    (⟨15, 41, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3587 ∧
    (⟨29, 35, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 41, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3595 :
    (⟨15, 39, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3595 ∧
    (⟨27, 29, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3595 ∧
    (⟨15, 39, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 29, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3603 :
    (⟨31, 31, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3603 ∧
    (⟨23, 35, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3603 ∧
    (⟨31, 31, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 35, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3611 :
    (⟨29, 33, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3611 ∧
    (⟨9, 41, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3611 ∧
    (⟨29, 33, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 41, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3619 :
    (⟨27, 37, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3619 ∧
    (⟨15, 37, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3619 ∧
    (⟨27, 37, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 37, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3627 :
    (⟨7, 37, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 3627 ∧
    (⟨1, 35, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 3627 ∧
    (⟨7, 37, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 35, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3635 :
    (⟨27, 35, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3635 ∧
    (⟨3, 35, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 3635 ∧
    (⟨27, 35, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 35, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3643 :
    (⟨21, 39, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3643 ∧
    (⟨23, 33, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3643 ∧
    (⟨21, 39, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 33, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3651 :
    (⟨17, 41, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3651 ∧
    (⟨29, 31, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3651 ∧
    (⟨17, 41, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨29, 31, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3659 :
    (⟨21, 37, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3659 ∧
    (⟨17, 39, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3659 ∧
    (⟨21, 37, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 39, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3667 :
    (⟨25, 39, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3667 ∧
    (⟨27, 33, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3667 ∧
    (⟨25, 39, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 33, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3675 :
    (⟨25, 37, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3675 ∧
    (⟨25, 29, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 3675 ∧
    (⟨25, 37, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 29, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3683 :
    (⟨33, 35, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3683 ∧
    (⟨17, 37, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3683 ∧
    (⟨33, 35, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 37, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3691 :
    (⟨21, 35, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3691 ∧
    (⟨19, 27, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 3691 ∧
    (⟨21, 35, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 27, 51⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3699 :
    (⟨31, 37, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3699 ∧
    (⟨25, 35, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3699 ∧
    (⟨31, 37, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 35, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3707 :
    (⟨31, 35, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3707 ∧
    (⟨3, 43, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3707 ∧
    (⟨31, 35, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 43, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3715 :
    (⟨27, 31, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3715 ∧
    (⟨13, 39, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3715 ∧
    (⟨27, 31, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 39, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3723 :
    (⟨19, 41, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3723 ∧
    (⟨5, 43, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3723 ∧
    (⟨19, 41, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 43, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3731 :
    (⟨29, 37, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3731 ∧
    (⟨31, 33, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3731 ∧
    (⟨29, 37, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨31, 33, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3739 :
    (⟨25, 33, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3739 ∧
    (⟨21, 33, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 3739 ∧
    (⟨25, 33, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 33, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3747 :
    (⟨29, 35, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3747 ∧
    (⟨23, 37, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3747 ∧
    (⟨29, 35, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 37, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3755 :
    (⟨15, 41, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3755 ∧
    (⟨19, 37, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3755 ∧
    (⟨15, 41, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 37, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3763 :
    (⟨15, 27, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 3763 ∧
    (⟨3, 27, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 3763 ∧
    (⟨15, 27, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 27, 55⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3771 :
    (⟨31, 31, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3771 ∧
    (⟨23, 29, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 3771 ∧
    (⟨31, 31, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 29, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3779 :
    (⟨27, 37, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3779 ∧
    (⟨29, 33, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3779 ∧
    (⟨27, 37, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨29, 33, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3787 :
    (⟨9, 41, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3787 ∧
    (⟨15, 31, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 3787 ∧
    (⟨9, 41, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 31, 51⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3795 :
    (⟨25, 31, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 3795 ∧
    (⟨19, 35, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 3795 ∧
    (⟨25, 31, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 35, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3803 :
    (⟨21, 41, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3803 ∧
    (⟨27, 35, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3803 ∧
    (⟨21, 41, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 35, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3811 :
    (⟨21, 39, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3811 ∧
    (⟨9, 39, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 3811 ∧
    (⟨21, 39, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 39, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3819 :
    (⟨35, 35, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3819 ∧
    (⟨17, 41, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3819 ∧
    (⟨35, 35, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 41, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3827 :
    (⟨33, 37, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3827 ∧
    (⟨25, 39, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3827 ∧
    (⟨33, 37, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 39, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3835 :
    (⟨33, 35, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3835 ∧
    (⟨21, 37, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3835 ∧
    (⟨33, 35, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 37, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3843 :
    (⟨25, 37, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3843 ∧
    (⟨17, 23, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 3843 ∧
    (⟨25, 37, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 23, 55⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3851 :
    (⟨31, 37, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3851 ∧
    (⟨11, 39, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 3851 ∧
    (⟨31, 37, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 39, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3859 :
    (⟨33, 33, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3859 ∧
    (⟨27, 27, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 3859 ∧
    (⟨33, 33, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 27, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3867 :
    (⟨31, 35, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3867 ∧
    (⟨13, 43, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3867 ∧
    (⟨31, 35, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 43, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3875 :
    (⟨13, 41, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3875 ∧
    (⟨1, 43, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3875 ∧
    (⟨13, 41, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 43, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3883 :
    (⟨29, 39, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3883 ∧
    (⟨3, 43, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3883 ∧
    (⟨29, 39, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 43, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3891 :
    (⟨29, 37, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3891 ∧
    (⟨23, 41, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3891 ∧
    (⟨29, 37, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 41, 41⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3899 :
    (⟨31, 33, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3899 ∧
    (⟨23, 39, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3899 ∧
    (⟨31, 33, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 39, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3907 :
    (⟨19, 39, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3907 ∧
    (⟨9, 35, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 3907 ∧
    (⟨19, 39, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 35, 51⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3915 :
    (⟨29, 35, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3915 ∧
    (⟨5, 41, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 3915 ∧
    (⟨29, 35, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 41, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3923 :
    (⟨15, 43, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3923 ∧
    (⟨23, 37, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3923 ∧
    (⟨15, 43, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 37, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3931 :
    (⟨27, 39, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3931 ∧
    (⟨15, 41, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3931 ∧
    (⟨27, 39, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 41, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3939 :
    (⟨19, 37, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 3939 ∧
    (⟨7, 41, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 3939 ∧
    (⟨19, 37, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 41, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3947 :
    (⟨27, 37, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3947 ∧
    (⟨31, 31, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3947 ∧
    (⟨27, 37, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨31, 31, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3955 :
    (⟨29, 33, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3955 ∧
    (⟨9, 43, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3955 ∧
    (⟨29, 33, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 43, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3963 :
    (⟨35, 37, 37⟩ : ℕ × ℕ × ℕ) ∈ reps 3963 ∧
    (⟨23, 35, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 3963 ∧
    (⟨35, 37, 37⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 35, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3971 :
    (⟨35, 35, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3971 ∧
    (⟨21, 41, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3971 ∧
    (⟨35, 35, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 41, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3979 :
    (⟨33, 37, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 3979 ∧
    (⟨27, 35, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 3979 ∧
    (⟨33, 37, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 35, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3987 :
    (⟨25, 41, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3987 ∧
    (⟨17, 43, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3987 ∧
    (⟨25, 41, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 43, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_3995 :
    (⟨33, 35, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 3995 ∧
    (⟨25, 39, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 3995 ∧
    (⟨33, 35, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 39, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4003 :
    (⟨31, 39, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 4003 ∧
    (⟨9, 39, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4003 ∧
    (⟨31, 39, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 39, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4011 :
    (⟨31, 37, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4011 ∧
    (⟨29, 31, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4011 ∧
    (⟨31, 37, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨29, 31, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4019 :
    (⟨25, 37, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4019 ∧
    (⟨21, 37, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4019 ∧
    (⟨25, 37, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 37, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4027 :
    (⟨33, 33, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4027 ∧
    (⟨27, 33, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4027 ∧
    (⟨33, 33, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 33, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4035 :
    (⟨31, 35, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4035 ∧
    (⟨1, 35, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4035 ∧
    (⟨31, 35, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 35, 53⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4043 :
    (⟨29, 39, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4043 ∧
    (⟨13, 43, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4043 ∧
    (⟨29, 39, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 43, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4051 :
    (⟨1, 45, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4051 ∧
    (⟨19, 33, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4051 ∧
    (⟨1, 45, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 33, 51⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4059 :
    (⟨29, 37, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4059 ∧
    (⟨23, 41, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4059 ∧
    (⟨29, 37, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 41, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4067 :
    (⟨19, 41, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4067 ∧
    (⟨3, 43, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4067 ∧
    (⟨19, 41, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 43, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4075 :
    (⟨31, 33, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4075 ∧
    (⟨23, 39, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4075 ∧
    (⟨31, 33, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 39, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4083 :
    (⟨5, 43, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4083 ∧
    (⟨29, 29, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4083 ∧
    (⟨5, 43, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨29, 29, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4091 :
    (⟨27, 41, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4091 ∧
    (⟨29, 35, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4091 ∧
    (⟨27, 41, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨29, 35, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4099 :
    (⟨27, 39, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4099 ∧
    (⟨15, 43, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4099 ∧
    (⟨27, 39, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 43, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4107 :
    (⟨23, 37, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4107 ∧
    (⟨7, 43, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4107 ∧
    (⟨23, 37, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 43, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4115 :
    (⟨35, 37, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 4115 ∧
    (⟨15, 41, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4115 ∧
    (⟨35, 37, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 41, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4123 :
    (⟨27, 37, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4123 ∧
    (⟨1, 39, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4123 ∧
    (⟨27, 37, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨1, 39, 51⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4131 :
    (⟨35, 35, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4131 ∧
    (⟨31, 31, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4131 ∧
    (⟨35, 35, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨31, 31, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4139 :
    (⟨33, 37, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4139 ∧
    (⟨21, 43, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4139 ∧
    (⟨33, 37, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 43, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4147 :
    (⟨21, 41, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4147 ∧
    (⟨15, 39, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4147 ∧
    (⟨21, 41, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨15, 39, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4155 :
    (⟨25, 41, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4155 ∧
    (⟨23, 35, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4155 ∧
    (⟨25, 41, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 35, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4163 :
    (⟨31, 39, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4163 ∧
    (⟨33, 35, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4163 ∧
    (⟨31, 39, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨33, 35, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4171 :
    (⟨25, 39, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4171 ∧
    (⟨11, 45, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4171 ∧
    (⟨25, 39, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 45, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4179 :
    (⟨31, 37, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4179 ∧
    (⟨17, 41, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4179 ∧
    (⟨31, 37, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 41, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4187 :
    (⟨25, 31, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4187 ∧
    (⟨19, 35, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4187 ∧
    (⟨25, 31, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 35, 51⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4195 :
    (⟨15, 37, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4195 ∧
    (⟨21, 27, 55⟩ : ℕ × ℕ × ℕ) ∈ reps 4195 ∧
    (⟨15, 37, 51⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 27, 55⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4203 :
    (⟨29, 41, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4203 ∧
    (⟨25, 37, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4203 ∧
    (⟨29, 41, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 37, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4211 :
    (⟨29, 39, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4211 ∧
    (⟨31, 35, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4211 ∧
    (⟨29, 39, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨31, 35, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4219 :
    (⟨13, 45, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4219 ∧
    (⟨27, 33, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4219 ∧
    (⟨13, 45, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 33, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4227 :
    (⟨23, 43, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4227 ∧
    (⟨13, 43, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4227 ∧
    (⟨23, 43, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 43, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4235 :
    (⟨29, 37, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4235 ∧
    (⟨23, 41, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4235 ∧
    (⟨29, 37, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 41, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4243 :
    (⟨3, 45, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4243 ∧
    (⟨11, 39, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4243 ∧
    (⟨3, 45, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨11, 39, 51⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4251 :
    (⟨19, 41, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4251 ∧
    (⟨25, 35, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4251 ∧
    (⟨19, 41, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 35, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4259 :
    (⟨37, 37, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 4259 ∧
    (⟨27, 41, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4259 ∧
    (⟨37, 37, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 41, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4267 :
    (⟨35, 39, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 4267 ∧
    (⟨21, 35, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4267 ∧
    (⟨35, 39, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 35, 51⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4275 :
    (⟨35, 37, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4275 ∧
    (⟨29, 35, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4275 ∧
    (⟨35, 37, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨29, 35, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4283 :
    (⟨15, 43, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4283 ∧
    (⟨7, 45, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4283 ∧
    (⟨15, 43, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 45, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4291 :
    (⟨33, 39, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4291 ∧
    (⟨27, 31, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4291 ∧
    (⟨33, 39, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 31, 51⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4299 :
    (⟨35, 35, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4299 ∧
    (⟨23, 37, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4299 ∧
    (⟨35, 35, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨23, 37, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4307 :
    (⟨33, 37, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4307 ∧
    (⟨27, 37, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4307 ∧
    (⟨33, 37, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 37, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4315 :
    (⟨21, 43, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4315 ∧
    (⟨9, 45, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4315 ∧
    (⟨21, 43, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 45, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4323 :
    (⟨31, 41, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4323 ∧
    (⟨25, 43, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4323 ∧
    (⟨31, 41, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 43, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4331 :
    (⟨31, 39, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4331 ∧
    (⟨25, 41, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4331 ∧
    (⟨31, 39, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 41, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4339 :
    (⟨33, 35, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4339 ∧
    (⟨17, 45, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4339 ∧
    (⟨33, 35, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 45, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4347 :
    (⟨17, 43, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4347 ∧
    (⟨13, 37, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4347 ∧
    (⟨17, 43, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 37, 53⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4355 :
    (⟨31, 37, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4355 ∧
    (⟨25, 39, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4355 ∧
    (⟨31, 37, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 39, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4363 :
    (⟨21, 39, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4363 ∧
    (⟨9, 41, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4363 ∧
    (⟨21, 39, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨9, 41, 51⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4371 :
    (⟨29, 41, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4371 ∧
    (⟨17, 41, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4371 ∧
    (⟨29, 41, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨17, 41, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4379 :
    (⟨27, 29, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4379 ∧
    (⟨7, 39, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4379 ∧
    (⟨27, 29, 53⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 39, 53⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4387 :
    (⟨29, 39, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4387 ∧
    (⟨33, 33, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4387 ∧
    (⟨29, 39, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨33, 33, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4395 :
    (⟨31, 35, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4395 ∧
    (⟨25, 37, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4395 ∧
    (⟨31, 35, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨25, 37, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4403 :
    (⟨23, 43, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4403 ∧
    (⟨13, 45, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4403 ∧
    (⟨23, 43, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨13, 45, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4411 :
    (⟨37, 39, 39⟩ : ℕ × ℕ × ℕ) ∈ reps 4411 ∧
    (⟨19, 45, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4411 ∧
    (⟨37, 39, 39⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 45, 45⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4419 :
    (⟨37, 37, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4419 ∧
    (⟨29, 37, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4419 ∧
    (⟨37, 37, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨29, 37, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4427 :
    (⟨35, 39, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4427 ∧
    (⟨27, 43, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4427 ∧
    (⟨35, 39, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 43, 43⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4435 :
    (⟨27, 41, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4435 ∧
    (⟨3, 45, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4435 ∧
    (⟨27, 41, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨3, 45, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4443 :
    (⟨35, 37, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4443 ∧
    (⟨5, 47, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4443 ∧
    (⟨35, 37, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨5, 47, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4451 :
    (⟨33, 41, 41⟩ : ℕ × ℕ × ℕ) ∈ reps 4451 ∧
    (⟨31, 33, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4451 ∧
    (⟨33, 41, 41⟩ : ℕ × ℕ × ℕ) ≠ ⟨31, 33, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4459 :
    (⟨33, 39, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4459 ∧
    (⟨27, 39, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4459 ∧
    (⟨33, 39, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨27, 39, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4467 :
    (⟨7, 47, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4467 ∧
    (⟨29, 35, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4467 ∧
    (⟨7, 47, 47⟩ : ℕ × ℕ × ℕ) ≠ ⟨29, 35, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4475 :
    (⟨15, 43, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4475 ∧
    (⟨7, 45, 49⟩ : ℕ × ℕ × ℕ) ∈ reps 4475 ∧
    (⟨15, 43, 49⟩ : ℕ × ℕ × ℕ) ≠ ⟨7, 45, 49⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4483 :
    (⟨33, 37, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4483 ∧
    (⟨19, 39, 51⟩ : ℕ × ℕ × ℕ) ∈ reps 4483 ∧
    (⟨33, 37, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨19, 39, 51⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4491 :
    (⟨31, 41, 43⟩ : ℕ × ℕ × ℕ) ∈ reps 4491 ∧
    (⟨29, 29, 53⟩ : ℕ × ℕ × ℕ) ∈ reps 4491 ∧
    (⟨31, 41, 43⟩ : ℕ × ℕ × ℕ) ≠ ⟨29, 29, 53⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide
private theorem two_reps_4499 :
    (⟨25, 43, 45⟩ : ℕ × ℕ × ℕ) ∈ reps 4499 ∧
    (⟨21, 43, 47⟩ : ℕ × ℕ × ℕ) ∈ reps 4499 ∧
    (⟨25, 43, 45⟩ : ℕ × ℕ × ℕ) ≠ ⟨21, 43, 47⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · decide

private theorem not_term_block_375_394 (k : ℕ) (hlo : 375 ≤ k) (hhi : k ≤ 394) :
    ¬ IsTerm (8 * k + 3) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_3003
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3011
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3019
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3027
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3035
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3043
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3051
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3059
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3067
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3075
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3083
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3091
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3099
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3107
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3115
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3123
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3131
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3139
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3147
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3155
    exact not_term_of_two ht hu hne
private theorem not_term_block_395_414 (k : ℕ) (hlo : 395 ≤ k) (hhi : k ≤ 414) :
    ¬ IsTerm (8 * k + 3) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_3163
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3171
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3179
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3187
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3195
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3203
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3211
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3219
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3227
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3235
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3243
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3251
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3259
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3267
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3275
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3283
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3291
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3299
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3307
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3315
    exact not_term_of_two ht hu hne
private theorem not_term_block_415_434 (k : ℕ) (hlo : 415 ≤ k) (hhi : k ≤ 434) :
    ¬ IsTerm (8 * k + 3) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_3323
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3331
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3339
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3347
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3355
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3363
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3371
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3379
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3387
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3395
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3403
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3411
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3419
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3427
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3435
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3443
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3451
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3459
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3467
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3475
    exact not_term_of_two ht hu hne
private theorem not_term_block_435_454 (k : ℕ) (hlo : 435 ≤ k) (hhi : k ≤ 454) :
    ¬ IsTerm (8 * k + 3) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_3483
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3491
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3499
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3507
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3515
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3523
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3531
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3539
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3547
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3555
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3563
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3571
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3579
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3587
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3595
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3603
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3611
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3619
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3627
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3635
    exact not_term_of_two ht hu hne
private theorem not_term_block_455_474 (k : ℕ) (hlo : 455 ≤ k) (hhi : k ≤ 474) :
    ¬ IsTerm (8 * k + 3) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_3643
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3651
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3659
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3667
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3675
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3683
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3691
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3699
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3707
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3715
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3723
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3731
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3739
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3747
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3755
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3763
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3771
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3779
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3787
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3795
    exact not_term_of_two ht hu hne
private theorem not_term_block_475_494 (k : ℕ) (hlo : 475 ≤ k) (hhi : k ≤ 494) :
    ¬ IsTerm (8 * k + 3) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_3803
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3811
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3819
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3827
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3835
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3843
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3851
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3859
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3867
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3875
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3883
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3891
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3899
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3907
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3915
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3923
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3931
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3939
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3947
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3955
    exact not_term_of_two ht hu hne
private theorem not_term_block_495_514 (k : ℕ) (hlo : 495 ≤ k) (hhi : k ≤ 514) :
    ¬ IsTerm (8 * k + 3) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_3963
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3971
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3979
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3987
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_3995
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4003
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4011
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4019
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4027
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4035
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4043
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4051
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4059
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4067
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4075
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4083
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4091
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4099
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4107
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4115
    exact not_term_of_two ht hu hne
private theorem not_term_block_515_534 (k : ℕ) (hlo : 515 ≤ k) (hhi : k ≤ 534) :
    ¬ IsTerm (8 * k + 3) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_4123
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4131
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4139
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4147
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4155
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4163
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4171
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4179
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4187
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4195
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4203
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4211
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4219
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4227
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4235
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4243
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4251
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4259
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4267
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4275
    exact not_term_of_two ht hu hne
private theorem not_term_block_535_554 (k : ℕ) (hlo : 535 ≤ k) (hhi : k ≤ 554) :
    ¬ IsTerm (8 * k + 3) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_4283
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4291
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4299
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4307
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4315
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4323
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4331
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4339
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4347
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4355
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4363
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4371
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4379
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4387
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4395
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4403
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4411
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4419
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4427
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4435
    exact not_term_of_two ht hu hne
private theorem not_term_block_555_562 (k : ℕ) (hlo : 555 ≤ k) (hhi : k ≤ 562) :
    ¬ IsTerm (8 * k + 3) := by
  interval_cases k
  · obtain ⟨ht, hu, hne⟩ := two_reps_4443
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4451
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4459
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4467
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4475
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4483
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4491
    exact not_term_of_two ht hu hne
  · obtain ⟨ht, hu, hne⟩ := two_reps_4499
    exact not_term_of_two ht hu hne

private theorem not_term_of_range {n : ℕ} (hn : 3000 < n) (hN : n ≤ 4500) (hr : n % 8 = 3) :
    ¬ IsTerm n := by
  have heq : n = 8 * (n / 8) + 3 := by omega
  have hlo : 375 ≤ n / 8 := by omega
  have hhi : n / 8 ≤ 562 := by omega
  generalize hq : n / 8 = k
  have heqk : n = 8 * k + 3 := by omega
  have hlok : 375 ≤ k := by omega
  have hhik : k ≤ 562 := by omega
  subst n
  rcases Nat.lt_or_ge k 395 with hcut395 | hcut395
  · exact not_term_block_375_394 k hlok (Nat.lt_succ_iff.mp hcut395)
  rcases Nat.lt_or_ge k 415 with hcut415 | hcut415
  · exact not_term_block_395_414 k hcut395 (Nat.lt_succ_iff.mp hcut415)
  rcases Nat.lt_or_ge k 435 with hcut435 | hcut435
  · exact not_term_block_415_434 k hcut415 (Nat.lt_succ_iff.mp hcut435)
  rcases Nat.lt_or_ge k 455 with hcut455 | hcut455
  · exact not_term_block_435_454 k hcut435 (Nat.lt_succ_iff.mp hcut455)
  rcases Nat.lt_or_ge k 475 with hcut475 | hcut475
  · exact not_term_block_455_474 k hcut455 (Nat.lt_succ_iff.mp hcut475)
  rcases Nat.lt_or_ge k 495 with hcut495 | hcut495
  · exact not_term_block_475_494 k hcut475 (Nat.lt_succ_iff.mp hcut495)
  rcases Nat.lt_or_ge k 515 with hcut515 | hcut515
  · exact not_term_block_495_514 k hcut495 (Nat.lt_succ_iff.mp hcut515)
  rcases Nat.lt_or_ge k 535 with hcut535 | hcut535
  · exact not_term_block_515_534 k hcut515 (Nat.lt_succ_iff.mp hcut535)
  rcases Nat.lt_or_ge k 555 with hcut555 | hcut555
  · exact not_term_block_535_554 k hcut535 (Nat.lt_succ_iff.mp hcut555)
  exact not_term_block_555_562 k hcut555 hhik

/-- No term in (3000, 4500] is congruent to 3 (mod 8). -/
def H1 : Prop := ∀ n : ℕ, 3000 < n → n ≤ 4500 → n % 8 = 3 → ¬ IsTerm n

/-- No term greater than 4500 is congruent to 3 (mod 8). -/
def H2 : Prop := ∀ n : ℕ, 4500 < n → n % 8 = 3 → ¬ IsTerm n

theorem H1_holds : H1 := by
  intro n hn hN hr
  exact not_term_of_range hn hN hr

theorem main : H1 → H2 → OMA.R_oeis_a223732_R1_H2_R1.H1 := by
  intro h1 h2 n hn hr
  rcases le_or_gt n 4500 with hN | hN
  · exact h1 n hn hN hr
  · exact h2 n hN hr

end OMA.R_oeis_a223732_R1_H2_R1_H1_R1
