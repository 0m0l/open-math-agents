import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic

-- Credit: @ilakkmanoharan
-- Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA.
-- ORCID: 0009-0008-8073-5416. OpenAI Codex assisted with formalization.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/289164

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R2

open CollatzConjecture
open scoped BigOperators

/-- Finite logarithmic soundness for a distinct prefix above the starting value. -/
def H1 : Prop :=
  ∀ n k : ℕ, 0 < n →
    (∀ i < k, n ≤ collatzStep^[i] n) →
    (∀ i < k, ∀ j < k, collatzStep^[i] n = collatzStep^[j] n → i = j) →
    Real.log (collatzStep^[k] n : ℝ) - Real.log (n : ℝ) ≤
      (∑ i ∈ Finset.range k, if collatzStep^[i] n % 2 = 0 then -Real.log 2 else Real.log 3) +
        (∑ j ∈ Finset.range k, 1 / ((n + j : ℕ) : ℝ)) / 3

/-- Every orbit obeying the registered premises has a distinct prefix with negative budget. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 ≤ n →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207,
      223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479,
      487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743,
      751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007,
      1019, 1023] : List ℕ) →
    (∀ t : ℕ, n ≤ collatzStep^[t] n) →
    (∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n) →
    (∀ k t : ℕ,
      ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤ k →
      2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 0)).card ≤
      3 ^ ((Finset.range t).filter (fun i => collatzStep^[i] (n % 2 ^ k) % 2 = 1)).card) →
    (∀ t : ℕ, 0 < t →
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      5 * t < 13 * o ∧ 13 * e < 8 * t ∧ o ≤ e + 1) →
    ∃ k : ℕ, (∀ i < k, ∀ j < k, collatzStep^[i] n = collatzStep^[j] n → i = j) ∧
      (∑ i ∈ Finset.range k, if collatzStep^[i] n % 2 = 0 then -Real.log 2 else Real.log 3) +
        (∑ j ∈ Finset.range k, 1 / ((n + j : ℕ) : ℝ)) / 3 < 0

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1.H2 := by
  intro hSound hForce n hn hres hMin hUnbounded hResidues hParity
  obtain ⟨k, hDistinct, hNegative⟩ := hForce n hn hres hMin hUnbounded hResidues hParity
  have hnPos : 0 < n := lt_of_lt_of_le (by decide : 0 < 10000) hn
  have hnReal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnPos
  have hEndReal : (n : ℝ) ≤ (collatzStep^[k] n : ℝ) := by exact_mod_cast hMin k
  have hNonnegative : 0 ≤ Real.log (collatzStep^[k] n : ℝ) - Real.log (n : ℝ) :=
    sub_nonneg.mpr (Real.log_le_log hnReal hEndReal)
  have hUpper := hSound n k hnPos (fun i _ => hMin i) hDistinct
  exact (not_lt_of_ge (hNonnegative.trans hUpper)) hNegative

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R2
