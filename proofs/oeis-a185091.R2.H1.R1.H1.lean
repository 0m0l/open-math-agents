import OMAReductions.R_oeis_a185091_R2_H1_R1
import Mathlib

namespace OMA.Sol_oeis_a185091_R2_H1_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10002 : ∀ N : ℕ, 10002 ≤ N → N ≤ 10501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> solve
    | exact absurd x0 (by decide)
    | exact absurd x1 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 2, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 103, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10502 : ∀ N : ℕ, 10502 ≤ N → N ≤ 11001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> solve
    | exact absurd x0 (by decide)
    | exact absurd x1 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 2, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 113, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11002 : ∀ N : ℕ, 11002 ≤ N → N ≤ 11501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> solve
    | exact absurd x0 (by decide)
    | exact absurd x1 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 2, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 59, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11502 : ∀ N : ℕ, 11502 ≤ N → N ≤ 12001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> solve
    | exact absurd x0 (by decide)
    | exact absurd x1 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 2, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 73, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 83, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 103, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 107, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12002 : ∀ N : ℕ, 12002 ≤ N → N ≤ 12501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> solve
    | exact absurd x0 (by decide)
    | exact absurd x1 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 2, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 59, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 89, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12502 : ∀ N : ℕ, 12502 ≤ N → N ≤ 13001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> solve
    | exact absurd x0 (by decide)
    | exact absurd x1 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 2, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 73, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 97, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13002 : ∀ N : ℕ, 13002 ≤ N → N ≤ 13501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> solve
    | exact absurd x0 (by decide)
    | exact absurd x1 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 2, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 109, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13502 : ∀ N : ℕ, 13502 ≤ N → N ≤ 14001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> solve
    | exact absurd x0 (by decide)
    | exact absurd x1 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 2, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 73, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 83, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 71, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14002 : ∀ N : ℕ, 14002 ≤ N → N ≤ 14501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> solve
    | exact absurd x0 (by decide)
    | exact absurd x1 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 2, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 83, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 89, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 181, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14502 : ∀ N : ℕ, 14502 ≤ N → N ≤ 15001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> solve
    | exact absurd x0 (by decide)
    | exact absurd x1 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 2, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 59, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 89, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15002 : ∀ N : ℕ, 15002 ≤ N → N ≤ 15501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> solve
    | exact absurd x0 (by decide)
    | exact absurd x1 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 2, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 59, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15502 : ∀ N : ℕ, 15502 ≤ N → N ≤ 16001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> solve
    | exact absurd x0 (by decide)
    | exact absurd x1 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 2, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 97, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C16002 : ∀ N : ℕ, 16002 ≤ N → N ≤ 16501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> solve
    | exact absurd x0 (by decide)
    | exact absurd x1 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 2, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 103, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 127, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C16502 : ∀ N : ℕ, 16502 ≤ N → N ≤ 17001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> solve
    | exact absurd x0 (by decide)
    | exact absurd x1 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 2, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 73, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 59, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 89, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 103, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 71, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C17002 : ∀ N : ℕ, 17002 ≤ N → N ≤ 17501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> solve
    | exact absurd x0 (by decide)
    | exact absurd x1 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 2, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 97, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C17502 : ∀ N : ℕ, 17502 ≤ N → N ≤ 18001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> solve
    | exact absurd x0 (by decide)
    | exact absurd x1 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 2, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 73, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 59, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C18002 : ∀ N : ℕ, 18002 ≤ N → N ≤ 18501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> solve
    | exact absurd x0 (by decide)
    | exact absurd x1 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 2, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 71, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C18502 : ∀ N : ℕ, 18502 ≤ N → N ≤ 19001 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> solve
    | exact absurd x0 (by decide)
    | exact absurd x1 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 2, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 59, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 83, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 97, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 101, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C19002 : ∀ N : ℕ, 19002 ≤ N → N ≤ 19501 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> solve
    | exact absurd x0 (by decide)
    | exact absurd x1 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 2, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 73, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 109, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 131, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C19502 : ∀ N : ℕ, 19502 ≤ N → N ≤ 20000 → Odd N → ¬ 3 ∣ N → 
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  intro N h1 h2 x0 x1
  interval_cases N <;> solve
    | exact absurd x0 (by decide)
    | exact absurd x1 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 2, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 73, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 89, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 71, ?_, by norm_num, by rfl⟩ <;> norm_num)


end OMA.Sol_oeis_a185091_R2_H1_R1_H1

open OMA.Sol_oeis_a185091_R2_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a185091_R2_H1_R1.H1 := by
  intro N h1 h2 x0 x1
  by_cases c10002 : N ≤ 10501
  · exact C10002 N (by omega) c10002 x0 x1
  by_cases c10502 : N ≤ 11001
  · exact C10502 N (by omega) c10502 x0 x1
  by_cases c11002 : N ≤ 11501
  · exact C11002 N (by omega) c11002 x0 x1
  by_cases c11502 : N ≤ 12001
  · exact C11502 N (by omega) c11502 x0 x1
  by_cases c12002 : N ≤ 12501
  · exact C12002 N (by omega) c12002 x0 x1
  by_cases c12502 : N ≤ 13001
  · exact C12502 N (by omega) c12502 x0 x1
  by_cases c13002 : N ≤ 13501
  · exact C13002 N (by omega) c13002 x0 x1
  by_cases c13502 : N ≤ 14001
  · exact C13502 N (by omega) c13502 x0 x1
  by_cases c14002 : N ≤ 14501
  · exact C14002 N (by omega) c14002 x0 x1
  by_cases c14502 : N ≤ 15001
  · exact C14502 N (by omega) c14502 x0 x1
  by_cases c15002 : N ≤ 15501
  · exact C15002 N (by omega) c15002 x0 x1
  by_cases c15502 : N ≤ 16001
  · exact C15502 N (by omega) c15502 x0 x1
  by_cases c16002 : N ≤ 16501
  · exact C16002 N (by omega) c16002 x0 x1
  by_cases c16502 : N ≤ 17001
  · exact C16502 N (by omega) c16502 x0 x1
  by_cases c17002 : N ≤ 17501
  · exact C17002 N (by omega) c17002 x0 x1
  by_cases c17502 : N ≤ 18001
  · exact C17502 N (by omega) c17502 x0 x1
  by_cases c18002 : N ≤ 18501
  · exact C18002 N (by omega) c18002 x0 x1
  by_cases c18502 : N ≤ 19001
  · exact C18502 N (by omega) c18502 x0 x1
  by_cases c19002 : N ≤ 19501
  · exact C19002 N (by omega) c19002 x0 x1
  exact C19502 N (by omega) h2 x0 x1
