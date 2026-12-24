import OMAReductions.R_oeis_a007944_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a007944_R1_H2_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10151 : ∀ n : ℕ, 10151 ≤ n → n ≤ 10650 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n <;> solve
    | exact absurd x0 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 73, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 109, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 83, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 97, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10651 : ∀ n : ℕ, 10651 ≤ n → n ≤ 11150 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n <;> solve
    | exact absurd x0 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 103, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11151 : ∀ n : ℕ, 11151 ≤ n → n ≤ 11650 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n <;> solve
    | exact absurd x0 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 73, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 109, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 139, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C11651 : ∀ n : ℕ, 11651 ≤ n → n ≤ 12150 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n <;> solve
    | exact absurd x0 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 73, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 59, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12151 : ∀ n : ℕ, 12151 ≤ n → n ≤ 12650 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n <;> solve
    | exact absurd x0 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 73, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 103, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 59, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12651 : ∀ n : ℕ, 12651 ≤ n → n ≤ 13150 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n <;> solve
    | exact absurd x0 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 139, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 89, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 173, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 59, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13151 : ∀ n : ℕ, 13151 ≤ n → n ≤ 13650 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n <;> solve
    | exact absurd x0 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 151, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 59, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13651 : ∀ n : ℕ, 13651 ≤ n → n ≤ 14150 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n <;> solve
    | exact absurd x0 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 59, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14151 : ∀ n : ℕ, 14151 ≤ n → n ≤ 14650 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n <;> solve
    | exact absurd x0 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 73, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 83, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 127, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14651 : ∀ n : ℕ, 14651 ≤ n → n ≤ 15150 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n <;> solve
    | exact absurd x0 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 83, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 127, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15151 : ∀ n : ℕ, 15151 ≤ n → n ≤ 15650 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n <;> solve
    | exact absurd x0 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15651 : ∀ n : ℕ, 15651 ≤ n → n ≤ 16150 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n <;> solve
    | exact absurd x0 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 71, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 59, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C16151 : ∀ n : ℕ, 16151 ≤ n → n ≤ 16650 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n <;> solve
    | exact absurd x0 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 139, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 59, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C16651 : ∀ n : ℕ, 16651 ≤ n → n ≤ 17150 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n <;> solve
    | exact absurd x0 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 59, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C17151 : ∀ n : ℕ, 17151 ≤ n → n ≤ 17650 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n <;> solve
    | exact absurd x0 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 59, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C17651 : ∀ n : ℕ, 17651 ≤ n → n ≤ 18150 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n <;> solve
    | exact absurd x0 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 109, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 83, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C18151 : ∀ n : ℕ, 18151 ≤ n → n ≤ 18650 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n <;> solve
    | exact absurd x0 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 97, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C18651 : ∀ n : ℕ, 18651 ≤ n → n ≤ 19150 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n <;> solve
    | exact absurd x0 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 79, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 109, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 97, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 103, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 151, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 59, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C19151 : ∀ n : ℕ, 19151 ≤ n → n ≤ 19650 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n <;> solve
    | exact absurd x0 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 71, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 109, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 83, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 59, ?_, by norm_num, by rfl⟩ <;> norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C19651 : ∀ n : ℕ, 19651 ≤ n → n ≤ 20000 → Even n → 
    ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q + r = n := by
  intro n h1 h2 x0
  interval_cases n <;> solve
    | exact absurd x0 (by decide)
    | (refine ⟨?_, 3, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 5, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 7, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 11, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 13, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 17, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 19, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 23, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 31, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 29, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 37, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 41, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 43, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 47, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 61, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 53, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 67, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 73, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 71, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 83, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 89, ?_, by norm_num, by rfl⟩ <;> norm_num)
    | (refine ⟨?_, 113, ?_, by norm_num, by rfl⟩ <;> norm_num)


end OMA.Sol_oeis_a007944_R1_H2_R1_H2_R1_H1

open OMA.Sol_oeis_a007944_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a007944_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 x0
  by_cases c10151 : n ≤ 10650
  · exact C10151 n (by omega) c10151 x0
  by_cases c10651 : n ≤ 11150
  · exact C10651 n (by omega) c10651 x0
  by_cases c11151 : n ≤ 11650
  · exact C11151 n (by omega) c11151 x0
  by_cases c11651 : n ≤ 12150
  · exact C11651 n (by omega) c11651 x0
  by_cases c12151 : n ≤ 12650
  · exact C12151 n (by omega) c12151 x0
  by_cases c12651 : n ≤ 13150
  · exact C12651 n (by omega) c12651 x0
  by_cases c13151 : n ≤ 13650
  · exact C13151 n (by omega) c13151 x0
  by_cases c13651 : n ≤ 14150
  · exact C13651 n (by omega) c13651 x0
  by_cases c14151 : n ≤ 14650
  · exact C14151 n (by omega) c14151 x0
  by_cases c14651 : n ≤ 15150
  · exact C14651 n (by omega) c14651 x0
  by_cases c15151 : n ≤ 15650
  · exact C15151 n (by omega) c15151 x0
  by_cases c15651 : n ≤ 16150
  · exact C15651 n (by omega) c15651 x0
  by_cases c16151 : n ≤ 16650
  · exact C16151 n (by omega) c16151 x0
  by_cases c16651 : n ≤ 17150
  · exact C16651 n (by omega) c16651 x0
  by_cases c17151 : n ≤ 17650
  · exact C17151 n (by omega) c17151 x0
  by_cases c17651 : n ≤ 18150
  · exact C17651 n (by omega) c17651 x0
  by_cases c18151 : n ≤ 18650
  · exact C18151 n (by omega) c18151 x0
  by_cases c18651 : n ≤ 19150
  · exact C18651 n (by omega) c18651 x0
  by_cases c19151 : n ≤ 19650
  · exact C19151 n (by omega) c19151 x0
  exact C19651 n (by omega) h2 x0
