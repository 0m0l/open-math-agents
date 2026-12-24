import OMAReductions.R_Gilbreath_gilbreath_conjecture_R1_H2_R2_H2_R1
import Mathlib

open Gilbreath

theorem OMA.solution : OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R2_H2_R1.H1 := by
  have hn : ∀ m k : ℕ, Nat.Prime m → Nat.count Nat.Prime m = k → Nat.nth Nat.Prime k = m := by
    intro m k hm hk
    rw [← hk]
    exact Nat.nth_count hm
  have p0 : Nat.nth Nat.Prime 0 = 2 := hn 2 0 (by norm_num) (by first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ])
  have p1 : Nat.nth Nat.Prime 1 = 3 := hn 3 1 (by norm_num) (by first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ])
  have p2 : Nat.nth Nat.Prime 2 = 5 := hn 5 2 (by norm_num) (by first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ])
  have p3 : Nat.nth Nat.Prime 3 = 7 := hn 7 3 (by norm_num) (by first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ])
  have p4 : Nat.nth Nat.Prime 4 = 11 := hn 11 4 (by norm_num) (by first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ])
  have p5 : Nat.nth Nat.Prime 5 = 13 := hn 13 5 (by norm_num) (by first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ])
  have p6 : Nat.nth Nat.Prime 6 = 17 := hn 17 6 (by norm_num) (by first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ])
  have p7 : Nat.nth Nat.Prime 7 = 19 := hn 19 7 (by norm_num) (by first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ])
  have p8 : Nat.nth Nat.Prime 8 = 23 := hn 23 8 (by norm_num) (by first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ])
  have p9 : Nat.nth Nat.Prime 9 = 29 := hn 29 9 (by norm_num) (by first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ])
  have p10 : Nat.nth Nat.Prime 10 = 31 := hn 31 10 (by norm_num) (by first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ])
  have p11 : Nat.nth Nat.Prime 11 = 37 := hn 37 11 (by norm_num) (by first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ])
  have p12 : Nat.nth Nat.Prime 12 = 41 := hn 41 12 (by norm_num) (by first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ])
  have p13 : Nat.nth Nat.Prime 13 = 43 := hn 43 13 (by norm_num) (by first | decide | rfl | simp [Nat.count_succ] | norm_num [Nat.count_succ])
  have a1_0 : d 1 0 = 1 := by
    rw [show d 1 0 = Int.natAbs ((Nat.nth Nat.Prime 1 : ℤ) - Nat.nth Nat.Prime 0) from rfl, p1, p0]
    first | decide | (norm_num; done) | rfl
  have a1_1 : d 1 1 = 2 := by
    rw [show d 1 1 = Int.natAbs ((Nat.nth Nat.Prime 2 : ℤ) - Nat.nth Nat.Prime 1) from rfl, p2, p1]
    first | decide | (norm_num; done) | rfl
  have a1_2 : d 1 2 = 2 := by
    rw [show d 1 2 = Int.natAbs ((Nat.nth Nat.Prime 3 : ℤ) - Nat.nth Nat.Prime 2) from rfl, p3, p2]
    first | decide | (norm_num; done) | rfl
  have a1_3 : d 1 3 = 4 := by
    rw [show d 1 3 = Int.natAbs ((Nat.nth Nat.Prime 4 : ℤ) - Nat.nth Nat.Prime 3) from rfl, p4, p3]
    first | decide | (norm_num; done) | rfl
  have a1_4 : d 1 4 = 2 := by
    rw [show d 1 4 = Int.natAbs ((Nat.nth Nat.Prime 5 : ℤ) - Nat.nth Nat.Prime 4) from rfl, p5, p4]
    first | decide | (norm_num; done) | rfl
  have a1_5 : d 1 5 = 4 := by
    rw [show d 1 5 = Int.natAbs ((Nat.nth Nat.Prime 6 : ℤ) - Nat.nth Nat.Prime 5) from rfl, p6, p5]
    first | decide | (norm_num; done) | rfl
  have a1_6 : d 1 6 = 2 := by
    rw [show d 1 6 = Int.natAbs ((Nat.nth Nat.Prime 7 : ℤ) - Nat.nth Nat.Prime 6) from rfl, p7, p6]
    first | decide | (norm_num; done) | rfl
  have a1_7 : d 1 7 = 4 := by
    rw [show d 1 7 = Int.natAbs ((Nat.nth Nat.Prime 8 : ℤ) - Nat.nth Nat.Prime 7) from rfl, p8, p7]
    first | decide | (norm_num; done) | rfl
  have a1_8 : d 1 8 = 6 := by
    rw [show d 1 8 = Int.natAbs ((Nat.nth Nat.Prime 9 : ℤ) - Nat.nth Nat.Prime 8) from rfl, p9, p8]
    first | decide | (norm_num; done) | rfl
  have a1_9 : d 1 9 = 2 := by
    rw [show d 1 9 = Int.natAbs ((Nat.nth Nat.Prime 10 : ℤ) - Nat.nth Nat.Prime 9) from rfl, p10, p9]
    first | decide | (norm_num; done) | rfl
  have a1_10 : d 1 10 = 6 := by
    rw [show d 1 10 = Int.natAbs ((Nat.nth Nat.Prime 11 : ℤ) - Nat.nth Nat.Prime 10) from rfl, p11, p10]
    first | decide | (norm_num; done) | rfl
  have a1_11 : d 1 11 = 4 := by
    rw [show d 1 11 = Int.natAbs ((Nat.nth Nat.Prime 12 : ℤ) - Nat.nth Nat.Prime 11) from rfl, p12, p11]
    first | decide | (norm_num; done) | rfl
  have a1_12 : d 1 12 = 2 := by
    rw [show d 1 12 = Int.natAbs ((Nat.nth Nat.Prime 13 : ℤ) - Nat.nth Nat.Prime 12) from rfl, p13, p12]
    first | decide | (norm_num; done) | rfl
  have a2_0 : d 2 0 = 1 := by
    rw [show d 2 0 = Int.natAbs ((d 1 1 : ℤ) - d 1 0) from rfl, a1_1, a1_0]
    first | decide | (norm_num; done) | rfl
  have a2_1 : d 2 1 = 0 := by
    rw [show d 2 1 = Int.natAbs ((d 1 2 : ℤ) - d 1 1) from rfl, a1_2, a1_1]
    first | decide | (norm_num; done) | rfl
  have a2_2 : d 2 2 = 2 := by
    rw [show d 2 2 = Int.natAbs ((d 1 3 : ℤ) - d 1 2) from rfl, a1_3, a1_2]
    first | decide | (norm_num; done) | rfl
  have a2_3 : d 2 3 = 2 := by
    rw [show d 2 3 = Int.natAbs ((d 1 4 : ℤ) - d 1 3) from rfl, a1_4, a1_3]
    first | decide | (norm_num; done) | rfl
  have a2_4 : d 2 4 = 2 := by
    rw [show d 2 4 = Int.natAbs ((d 1 5 : ℤ) - d 1 4) from rfl, a1_5, a1_4]
    first | decide | (norm_num; done) | rfl
  have a2_5 : d 2 5 = 2 := by
    rw [show d 2 5 = Int.natAbs ((d 1 6 : ℤ) - d 1 5) from rfl, a1_6, a1_5]
    first | decide | (norm_num; done) | rfl
  have a2_6 : d 2 6 = 2 := by
    rw [show d 2 6 = Int.natAbs ((d 1 7 : ℤ) - d 1 6) from rfl, a1_7, a1_6]
    first | decide | (norm_num; done) | rfl
  have a2_7 : d 2 7 = 2 := by
    rw [show d 2 7 = Int.natAbs ((d 1 8 : ℤ) - d 1 7) from rfl, a1_8, a1_7]
    first | decide | (norm_num; done) | rfl
  have a2_8 : d 2 8 = 4 := by
    rw [show d 2 8 = Int.natAbs ((d 1 9 : ℤ) - d 1 8) from rfl, a1_9, a1_8]
    first | decide | (norm_num; done) | rfl
  have a2_9 : d 2 9 = 4 := by
    rw [show d 2 9 = Int.natAbs ((d 1 10 : ℤ) - d 1 9) from rfl, a1_10, a1_9]
    first | decide | (norm_num; done) | rfl
  have a2_10 : d 2 10 = 2 := by
    rw [show d 2 10 = Int.natAbs ((d 1 11 : ℤ) - d 1 10) from rfl, a1_11, a1_10]
    first | decide | (norm_num; done) | rfl
  have a2_11 : d 2 11 = 2 := by
    rw [show d 2 11 = Int.natAbs ((d 1 12 : ℤ) - d 1 11) from rfl, a1_12, a1_11]
    first | decide | (norm_num; done) | rfl
  have a3_0 : d 3 0 = 1 := by
    rw [show d 3 0 = Int.natAbs ((d 2 1 : ℤ) - d 2 0) from rfl, a2_1, a2_0]
    first | decide | (norm_num; done) | rfl
  have a3_1 : d 3 1 = 2 := by
    rw [show d 3 1 = Int.natAbs ((d 2 2 : ℤ) - d 2 1) from rfl, a2_2, a2_1]
    first | decide | (norm_num; done) | rfl
  have a3_2 : d 3 2 = 0 := by
    rw [show d 3 2 = Int.natAbs ((d 2 3 : ℤ) - d 2 2) from rfl, a2_3, a2_2]
    first | decide | (norm_num; done) | rfl
  have a3_3 : d 3 3 = 0 := by
    rw [show d 3 3 = Int.natAbs ((d 2 4 : ℤ) - d 2 3) from rfl, a2_4, a2_3]
    first | decide | (norm_num; done) | rfl
  have a3_4 : d 3 4 = 0 := by
    rw [show d 3 4 = Int.natAbs ((d 2 5 : ℤ) - d 2 4) from rfl, a2_5, a2_4]
    first | decide | (norm_num; done) | rfl
  have a3_5 : d 3 5 = 0 := by
    rw [show d 3 5 = Int.natAbs ((d 2 6 : ℤ) - d 2 5) from rfl, a2_6, a2_5]
    first | decide | (norm_num; done) | rfl
  have a3_6 : d 3 6 = 0 := by
    rw [show d 3 6 = Int.natAbs ((d 2 7 : ℤ) - d 2 6) from rfl, a2_7, a2_6]
    first | decide | (norm_num; done) | rfl
  have a3_7 : d 3 7 = 2 := by
    rw [show d 3 7 = Int.natAbs ((d 2 8 : ℤ) - d 2 7) from rfl, a2_8, a2_7]
    first | decide | (norm_num; done) | rfl
  have a3_8 : d 3 8 = 0 := by
    rw [show d 3 8 = Int.natAbs ((d 2 9 : ℤ) - d 2 8) from rfl, a2_9, a2_8]
    first | decide | (norm_num; done) | rfl
  have a3_9 : d 3 9 = 2 := by
    rw [show d 3 9 = Int.natAbs ((d 2 10 : ℤ) - d 2 9) from rfl, a2_10, a2_9]
    first | decide | (norm_num; done) | rfl
  have a3_10 : d 3 10 = 0 := by
    rw [show d 3 10 = Int.natAbs ((d 2 11 : ℤ) - d 2 10) from rfl, a2_11, a2_10]
    first | decide | (norm_num; done) | rfl
  intro t ht0 ht i hi hb hv j hj
  have ht2 : t = 1 ∨ t = 2 := by norm_num at ht; omega
  rcases ht2 with rfl | rfl
  · have hi' : i ≤ 10 := by norm_num at hb; omega
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · rfl
    have h0 := hv 0 (by norm_num)
    have h1 := hv 1 (by norm_num)
    interval_cases i <;> simp only [a1_0, a1_1, a1_2, a1_3, a1_4, a1_5, a1_6, a1_7, a1_8, a1_9, a1_10, a1_11, a1_12, a2_0, a2_1, a2_2, a2_3, a2_4, a2_5, a2_6, a2_7, a2_8, a2_9, a2_10, a2_11, a3_0, a3_1, a3_2, a3_3, a3_4, a3_5, a3_6, a3_7, a3_8, a3_9, a3_10] at h0 h1 ⊢ <;> omega
  · have hi' : i ≤ 9 := by norm_num at hb; omega
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · rfl
    have h0 := hv 0 (by norm_num)
    have h1 := hv 1 (by norm_num)
    interval_cases i <;> simp only [a1_0, a1_1, a1_2, a1_3, a1_4, a1_5, a1_6, a1_7, a1_8, a1_9, a1_10, a1_11, a1_12, a2_0, a2_1, a2_2, a2_3, a2_4, a2_5, a2_6, a2_7, a2_8, a2_9, a2_10, a2_11, a3_0, a3_1, a3_2, a3_3, a3_4, a3_5, a3_6, a3_7, a3_8, a3_9, a3_10] at h0 h1 ⊢ <;> omega
