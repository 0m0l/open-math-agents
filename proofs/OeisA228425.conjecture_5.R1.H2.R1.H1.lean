import OMAReductions.R_OeisA228425_conjecture_5_R1_H2_R1
import Mathlib

open OeisA228425

/-! For each of the listed pairs with `k ≥ 4` and each `1 < n ≤ 120`, an explicit split
`n = x + y` with `p_k(x) + p_m(y)` prime (primality by `norm_num`). -/

theorem kk_ {k m n : ℕ} (x : ℕ) (h : 0 < x ∧ 0 < n - x ∧ x + (n - x) = n ∧
    Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber m (n - x)) := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num [Nat.polygonalNumber]⟩) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
    Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber m y) := ⟨x, n - x, h⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA228425_conjecture_5_R1_H2_R1.H1 := by
  intro k m hk hm n hn hN
  simp only [sunPolygonalPairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 1, kk_ 4, kk_ 4, kk_ 2, kk_ 1, kk_ 1, kk_ 4, kk_ 2, kk_ 2, kk_ 5, 
      kk_ 4, kk_ 7, kk_ 1, kk_ 1, kk_ 11, kk_ 2, kk_ 2, kk_ 1, kk_ 3, kk_ 6, kk_ 1, kk_ 4, kk_ 3, 
      kk_ 7, kk_ 1, kk_ 5, kk_ 4, kk_ 2, kk_ 1, kk_ 16, kk_ 4, kk_ 2, kk_ 1, kk_ 1, kk_ 3, kk_ 2, 
      kk_ 2, kk_ 9, kk_ 8, kk_ 11, kk_ 5, kk_ 4, kk_ 3, kk_ 2, kk_ 5, kk_ 1, kk_ 4, kk_ 10, 
      kk_ 1, kk_ 8, kk_ 7, kk_ 2, kk_ 1, kk_ 1, kk_ 3, kk_ 10, kk_ 14, kk_ 4, kk_ 3, kk_ 10, 
      kk_ 1, kk_ 4, kk_ 4, kk_ 11, kk_ 10, kk_ 5, kk_ 3, kk_ 3, kk_ 1, kk_ 1, kk_ 4, kk_ 2, 
      kk_ 10, kk_ 1, kk_ 11, kk_ 6, kk_ 9, kk_ 1, kk_ 3, kk_ 3, kk_ 1, kk_ 8, kk_ 3, kk_ 2, 
      kk_ 1, kk_ 5, kk_ 28, kk_ 3, kk_ 6, kk_ 1, kk_ 12, kk_ 2, kk_ 10, kk_ 4, kk_ 11, kk_ 14, 
      kk_ 17, kk_ 1, kk_ 4, kk_ 3, kk_ 5, kk_ 4, kk_ 4, kk_ 2, kk_ 1, kk_ 16, kk_ 4, kk_ 11, 
      kk_ 1, kk_ 1, kk_ 11, kk_ 63, kk_ 2, kk_ 4, kk_ 16, kk_ 15, kk_ 13]
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 1, kk_ 1, kk_ 4, kk_ 2, kk_ 1, kk_ 1, kk_ 8, kk_ 7, kk_ 1, kk_ 5, 
      kk_ 11, kk_ 2, kk_ 1, kk_ 8, kk_ 4, kk_ 2, kk_ 1, kk_ 4, kk_ 3, kk_ 11, kk_ 1, kk_ 1, 
      kk_ 4, kk_ 2, kk_ 1, kk_ 1, kk_ 7, kk_ 3, kk_ 2, kk_ 1, kk_ 4, kk_ 11, kk_ 2, kk_ 9, kk_ 8, 
      kk_ 2, kk_ 2, kk_ 1, kk_ 11, kk_ 6, kk_ 1, kk_ 1, kk_ 4, kk_ 2, kk_ 5, kk_ 1, kk_ 7, kk_ 7, 
      kk_ 6, kk_ 1, kk_ 4, kk_ 2, kk_ 2, kk_ 8, kk_ 11, kk_ 2, kk_ 1, kk_ 1, kk_ 4, kk_ 19, 
      kk_ 1, kk_ 28, kk_ 8, kk_ 2, kk_ 10, kk_ 1, kk_ 4, kk_ 7, kk_ 1, kk_ 1, kk_ 4, kk_ 11, 
      kk_ 1, kk_ 4, kk_ 23, kk_ 2, kk_ 13, kk_ 1, kk_ 4, kk_ 10, kk_ 29, kk_ 1, kk_ 4, kk_ 2, 
      kk_ 6, kk_ 1, kk_ 7, kk_ 2, kk_ 1, kk_ 5, kk_ 12, kk_ 2, kk_ 2, kk_ 1, kk_ 19, kk_ 7, 
      kk_ 9, kk_ 1, kk_ 7, kk_ 6, kk_ 17, kk_ 8, kk_ 7, kk_ 2, kk_ 10, kk_ 1, kk_ 4, kk_ 2, 
      kk_ 2, kk_ 28, kk_ 16, kk_ 3, kk_ 1, kk_ 4, kk_ 11, kk_ 2, kk_ 1]
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 1, kk_ 4, kk_ 4, kk_ 2, kk_ 1, kk_ 1, kk_ 3, kk_ 3, kk_ 1, kk_ 1, 
      kk_ 4, kk_ 2, kk_ 2, kk_ 1, kk_ 8, kk_ 7, kk_ 2, kk_ 1, kk_ 16, kk_ 6, kk_ 1, kk_ 1, kk_ 3, 
      kk_ 11, kk_ 1, kk_ 5, kk_ 4, kk_ 2, kk_ 2, kk_ 5, kk_ 12, kk_ 6, kk_ 1, kk_ 8, kk_ 3, 
      kk_ 2, kk_ 6, kk_ 1, kk_ 4, kk_ 3, kk_ 5, kk_ 1, kk_ 4, kk_ 14, kk_ 26, kk_ 9, kk_ 3, 
      kk_ 7, kk_ 2, kk_ 5, kk_ 19, kk_ 2, kk_ 1, kk_ 16, kk_ 4, kk_ 10, kk_ 17, kk_ 1, kk_ 7, 
      kk_ 10, kk_ 1, kk_ 12, kk_ 7, kk_ 3, kk_ 5, kk_ 5, kk_ 3, kk_ 19, kk_ 2, kk_ 8, kk_ 4, 
      kk_ 2, kk_ 1, kk_ 8, kk_ 4, kk_ 7, kk_ 2, kk_ 4, kk_ 3, kk_ 6, kk_ 10, kk_ 1, kk_ 4, 
      kk_ 38, kk_ 1, kk_ 5, kk_ 7, kk_ 6, kk_ 17, kk_ 4, kk_ 4, kk_ 2, kk_ 34, kk_ 12, kk_ 8, 
      kk_ 7, kk_ 14, kk_ 4, kk_ 4, kk_ 14, kk_ 5, kk_ 29, kk_ 7, kk_ 11, kk_ 5, kk_ 9, kk_ 28, 
      kk_ 7, kk_ 1, kk_ 9, kk_ 7, kk_ 2, kk_ 1, kk_ 16, kk_ 3, kk_ 15, kk_ 41]
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 1, kk_ 4, kk_ 4, kk_ 3, kk_ 5, kk_ 1, kk_ 3, kk_ 10, kk_ 5, kk_ 1, 
      kk_ 4, kk_ 7, kk_ 2, kk_ 4, kk_ 11, kk_ 6, kk_ 2, kk_ 4, kk_ 7, kk_ 10, kk_ 2, kk_ 13, 
      kk_ 4, kk_ 2, kk_ 1, kk_ 1, kk_ 4, kk_ 6, kk_ 1, kk_ 1, kk_ 11, kk_ 22, kk_ 5, kk_ 1, 
      kk_ 11, kk_ 2, kk_ 13, kk_ 1, kk_ 11, kk_ 11, kk_ 1, kk_ 13, kk_ 11, kk_ 2, kk_ 1, kk_ 5, 
      kk_ 28, kk_ 2, kk_ 9, kk_ 1, kk_ 11, kk_ 3, kk_ 1, kk_ 1, kk_ 3, kk_ 34, kk_ 2, kk_ 25, 
      kk_ 4, kk_ 10, kk_ 1, kk_ 4, kk_ 4, kk_ 2, kk_ 1, kk_ 4, kk_ 3, kk_ 7, kk_ 2, kk_ 16, 
      kk_ 11, kk_ 2, kk_ 10, kk_ 1, kk_ 8, kk_ 6, kk_ 13, kk_ 4, kk_ 4, kk_ 23, kk_ 1, kk_ 4, 
      kk_ 7, kk_ 10, kk_ 10, kk_ 1, kk_ 23, kk_ 6, kk_ 5, kk_ 1, kk_ 35, kk_ 43, kk_ 1, kk_ 9, 
      kk_ 8, kk_ 26, kk_ 2, kk_ 13, kk_ 8, kk_ 6, kk_ 10, kk_ 13, kk_ 3, kk_ 11, kk_ 53, kk_ 4, 
      kk_ 7, kk_ 2, kk_ 5, kk_ 5, kk_ 4, kk_ 3, kk_ 1, kk_ 1, kk_ 23, kk_ 22, kk_ 29]
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 1, kk_ 4, kk_ 4, kk_ 2, kk_ 1, kk_ 5, kk_ 3, kk_ 3, kk_ 10, kk_ 5, 
      kk_ 4, kk_ 14, kk_ 1, kk_ 1, kk_ 11, kk_ 7, kk_ 9, kk_ 4, kk_ 7, kk_ 3, kk_ 2, kk_ 9, 
      kk_ 3, kk_ 2, kk_ 25, kk_ 1, kk_ 8, kk_ 2, kk_ 2, kk_ 1, kk_ 4, kk_ 2, kk_ 29, kk_ 5, 
      kk_ 8, kk_ 22, kk_ 14, kk_ 5, kk_ 4, kk_ 30, kk_ 1, kk_ 32, kk_ 3, kk_ 10, kk_ 26, kk_ 5, 
      kk_ 8, kk_ 2, kk_ 2, kk_ 8, kk_ 11, kk_ 3, kk_ 5, kk_ 4, kk_ 8, kk_ 2, kk_ 2, kk_ 1, 
      kk_ 11, kk_ 10, kk_ 21, kk_ 9, kk_ 8, kk_ 2, kk_ 5, kk_ 16, kk_ 12, kk_ 2, kk_ 5, kk_ 1, 
      kk_ 11, kk_ 7, kk_ 2, kk_ 12, kk_ 8, kk_ 10, kk_ 13, kk_ 1, kk_ 3, kk_ 6, kk_ 10, kk_ 4, 
      kk_ 19, kk_ 7, kk_ 1, kk_ 17, kk_ 7, kk_ 2, kk_ 2, kk_ 1, kk_ 4, kk_ 2, kk_ 1, kk_ 1, 
      kk_ 11, kk_ 2, kk_ 2, kk_ 5, kk_ 7, kk_ 3, kk_ 1, kk_ 32, kk_ 7, kk_ 3, kk_ 1, kk_ 1, 
      kk_ 7, kk_ 2, kk_ 2, kk_ 20, kk_ 7, kk_ 3, kk_ 6, kk_ 5, kk_ 3, kk_ 2, kk_ 2]
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 1, kk_ 1, kk_ 4, kk_ 2, kk_ 5, kk_ 4, kk_ 3, kk_ 2, kk_ 1, kk_ 1, 
      kk_ 4, kk_ 14, kk_ 14, kk_ 1, kk_ 4, kk_ 7, kk_ 9, kk_ 20, kk_ 3, kk_ 15, kk_ 2, kk_ 4, 
      kk_ 7, kk_ 2, kk_ 1, kk_ 1, kk_ 4, kk_ 10, kk_ 9, kk_ 1, kk_ 4, kk_ 19, kk_ 2, kk_ 1, 
      kk_ 3, kk_ 11, kk_ 6, kk_ 29, kk_ 8, kk_ 3, kk_ 14, kk_ 8, kk_ 7, kk_ 2, kk_ 10, kk_ 12, 
      kk_ 8, kk_ 11, kk_ 37, kk_ 1, kk_ 4, kk_ 14, kk_ 6, kk_ 1, kk_ 4, kk_ 2, kk_ 13, kk_ 9, 
      kk_ 8, kk_ 11, kk_ 6, kk_ 1, kk_ 19, kk_ 3, kk_ 10, kk_ 4, kk_ 43, kk_ 2, kk_ 1, kk_ 1, 
      kk_ 16, kk_ 31, kk_ 2, kk_ 1, kk_ 8, kk_ 2, kk_ 13, kk_ 1, kk_ 4, kk_ 6, kk_ 2, kk_ 13, 
      kk_ 15, kk_ 19, kk_ 1, kk_ 1, kk_ 19, kk_ 2, kk_ 1, kk_ 1, kk_ 16, kk_ 6, kk_ 10, kk_ 8, 
      kk_ 4, kk_ 2, kk_ 9, kk_ 1, kk_ 8, kk_ 14, kk_ 2, kk_ 8, kk_ 7, kk_ 2, kk_ 10, kk_ 12, 
      kk_ 19, kk_ 7, kk_ 2, kk_ 16, kk_ 44, kk_ 3, kk_ 5, kk_ 4, kk_ 4, kk_ 2, kk_ 26]
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 2, kk_ 4, kk_ 4, kk_ 2, kk_ 1, kk_ 4, kk_ 3, kk_ 7, kk_ 10, kk_ 4, 
      kk_ 11, kk_ 11, kk_ 1, kk_ 4, kk_ 4, kk_ 2, kk_ 14, kk_ 4, kk_ 3, kk_ 10, kk_ 22, kk_ 8, 
      kk_ 7, kk_ 2, kk_ 6, kk_ 1, kk_ 4, kk_ 2, kk_ 14, kk_ 13, kk_ 7, kk_ 11, kk_ 2, kk_ 4, 
      kk_ 11, kk_ 14, kk_ 9, kk_ 32, kk_ 4, kk_ 3, kk_ 1, kk_ 1, kk_ 4, kk_ 10, kk_ 41, kk_ 9, 
      kk_ 4, kk_ 2, kk_ 2, kk_ 5, kk_ 7, kk_ 6, kk_ 1, kk_ 1, kk_ 11, kk_ 14, kk_ 14, kk_ 4, 
      kk_ 4, kk_ 10, kk_ 6, kk_ 41, kk_ 4, kk_ 2, kk_ 14, kk_ 4, kk_ 3, kk_ 10, kk_ 10, kk_ 9, 
      kk_ 4, kk_ 26, kk_ 2, kk_ 4, kk_ 8, kk_ 2, kk_ 1, kk_ 25, kk_ 3, kk_ 10, kk_ 2, kk_ 8, 
      kk_ 4, kk_ 2, kk_ 10, kk_ 16, kk_ 19, kk_ 11, kk_ 2, kk_ 5, kk_ 4, kk_ 11, kk_ 5, kk_ 21, 
      kk_ 11, kk_ 2, kk_ 1, kk_ 4, kk_ 4, kk_ 6, kk_ 17, kk_ 29, kk_ 4, kk_ 26, kk_ 1, kk_ 49, 
      kk_ 56, kk_ 7, kk_ 2, kk_ 1, kk_ 11, kk_ 11, kk_ 10, kk_ 56, kk_ 3, kk_ 19, kk_ 1]
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 1, kk_ 4, kk_ 4, kk_ 2, kk_ 1, kk_ 5, kk_ 3, kk_ 6, kk_ 2, kk_ 8, 
      kk_ 12, kk_ 2, kk_ 1, kk_ 1, kk_ 8, kk_ 2, kk_ 2, kk_ 5, kk_ 12, kk_ 3, kk_ 5, kk_ 4, 
      kk_ 3, kk_ 11, kk_ 5, kk_ 4, kk_ 8, kk_ 2, kk_ 2, kk_ 5, kk_ 20, kk_ 18, kk_ 1, kk_ 4, 
      kk_ 11, kk_ 2, kk_ 2, kk_ 1, kk_ 8, kk_ 23, kk_ 9, kk_ 8, kk_ 12, kk_ 2, kk_ 1, kk_ 1, 
      kk_ 3, kk_ 2, kk_ 21, kk_ 1, kk_ 4, kk_ 2, kk_ 1, kk_ 13, kk_ 3, kk_ 2, kk_ 2, kk_ 4, 
      kk_ 8, kk_ 46, kk_ 9, kk_ 4, kk_ 7, kk_ 3, kk_ 5, kk_ 1, kk_ 3, kk_ 2, kk_ 2, kk_ 8, kk_ 4, 
      kk_ 19, kk_ 6, kk_ 1, kk_ 8, kk_ 2, kk_ 2, kk_ 4, kk_ 11, kk_ 18, kk_ 17, kk_ 8, kk_ 12, 
      kk_ 7, kk_ 5, kk_ 1, kk_ 7, kk_ 6, kk_ 2, kk_ 1, kk_ 7, kk_ 3, kk_ 5, kk_ 13, kk_ 40, 
      kk_ 7, kk_ 13, kk_ 1, kk_ 4, kk_ 15, kk_ 6, kk_ 8, kk_ 3, kk_ 2, kk_ 13, kk_ 5, kk_ 7, 
      kk_ 2, kk_ 1, kk_ 5, kk_ 40, kk_ 3, kk_ 2, kk_ 4, kk_ 8, kk_ 6, kk_ 14]
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 2, kk_ 4, kk_ 4, kk_ 6, kk_ 1, kk_ 4, kk_ 3, kk_ 2, kk_ 1, kk_ 5, 
      kk_ 11, kk_ 14, kk_ 2, kk_ 9, kk_ 8, kk_ 2, kk_ 2, kk_ 4, kk_ 3, kk_ 6, kk_ 14, kk_ 8, 
      kk_ 11, kk_ 7, kk_ 5, kk_ 4, kk_ 7, kk_ 2, kk_ 1, kk_ 5, kk_ 11, kk_ 3, kk_ 17, kk_ 1, 
      kk_ 3, kk_ 2, kk_ 18, kk_ 13, kk_ 19, kk_ 3, kk_ 1, kk_ 28, kk_ 3, kk_ 2, kk_ 5, kk_ 1, 
      kk_ 4, kk_ 2, kk_ 6, kk_ 1, kk_ 16, kk_ 3, kk_ 1, kk_ 5, kk_ 23, kk_ 2, kk_ 13, kk_ 1, 
      kk_ 4, kk_ 10, kk_ 1, kk_ 9, kk_ 16, kk_ 11, kk_ 1, kk_ 17, kk_ 4, kk_ 11, kk_ 2, kk_ 20, 
      kk_ 15, kk_ 2, kk_ 9, kk_ 4, kk_ 11, kk_ 2, kk_ 34, kk_ 4, kk_ 12, kk_ 10, kk_ 1, kk_ 8, 
      kk_ 3, kk_ 2, kk_ 1, kk_ 12, kk_ 19, kk_ 3, kk_ 1, kk_ 1, kk_ 20, kk_ 2, kk_ 1, kk_ 8, 
      kk_ 8, kk_ 7, kk_ 2, kk_ 13, kk_ 20, kk_ 3, kk_ 1, kk_ 53, kk_ 24, kk_ 2, kk_ 38, kk_ 1, 
      kk_ 24, kk_ 7, kk_ 5, kk_ 25, kk_ 31, kk_ 3, kk_ 6, kk_ 1, kk_ 3, kk_ 6, kk_ 29]
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 1, kk_ 4, kk_ 4, kk_ 2, kk_ 1, kk_ 1, kk_ 4, kk_ 7, kk_ 1, kk_ 1, 
      kk_ 3, kk_ 7, kk_ 2, kk_ 1, kk_ 7, kk_ 3, kk_ 9, kk_ 1, kk_ 3, kk_ 10, kk_ 1, kk_ 1, kk_ 3, 
      kk_ 7, kk_ 1, kk_ 25, kk_ 4, kk_ 3, kk_ 21, kk_ 25, kk_ 7, kk_ 6, kk_ 1, kk_ 16, kk_ 15, 
      kk_ 2, kk_ 6, kk_ 1, kk_ 11, kk_ 15, kk_ 6, kk_ 1, kk_ 15, kk_ 3, kk_ 2, kk_ 9, kk_ 4, 
      kk_ 2, kk_ 6, kk_ 21, kk_ 8, kk_ 7, kk_ 1, kk_ 17, kk_ 15, kk_ 3, kk_ 2, kk_ 1, kk_ 7, 
      kk_ 2, kk_ 1, kk_ 4, kk_ 7, kk_ 2, kk_ 21, kk_ 4, kk_ 4, kk_ 7, kk_ 2, kk_ 17, kk_ 3, 
      kk_ 7, kk_ 1, kk_ 13, kk_ 11, kk_ 10, kk_ 22, kk_ 8, kk_ 3, kk_ 7, kk_ 2, kk_ 1, kk_ 3, 
      kk_ 38, kk_ 1, kk_ 4, kk_ 4, kk_ 2, kk_ 18, kk_ 5, kk_ 3, kk_ 7, kk_ 5, kk_ 12, kk_ 15, 
      kk_ 7, kk_ 2, kk_ 25, kk_ 7, kk_ 2, kk_ 25, kk_ 4, kk_ 3, kk_ 3, kk_ 17, kk_ 8, kk_ 7, 
      kk_ 14, kk_ 1, kk_ 21, kk_ 7, kk_ 27, kk_ 1, kk_ 8, kk_ 7, kk_ 6, kk_ 29]
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 1, kk_ 1, kk_ 4, kk_ 2, kk_ 6, kk_ 4, kk_ 3, kk_ 3, kk_ 1, kk_ 1, 
      kk_ 3, kk_ 2, kk_ 5, kk_ 1, kk_ 7, kk_ 3, kk_ 13, kk_ 8, kk_ 12, kk_ 6, kk_ 13, kk_ 24, 
      kk_ 4, kk_ 7, kk_ 1, kk_ 1, kk_ 7, kk_ 3, kk_ 6, kk_ 1, kk_ 11, kk_ 6, kk_ 2, kk_ 1, kk_ 4, 
      kk_ 14, kk_ 2, kk_ 9, kk_ 20, kk_ 6, kk_ 6, kk_ 13, kk_ 12, kk_ 19, kk_ 2, kk_ 9, kk_ 3, 
      kk_ 2, kk_ 10, kk_ 1, kk_ 28, kk_ 14, kk_ 6, kk_ 1, kk_ 15, kk_ 3, kk_ 14, kk_ 4, kk_ 7, 
      kk_ 22, kk_ 26, kk_ 1, kk_ 4, kk_ 14, kk_ 6, kk_ 8, kk_ 8, kk_ 3, kk_ 1, kk_ 1, kk_ 19, 
      kk_ 2, kk_ 2, kk_ 1, kk_ 19, kk_ 2, kk_ 6, kk_ 1, kk_ 4, kk_ 7, kk_ 22, kk_ 4, kk_ 7, 
      kk_ 10, kk_ 1, kk_ 1, kk_ 4, kk_ 2, kk_ 1, kk_ 1, kk_ 8, kk_ 3, kk_ 10, kk_ 4, kk_ 12, 
      kk_ 14, kk_ 2, kk_ 1, kk_ 35, kk_ 26, kk_ 18, kk_ 16, kk_ 7, kk_ 7, kk_ 5, kk_ 17, kk_ 3, 
      kk_ 2, kk_ 2, kk_ 4, kk_ 7, kk_ 11, kk_ 10, kk_ 20, kk_ 16, kk_ 3, kk_ 17]
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 2, kk_ 1, kk_ 4, kk_ 6, kk_ 1, kk_ 1, kk_ 7, kk_ 3, kk_ 1, kk_ 4, 
      kk_ 3, kk_ 2, kk_ 2, kk_ 1, kk_ 7, kk_ 2, kk_ 1, kk_ 5, kk_ 4, kk_ 6, kk_ 1, kk_ 9, kk_ 4, 
      kk_ 19, kk_ 10, kk_ 12, kk_ 7, kk_ 3, kk_ 6, kk_ 16, kk_ 11, kk_ 6, kk_ 1, kk_ 4, kk_ 24, 
      kk_ 7, kk_ 2, kk_ 4, kk_ 20, kk_ 6, kk_ 1, kk_ 1, kk_ 3, kk_ 7, kk_ 25, kk_ 12, kk_ 12, 
      kk_ 10, kk_ 6, kk_ 12, kk_ 8, kk_ 26, kk_ 1, kk_ 1, kk_ 11, kk_ 19, kk_ 2, kk_ 1, kk_ 16, 
      kk_ 10, kk_ 1, kk_ 21, kk_ 7, kk_ 6, kk_ 1, kk_ 1, kk_ 4, kk_ 6, kk_ 1, kk_ 1, kk_ 3, 
      kk_ 14, kk_ 1, kk_ 4, kk_ 7, kk_ 3, kk_ 6, kk_ 5, kk_ 4, kk_ 30, kk_ 26, kk_ 1, kk_ 3, 
      kk_ 22, kk_ 10, kk_ 12, kk_ 4, kk_ 10, kk_ 1, kk_ 16, kk_ 19, kk_ 6, kk_ 10, kk_ 4, kk_ 4, 
      kk_ 2, kk_ 6, kk_ 1, kk_ 19, kk_ 10, kk_ 6, kk_ 8, kk_ 4, kk_ 27, kk_ 10, kk_ 21, kk_ 3, 
      kk_ 23, kk_ 6, kk_ 1, kk_ 4, kk_ 26, kk_ 21, kk_ 16, kk_ 15, kk_ 43, kk_ 1]
  · interval_cases n
    exacts [kk_ 1, kk_ 1, kk_ 2, kk_ 1, kk_ 2, kk_ 1, kk_ 3, kk_ 1, kk_ 2, kk_ 5, kk_ 7, kk_ 1, 
      kk_ 2, kk_ 1, kk_ 7, kk_ 1, kk_ 2, kk_ 5, kk_ 2, kk_ 5, kk_ 7, kk_ 1, kk_ 2, kk_ 17, kk_ 2, 
      kk_ 4, kk_ 2, kk_ 4, kk_ 22, kk_ 1, kk_ 2, kk_ 1, kk_ 2, kk_ 1, kk_ 7, kk_ 1, kk_ 3, 
      kk_ 16, kk_ 2, kk_ 4, kk_ 2, kk_ 5, kk_ 3, kk_ 28, kk_ 6, kk_ 9, kk_ 10, kk_ 9, kk_ 3, 
      kk_ 1, kk_ 2, kk_ 4, kk_ 2, kk_ 1, kk_ 6, kk_ 1, kk_ 3, kk_ 4, kk_ 11, kk_ 1, kk_ 6, kk_ 4, 
      kk_ 18, kk_ 1, kk_ 7, kk_ 12, kk_ 6, kk_ 20, kk_ 6, kk_ 1, kk_ 14, kk_ 1, kk_ 10, kk_ 1, 
      kk_ 6, kk_ 1, kk_ 7, kk_ 1, kk_ 2, kk_ 16, kk_ 2, kk_ 9, kk_ 11, kk_ 8, kk_ 34, kk_ 1, 
      kk_ 2, kk_ 1, kk_ 11, kk_ 9, kk_ 14, kk_ 1, kk_ 2, kk_ 16, kk_ 2, kk_ 4, kk_ 2, kk_ 5, 
      kk_ 3, kk_ 4, kk_ 14, kk_ 5, kk_ 3, kk_ 1, kk_ 7, kk_ 24, kk_ 2, kk_ 13, kk_ 7, kk_ 17, 
      kk_ 11, kk_ 8, kk_ 7, kk_ 32, kk_ 7, kk_ 16, kk_ 6, kk_ 1, kk_ 7]
  · interval_cases n
    exacts [kk_ 1, kk_ 1, kk_ 3, kk_ 1, kk_ 2, kk_ 5, kk_ 7, kk_ 1, kk_ 2, kk_ 8, kk_ 7, kk_ 1, 
      kk_ 11, kk_ 1, kk_ 3, kk_ 5, kk_ 10, kk_ 1, kk_ 2, kk_ 1, kk_ 2, kk_ 1, kk_ 19, kk_ 1, 
      kk_ 2, kk_ 1, kk_ 2, kk_ 8, kk_ 11, kk_ 1, kk_ 2, kk_ 5, kk_ 3, kk_ 1, kk_ 7, kk_ 8, kk_ 7, 
      kk_ 1, kk_ 3, kk_ 8, kk_ 2, kk_ 9, kk_ 14, kk_ 28, kk_ 2, kk_ 1, kk_ 11, kk_ 1, kk_ 22, 
      kk_ 4, kk_ 22, kk_ 1, kk_ 19, kk_ 8, kk_ 23, kk_ 1, kk_ 3, kk_ 8, kk_ 2, kk_ 12, kk_ 2, 
      kk_ 1, kk_ 18, kk_ 1, kk_ 2, kk_ 8, kk_ 7, kk_ 16, kk_ 2, kk_ 1, kk_ 7, kk_ 5, kk_ 23, 
      kk_ 1, kk_ 3, kk_ 1, kk_ 11, kk_ 8, kk_ 23, kk_ 13, kk_ 2, kk_ 4, kk_ 11, kk_ 8, kk_ 31, 
      kk_ 1, kk_ 2, kk_ 8, kk_ 2, kk_ 1, kk_ 10, kk_ 13, kk_ 3, kk_ 8, kk_ 26, kk_ 13, kk_ 2, 
      kk_ 1, kk_ 3, kk_ 1, kk_ 7, kk_ 17, kk_ 34, kk_ 16, kk_ 10, kk_ 8, kk_ 2, kk_ 1, kk_ 7, 
      kk_ 8, kk_ 6, kk_ 8, kk_ 11, kk_ 1, kk_ 2, kk_ 5, kk_ 10, kk_ 1, kk_ 2]
  · interval_cases n
    exacts [kk_ 1, kk_ 1, kk_ 2, kk_ 1, kk_ 2, kk_ 4, kk_ 2, kk_ 1, kk_ 3, kk_ 1, kk_ 7, kk_ 1, 
      kk_ 3, kk_ 1, kk_ 14, kk_ 1, kk_ 2, kk_ 1, kk_ 6, kk_ 5, kk_ 14, kk_ 4, kk_ 7, kk_ 1, 
      kk_ 7, kk_ 4, kk_ 2, kk_ 5, kk_ 22, kk_ 17, kk_ 2, kk_ 8, kk_ 2, kk_ 13, kk_ 7, kk_ 36, 
      kk_ 3, kk_ 4, kk_ 3, kk_ 1, kk_ 2, kk_ 1, kk_ 15, kk_ 1, kk_ 6, kk_ 1, kk_ 2, kk_ 12, 
      kk_ 26, kk_ 4, kk_ 7, kk_ 4, kk_ 10, kk_ 28, kk_ 6, kk_ 4, kk_ 3, kk_ 1, kk_ 2, kk_ 20, 
      kk_ 6, kk_ 4, kk_ 7, kk_ 36, kk_ 14, kk_ 1, kk_ 2, kk_ 1, kk_ 2, kk_ 4, kk_ 11, kk_ 5, 
      kk_ 15, kk_ 16, kk_ 2, kk_ 24, kk_ 10, kk_ 4, kk_ 18, kk_ 4, kk_ 14, kk_ 1, kk_ 10, kk_ 8, 
      kk_ 15, kk_ 1, kk_ 3, kk_ 1, kk_ 43, kk_ 5, kk_ 11, kk_ 4, kk_ 10, kk_ 8, kk_ 7, kk_ 29, 
      kk_ 2, kk_ 1, kk_ 3, kk_ 1, kk_ 2, kk_ 1, kk_ 11, kk_ 16, kk_ 2, kk_ 1, kk_ 2, kk_ 4, 
      kk_ 31, kk_ 1, kk_ 27, kk_ 8, kk_ 47, kk_ 33, kk_ 2, kk_ 1, kk_ 6, kk_ 5, kk_ 23]
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 1, kk_ 1, kk_ 4, kk_ 3, kk_ 1, kk_ 1, kk_ 3, kk_ 2, kk_ 1, kk_ 5, 
      kk_ 4, kk_ 7, kk_ 1, kk_ 8, kk_ 4, kk_ 6, kk_ 1, kk_ 8, kk_ 3, kk_ 11, kk_ 1, kk_ 1, kk_ 7, 
      kk_ 11, kk_ 1, kk_ 1, kk_ 8, kk_ 3, kk_ 13, kk_ 1, kk_ 4, kk_ 2, kk_ 10, kk_ 4, kk_ 16, 
      kk_ 11, kk_ 2, kk_ 1, kk_ 8, kk_ 2, kk_ 1, kk_ 1, kk_ 4, kk_ 11, kk_ 5, kk_ 1, kk_ 4, 
      kk_ 7, kk_ 6, kk_ 1, kk_ 19, kk_ 2, kk_ 25, kk_ 8, kk_ 3, kk_ 23, kk_ 1, kk_ 1, kk_ 4, 
      kk_ 19, kk_ 1, kk_ 17, kk_ 4, kk_ 6, kk_ 2, kk_ 1, kk_ 3, kk_ 2, kk_ 1, kk_ 1, kk_ 4, 
      kk_ 11, kk_ 1, kk_ 29, kk_ 16, kk_ 10, kk_ 17, kk_ 1, kk_ 8, kk_ 10, kk_ 13, kk_ 1, kk_ 16, 
      kk_ 19, kk_ 9, kk_ 1, kk_ 4, kk_ 10, kk_ 1, kk_ 5, kk_ 3, kk_ 2, kk_ 5, kk_ 1, kk_ 8, 
      kk_ 14, kk_ 9, kk_ 1, kk_ 8, kk_ 2, kk_ 5, kk_ 13, kk_ 7, kk_ 19, kk_ 2, kk_ 1, kk_ 4, 
      kk_ 11, kk_ 6, kk_ 4, kk_ 23, kk_ 2, kk_ 1, kk_ 28, kk_ 8, kk_ 19, kk_ 1]
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 2, kk_ 1, kk_ 4, kk_ 6, kk_ 2, kk_ 4, kk_ 4, kk_ 2, kk_ 1, kk_ 4, 
      kk_ 4, kk_ 7, kk_ 1, kk_ 8, kk_ 4, kk_ 2, kk_ 1, kk_ 1, kk_ 3, kk_ 10, kk_ 5, kk_ 4, kk_ 4, 
      kk_ 10, kk_ 5, kk_ 5, kk_ 19, kk_ 3, kk_ 1, kk_ 4, kk_ 3, kk_ 6, kk_ 1, kk_ 16, kk_ 3, 
      kk_ 2, kk_ 1, kk_ 4, kk_ 4, kk_ 3, kk_ 5, kk_ 1, kk_ 4, kk_ 6, kk_ 14, kk_ 4, kk_ 3, kk_ 2, 
      kk_ 1, kk_ 5, kk_ 32, kk_ 3, kk_ 1, kk_ 1, kk_ 8, kk_ 3, kk_ 1, kk_ 4, kk_ 3, kk_ 2, kk_ 5, 
      kk_ 1, kk_ 4, kk_ 11, kk_ 2, kk_ 5, kk_ 4, kk_ 3, kk_ 10, kk_ 24, kk_ 4, kk_ 22, kk_ 1, 
      kk_ 1, kk_ 7, kk_ 18, kk_ 1, kk_ 4, kk_ 11, kk_ 2, kk_ 5, kk_ 4, kk_ 4, kk_ 14, kk_ 29, 
      kk_ 12, kk_ 4, kk_ 6, kk_ 6, kk_ 4, kk_ 4, kk_ 11, kk_ 1, kk_ 1, kk_ 4, kk_ 2, kk_ 1, 
      kk_ 4, kk_ 11, kk_ 10, kk_ 2, kk_ 8, kk_ 3, kk_ 3, kk_ 22, kk_ 8, kk_ 12, kk_ 7, kk_ 6, 
      kk_ 5, kk_ 4, kk_ 2, kk_ 2, kk_ 4, kk_ 3, kk_ 22, kk_ 13]
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 1, kk_ 4, kk_ 4, kk_ 3, kk_ 5, kk_ 1, kk_ 4, kk_ 2, kk_ 5, kk_ 1, 
      kk_ 4, kk_ 2, kk_ 5, kk_ 5, kk_ 4, kk_ 6, kk_ 2, kk_ 4, kk_ 8, kk_ 2, kk_ 2, kk_ 4, kk_ 4, 
      kk_ 11, kk_ 1, kk_ 1, kk_ 8, kk_ 10, kk_ 1, kk_ 1, kk_ 4, kk_ 22, kk_ 10, kk_ 1, kk_ 7, 
      kk_ 11, kk_ 2, kk_ 1, kk_ 11, kk_ 2, kk_ 1, kk_ 4, kk_ 11, kk_ 23, kk_ 1, kk_ 4, kk_ 8, 
      kk_ 7, kk_ 10, kk_ 1, kk_ 4, kk_ 2, kk_ 1, kk_ 1, kk_ 15, kk_ 7, kk_ 22, kk_ 4, kk_ 8, 
      kk_ 2, kk_ 1, kk_ 4, kk_ 4, kk_ 15, kk_ 1, kk_ 5, kk_ 8, kk_ 10, kk_ 26, kk_ 4, kk_ 4, 
      kk_ 7, kk_ 9, kk_ 1, kk_ 4, kk_ 2, kk_ 17, kk_ 5, kk_ 15, kk_ 22, kk_ 1, kk_ 8, kk_ 7, 
      kk_ 10, kk_ 5, kk_ 1, kk_ 4, kk_ 11, kk_ 10, kk_ 1, kk_ 4, kk_ 2, kk_ 1, kk_ 5, kk_ 8, 
      kk_ 2, kk_ 9, kk_ 4, kk_ 23, kk_ 14, kk_ 14, kk_ 13, kk_ 19, kk_ 10, kk_ 2, kk_ 4, kk_ 32, 
      kk_ 11, kk_ 13, kk_ 4, kk_ 7, kk_ 3, kk_ 1, kk_ 1, kk_ 8, kk_ 2, kk_ 17]
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 1, kk_ 4, kk_ 4, kk_ 3, kk_ 1, kk_ 8, kk_ 3, kk_ 2, kk_ 5, kk_ 4, 
      kk_ 4, kk_ 2, kk_ 1, kk_ 1, kk_ 4, kk_ 2, kk_ 17, kk_ 17, kk_ 15, kk_ 6, kk_ 2, kk_ 8, 
      kk_ 12, kk_ 10, kk_ 2, kk_ 1, kk_ 19, kk_ 2, kk_ 6, kk_ 1, kk_ 3, kk_ 2, kk_ 14, kk_ 5, 
      kk_ 3, kk_ 2, kk_ 9, kk_ 4, kk_ 16, kk_ 2, kk_ 1, kk_ 4, kk_ 16, kk_ 3, kk_ 10, kk_ 4, 
      kk_ 12, kk_ 7, kk_ 5, kk_ 25, kk_ 11, kk_ 3, kk_ 6, kk_ 13, kk_ 3, kk_ 2, kk_ 2, kk_ 1, 
      kk_ 3, kk_ 23, kk_ 5, kk_ 8, kk_ 20, kk_ 6, kk_ 6, kk_ 5, kk_ 3, kk_ 2, kk_ 10, kk_ 1, 
      kk_ 16, kk_ 7, kk_ 10, kk_ 13, kk_ 7, kk_ 2, kk_ 14, kk_ 1, kk_ 3, kk_ 11, kk_ 5, kk_ 12, 
      kk_ 7, kk_ 23, kk_ 1, kk_ 9, kk_ 7, kk_ 27, kk_ 10, kk_ 1, kk_ 3, kk_ 7, kk_ 1, kk_ 1, 
      kk_ 12, kk_ 7, kk_ 17, kk_ 4, kk_ 16, kk_ 7, kk_ 1, kk_ 4, kk_ 15, kk_ 6, kk_ 1, kk_ 1, 
      kk_ 4, kk_ 47, kk_ 18, kk_ 9, kk_ 4, kk_ 2, kk_ 21, kk_ 8, kk_ 4, kk_ 6, kk_ 17]
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 1, kk_ 4, kk_ 4, kk_ 3, kk_ 2, kk_ 1, kk_ 4, kk_ 6, kk_ 1, kk_ 1, 
      kk_ 3, kk_ 2, kk_ 1, kk_ 9, kk_ 4, kk_ 6, kk_ 14, kk_ 1, kk_ 3, kk_ 2, kk_ 14, kk_ 1, 
      kk_ 7, kk_ 11, kk_ 6, kk_ 1, kk_ 8, kk_ 2, kk_ 1, kk_ 1, kk_ 8, kk_ 2, kk_ 14, kk_ 1, 
      kk_ 4, kk_ 23, kk_ 1, kk_ 1, kk_ 11, kk_ 6, kk_ 1, kk_ 32, kk_ 8, kk_ 6, kk_ 14, kk_ 1, 
      kk_ 3, kk_ 22, kk_ 14, kk_ 8, kk_ 4, kk_ 39, kk_ 6, kk_ 1, kk_ 3, kk_ 3, kk_ 13, kk_ 1, 
      kk_ 4, kk_ 23, kk_ 1, kk_ 4, kk_ 7, kk_ 6, kk_ 1, kk_ 8, kk_ 8, kk_ 3, kk_ 1, kk_ 4, kk_ 8, 
      kk_ 2, kk_ 1, kk_ 4, kk_ 11, kk_ 3, kk_ 14, kk_ 8, kk_ 19, kk_ 2, kk_ 29, kk_ 1, kk_ 8, 
      kk_ 23, kk_ 2, kk_ 1, kk_ 7, kk_ 3, kk_ 14, kk_ 1, kk_ 19, kk_ 6, kk_ 17, kk_ 8, kk_ 4, 
      kk_ 34, kk_ 2, kk_ 5, kk_ 11, kk_ 7, kk_ 5, kk_ 4, kk_ 4, kk_ 6, kk_ 14, kk_ 5, kk_ 7, 
      kk_ 11, kk_ 9, kk_ 8, kk_ 8, kk_ 2, kk_ 6, kk_ 1, kk_ 8, kk_ 3, kk_ 26]
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 1, kk_ 1, kk_ 4, kk_ 6, kk_ 5, kk_ 1, kk_ 3, kk_ 2, kk_ 1, kk_ 1, 
      kk_ 4, kk_ 2, kk_ 1, kk_ 16, kk_ 4, kk_ 3, kk_ 1, kk_ 5, kk_ 4, kk_ 2, kk_ 1, kk_ 1, kk_ 4, 
      kk_ 11, kk_ 2, kk_ 4, kk_ 8, kk_ 6, kk_ 26, kk_ 1, kk_ 16, kk_ 19, kk_ 5, kk_ 1, kk_ 4, 
      kk_ 19, kk_ 1, kk_ 16, kk_ 23, kk_ 6, kk_ 1, kk_ 13, kk_ 32, kk_ 11, kk_ 2, kk_ 1, kk_ 4, 
      kk_ 10, kk_ 21, kk_ 1, kk_ 4, kk_ 7, kk_ 1, kk_ 4, kk_ 11, kk_ 19, kk_ 2, kk_ 16, kk_ 4, 
      kk_ 11, kk_ 13, kk_ 8, kk_ 4, kk_ 11, kk_ 1, kk_ 1, kk_ 4, kk_ 14, kk_ 14, kk_ 12, kk_ 4, 
      kk_ 23, kk_ 2, kk_ 4, kk_ 4, kk_ 6, kk_ 1, kk_ 1, kk_ 8, kk_ 11, kk_ 5, kk_ 4, kk_ 7, 
      kk_ 11, kk_ 1, kk_ 4, kk_ 4, kk_ 23, kk_ 1, kk_ 4, kk_ 3, kk_ 2, kk_ 10, kk_ 24, kk_ 19, 
      kk_ 23, kk_ 14, kk_ 1, kk_ 11, kk_ 6, kk_ 1, kk_ 4, kk_ 8, kk_ 11, kk_ 2, kk_ 5, kk_ 4, 
      kk_ 2, kk_ 9, kk_ 5, kk_ 8, kk_ 2, kk_ 1, kk_ 4, kk_ 4, kk_ 11, kk_ 2]
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 2, kk_ 1, kk_ 4, kk_ 6, kk_ 2, kk_ 4, kk_ 4, kk_ 2, kk_ 5, kk_ 4, 
      kk_ 3, kk_ 2, kk_ 1, kk_ 1, kk_ 7, kk_ 2, kk_ 1, kk_ 5, kk_ 8, kk_ 7, kk_ 14, kk_ 1, kk_ 3, 
      kk_ 10, kk_ 13, kk_ 9, kk_ 8, kk_ 6, kk_ 1, kk_ 8, kk_ 3, kk_ 2, kk_ 26, kk_ 16, kk_ 4, 
      kk_ 2, kk_ 1, kk_ 1, kk_ 23, kk_ 3, kk_ 9, kk_ 8, kk_ 7, kk_ 15, kk_ 10, kk_ 9, kk_ 3, 
      kk_ 7, kk_ 1, kk_ 8, kk_ 4, kk_ 3, kk_ 2, kk_ 8, kk_ 15, kk_ 7, kk_ 13, kk_ 1, kk_ 24, 
      kk_ 58, kk_ 2, kk_ 4, kk_ 4, kk_ 11, kk_ 9, kk_ 5, kk_ 3, kk_ 23, kk_ 41, kk_ 9, kk_ 8, 
      kk_ 7, kk_ 1, kk_ 4, kk_ 20, kk_ 7, kk_ 17, kk_ 1, kk_ 3, kk_ 10, kk_ 5, kk_ 1, kk_ 4, 
      kk_ 10, kk_ 2, kk_ 4, kk_ 8, kk_ 11, kk_ 1, kk_ 4, kk_ 4, kk_ 6, kk_ 1, kk_ 1, kk_ 19, 
      kk_ 7, kk_ 9, kk_ 5, kk_ 11, kk_ 2, kk_ 10, kk_ 4, kk_ 12, kk_ 10, kk_ 34, kk_ 25, kk_ 3, 
      kk_ 19, kk_ 10, kk_ 8, kk_ 8, kk_ 11, kk_ 1, kk_ 16, kk_ 3, kk_ 18, kk_ 17]
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 2, kk_ 4, kk_ 4, kk_ 3, kk_ 2, kk_ 1, kk_ 7, kk_ 2, kk_ 5, kk_ 1, 
      kk_ 11, kk_ 2, kk_ 1, kk_ 8, kk_ 7, kk_ 2, kk_ 2, kk_ 5, kk_ 15, kk_ 2, kk_ 1, kk_ 4, 
      kk_ 4, kk_ 11, kk_ 1, kk_ 1, kk_ 8, kk_ 2, kk_ 5, kk_ 1, kk_ 4, kk_ 22, kk_ 14, kk_ 13, 
      kk_ 11, kk_ 11, kk_ 14, kk_ 16, kk_ 8, kk_ 6, kk_ 2, kk_ 13, kk_ 7, kk_ 11, kk_ 5, kk_ 1, 
      kk_ 8, kk_ 2, kk_ 10, kk_ 5, kk_ 7, kk_ 2, kk_ 25, kk_ 1, kk_ 3, kk_ 2, kk_ 13, kk_ 5, 
      kk_ 8, kk_ 2, kk_ 2, kk_ 4, kk_ 19, kk_ 26, kk_ 22, kk_ 32, kk_ 3, kk_ 2, kk_ 1, kk_ 1, 
      kk_ 4, kk_ 2, kk_ 1, kk_ 40, kk_ 4, kk_ 2, kk_ 17, kk_ 4, kk_ 11, kk_ 2, kk_ 2, kk_ 13, 
      kk_ 7, kk_ 31, kk_ 2, kk_ 4, kk_ 8, kk_ 11, kk_ 50, kk_ 8, kk_ 7, kk_ 7, kk_ 2, kk_ 25, 
      kk_ 11, kk_ 7, kk_ 2, kk_ 1, kk_ 11, kk_ 2, kk_ 1, kk_ 32, kk_ 7, kk_ 35, kk_ 2, kk_ 4, 
      kk_ 8, kk_ 71, kk_ 1, kk_ 4, kk_ 4, kk_ 14, kk_ 2, kk_ 1, kk_ 11, kk_ 23, kk_ 37]
  · interval_cases n
    exacts [kk_ 1, kk_ 2, kk_ 2, kk_ 1, kk_ 4, kk_ 3, kk_ 2, kk_ 8, kk_ 8, kk_ 2, kk_ 1, kk_ 9, 
      kk_ 8, kk_ 2, kk_ 5, kk_ 1, kk_ 4, kk_ 2, kk_ 1, kk_ 1, kk_ 3, kk_ 7, kk_ 5, kk_ 4, kk_ 4, 
      kk_ 11, kk_ 9, kk_ 5, kk_ 16, kk_ 3, kk_ 1, kk_ 5, kk_ 19, kk_ 19, kk_ 1, kk_ 24, kk_ 4, 
      kk_ 14, kk_ 1, kk_ 5, kk_ 4, kk_ 14, kk_ 14, kk_ 1, kk_ 7, kk_ 14, kk_ 5, kk_ 8, kk_ 4, 
      kk_ 14, kk_ 1, kk_ 25, kk_ 4, kk_ 7, kk_ 10, kk_ 16, kk_ 8, kk_ 22, kk_ 1, kk_ 5, kk_ 19, 
      kk_ 10, kk_ 2, kk_ 4, kk_ 16, kk_ 15, kk_ 2, kk_ 28, kk_ 3, kk_ 7, kk_ 1, kk_ 9, kk_ 19, 
      kk_ 7, kk_ 1, kk_ 1, kk_ 7, kk_ 2, kk_ 1, kk_ 13, kk_ 8, kk_ 19, kk_ 2, kk_ 8, kk_ 4, 
      kk_ 10, kk_ 13, kk_ 13, kk_ 16, kk_ 6, kk_ 10, kk_ 4, kk_ 20, kk_ 2, kk_ 1, kk_ 4, kk_ 19, 
      kk_ 7, kk_ 1, kk_ 5, kk_ 4, kk_ 2, kk_ 5, kk_ 4, kk_ 4, kk_ 14, kk_ 2, kk_ 8, kk_ 16, 
      kk_ 19, kk_ 5, kk_ 8, kk_ 7, kk_ 3, kk_ 25, kk_ 4, kk_ 3, kk_ 22, kk_ 13]
