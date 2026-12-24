import OMAReductions.R_CollatzConjecture_collatz_conjecture_R5_H1_R1
import Mathlib

/-!
  Threshold split for H1 of CollatzConjecture.collatz_conjecture.R5.H1.R1 at k = 29.
  For every k ≤ 29, we exhibit t such that collatzStep^[t] (16 * k + 7) = 1.
  The leftover is every k > 29.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R5_H1_R1_H1_R1

open CollatzConjecture

private theorem exists_0 : ∃ t : ℕ, collatzStep^[t] (16 * 0 + 7) = 1 := by
  refine ⟨16, ?_⟩
  rw [show 16 = 1 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 0 + 7) = 2 by decide]
  decide
private theorem exists_1 : ∃ t : ℕ, collatzStep^[t] (16 * 1 + 7) = 1 := by
  refine ⟨15, ?_⟩
  decide
private theorem exists_2 : ∃ t : ℕ, collatzStep^[t] (16 * 2 + 7) = 1 := by
  refine ⟨34, ?_⟩
  rw [show 34 = 19 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 2 + 7) = 58 by decide]
  rw [show 19 = 4 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (58) = 16 by decide]
  decide
private theorem exists_3 : ∃ t : ℕ, collatzStep^[t] (16 * 3 + 7) = 1 := by
  refine ⟨112, ?_⟩
  rw [show 112 = 97 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 3 + 7) = 484 by decide]
  rw [show 97 = 82 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (484) = 700 by decide]
  rw [show 82 = 67 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (700) = 167 by decide]
  rw [show 67 = 52 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (167) = 1438 by decide]
  rw [show 52 = 37 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1438) = 2051 by decide]
  rw [show 37 = 22 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (2051) = 488 by decide]
  rw [show 22 = 7 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (488) = 20 by decide]
  decide
private theorem exists_4 : ∃ t : ℕ, collatzStep^[t] (16 * 4 + 7) = 1 := by
  refine ⟨102, ?_⟩
  rw [show 102 = 87 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 4 + 7) = 103 by decide]
  rw [show 87 = 72 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (103) = 890 by decide]
  rw [show 72 = 57 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (890) = 1276 by decide]
  rw [show 57 = 42 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1276) = 1822 by decide]
  rw [show 42 = 27 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1822) = 433 by decide]
  rw [show 27 = 12 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (433) = 106 by decide]
  decide
private theorem exists_5 : ∃ t : ℕ, collatzStep^[t] (16 * 5 + 7) = 1 := by
  refine ⟨30, ?_⟩
  rw [show 30 = 15 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 5 + 7) = 22 by decide]
  decide
private theorem exists_6 : ∃ t : ℕ, collatzStep^[t] (16 * 6 + 7) = 1 := by
  refine ⟨87, ?_⟩
  rw [show 87 = 72 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 6 + 7) = 890 by decide]
  rw [show 72 = 57 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (890) = 1276 by decide]
  rw [show 57 = 42 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1276) = 1822 by decide]
  rw [show 42 = 27 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1822) = 433 by decide]
  rw [show 27 = 12 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (433) = 106 by decide]
  decide
private theorem exists_7 : ∃ t : ℕ, collatzStep^[t] (16 * 7 + 7) = 1 := by
  refine ⟨33, ?_⟩
  rw [show 33 = 18 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 7 + 7) = 29 by decide]
  rw [show 18 = 3 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (29) = 8 by decide]
  decide
private theorem exists_8 : ∃ t : ℕ, collatzStep^[t] (16 * 8 + 7) = 1 := by
  refine ⟨41, ?_⟩
  rw [show 41 = 26 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 8 + 7) = 196 by decide]
  rw [show 26 = 11 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (196) = 52 by decide]
  decide
private theorem exists_9 : ∃ t : ℕ, collatzStep^[t] (16 * 9 + 7) = 1 := by
  refine ⟨15, ?_⟩
  decide
private theorem exists_10 : ∃ t : ℕ, collatzStep^[t] (16 * 10 + 7) = 1 := by
  refine ⟨67, ?_⟩
  rw [show 67 = 52 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 10 + 7) = 1438 by decide]
  rw [show 52 = 37 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1438) = 2051 by decide]
  rw [show 37 = 22 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (2051) = 488 by decide]
  rw [show 22 = 7 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (488) = 20 by decide]
  decide
private theorem exists_11 : ∃ t : ℕ, collatzStep^[t] (16 * 11 + 7) = 1 := by
  refine ⟨93, ?_⟩
  rw [show 93 = 78 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 11 + 7) = 263 by decide]
  rw [show 78 = 63 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (263) = 377 by decide]
  rw [show 63 = 48 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (377) = 3238 by decide]
  rw [show 48 = 33 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (3238) = 4616 by decide]
  rw [show 33 = 18 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (4616) = 184 by decide]
  rw [show 18 = 3 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (184) = 8 by decide]
  decide
private theorem exists_12 : ∃ t : ℕ, collatzStep^[t] (16 * 12 + 7) = 1 := by
  refine ⟨119, ?_⟩
  rw [show 119 = 104 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 12 + 7) = 286 by decide]
  rw [show 104 = 89 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (286) = 412 by decide]
  rw [show 89 = 74 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (412) = 593 by decide]
  rw [show 74 = 59 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (593) = 850 by decide]
  rw [show 59 = 44 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (850) = 7288 by decide]
  rw [show 44 = 29 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (7288) = 1732 by decide]
  rw [show 29 = 14 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1732) = 70 by decide]
  decide
private theorem exists_13 : ∃ t : ℕ, collatzStep^[t] (16 * 13 + 7) = 1 := by
  refine ⟨101, ?_⟩
  rw [show 101 = 86 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 13 + 7) = 310 by decide]
  rw [show 86 = 71 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (310) = 445 by decide]
  rw [show 71 = 56 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (445) = 638 by decide]
  rw [show 56 = 41 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (638) = 911 by decide]
  rw [show 41 = 26 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (911) = 1300 by decide]
  rw [show 26 = 11 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1300) = 53 by decide]
  decide
private theorem exists_14 : ∃ t : ℕ, collatzStep^[t] (16 * 14 + 7) = 1 := by
  refine ⟨127, ?_⟩
  rw [show 127 = 112 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 14 + 7) = 1984 by decide]
  rw [show 112 = 97 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1984) = 484 by decide]
  rw [show 97 = 82 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (484) = 700 by decide]
  rw [show 82 = 67 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (700) = 167 by decide]
  rw [show 67 = 52 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (167) = 1438 by decide]
  rw [show 52 = 37 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1438) = 2051 by decide]
  rw [show 37 = 22 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (2051) = 488 by decide]
  rw [show 22 = 7 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (488) = 20 by decide]
  decide
private theorem exists_15 : ∃ t : ℕ, collatzStep^[t] (16 * 15 + 7) = 1 := by
  refine ⟨47, ?_⟩
  rw [show 47 = 32 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 15 + 7) = 59 by decide]
  rw [show 32 = 17 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (59) = 88 by decide]
  rw [show 17 = 2 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (88) = 4 by decide]
  decide
private theorem exists_16 : ∃ t : ℕ, collatzStep^[t] (16 * 16 + 7) = 1 := by
  refine ⟨78, ?_⟩
  rw [show 78 = 63 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 16 + 7) = 377 by decide]
  rw [show 63 = 48 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (377) = 3238 by decide]
  rw [show 48 = 33 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (3238) = 4616 by decide]
  rw [show 33 = 18 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (4616) = 184 by decide]
  rw [show 18 = 3 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (184) = 8 by decide]
  decide
private theorem exists_17 : ∃ t : ℕ, collatzStep^[t] (16 * 17 + 7) = 1 := by
  refine ⟨42, ?_⟩
  rw [show 42 = 27 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 17 + 7) = 67 by decide]
  rw [show 27 = 12 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (67) = 17 by decide]
  decide
private theorem exists_18 : ∃ t : ℕ, collatzStep^[t] (16 * 18 + 7) = 1 := by
  refine ⟨55, ?_⟩
  rw [show 55 = 40 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 18 + 7) = 422 by decide]
  rw [show 40 = 25 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (422) = 101 by decide]
  rw [show 25 = 10 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (101) = 26 by decide]
  decide
private theorem exists_19 : ∃ t : ℕ, collatzStep^[t] (16 * 19 + 7) = 1 := by
  refine ⟨86, ?_⟩
  rw [show 86 = 71 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 19 + 7) = 445 by decide]
  rw [show 71 = 56 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (445) = 638 by decide]
  rw [show 56 = 41 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (638) = 911 by decide]
  rw [show 41 = 26 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (911) = 1300 by decide]
  rw [show 26 = 11 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1300) = 53 by decide]
  decide
private theorem exists_20 : ∃ t : ℕ, collatzStep^[t] (16 * 20 + 7) = 1 := by
  refine ⟨143, ?_⟩
  rw [show 143 = 128 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 20 + 7) = 2806 by decide]
  rw [show 128 = 113 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (2806) = 4000 by decide]
  rw [show 113 = 98 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (4000) = 161 by decide]
  rw [show 98 = 83 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (161) = 233 by decide]
  rw [show 83 = 68 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (233) = 334 by decide]
  rw [show 68 = 53 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (334) = 479 by decide]
  rw [show 53 = 38 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (479) = 4102 by decide]
  rw [show 38 = 23 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (4102) = 976 by decide]
  rw [show 23 = 8 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (976) = 40 by decide]
  decide
private theorem exists_21 : ∃ t : ℕ, collatzStep^[t] (16 * 21 + 7) = 1 := by
  refine ⟨125, ?_⟩
  rw [show 125 = 110 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 21 + 7) = 82 by decide]
  rw [show 110 = 95 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (82) = 121 by decide]
  rw [show 95 = 80 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (121) = 175 by decide]
  rw [show 80 = 65 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (175) = 251 by decide]
  rw [show 65 = 50 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (251) = 2158 by decide]
  rw [show 50 = 35 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (2158) = 3077 by decide]
  rw [show 35 = 20 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (3077) = 122 by decide]
  rw [show 20 = 5 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (122) = 5 by decide]
  decide
private theorem exists_22 : ∃ t : ℕ, collatzStep^[t] (16 * 22 + 7) = 1 := by
  refine ⟨50, ?_⟩
  rw [show 50 = 35 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 22 + 7) = 3077 by decide]
  rw [show 35 = 20 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (3077) = 122 by decide]
  rw [show 20 = 5 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (122) = 5 by decide]
  decide
private theorem exists_23 : ∃ t : ℕ, collatzStep^[t] (16 * 23 + 7) = 1 := by
  refine ⟨45, ?_⟩
  rw [show 45 = 30 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 23 + 7) = 538 by decide]
  rw [show 30 = 15 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (538) = 22 by decide]
  decide
private theorem exists_24 : ∃ t : ℕ, collatzStep^[t] (16 * 24 + 7) = 1 := by
  refine ⟨120, ?_⟩
  rw [show 120 = 105 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 24 + 7) = 94 by decide]
  rw [show 105 = 90 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (94) = 137 by decide]
  rw [show 90 = 75 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (137) = 1186 by decide]
  rw [show 75 = 60 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1186) = 283 by decide]
  rw [show 60 = 45 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (283) = 2429 by decide]
  rw [show 45 = 30 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (2429) = 577 by decide]
  rw [show 30 = 15 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (577) = 23 by decide]
  decide
private theorem exists_25 : ∃ t : ℕ, collatzStep^[t] (16 * 25 + 7) = 1 := by
  refine ⟨40, ?_⟩
  rw [show 40 = 25 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 25 + 7) = 98 by decide]
  rw [show 25 = 10 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (98) = 26 by decide]
  decide
private theorem exists_26 : ∃ t : ℕ, collatzStep^[t] (16 * 26 + 7) = 1 := by
  refine ⟨32, ?_⟩
  rw [show 32 = 17 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 26 + 7) = 604 by decide]
  rw [show 17 = 2 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (604) = 4 by decide]
  decide
private theorem exists_27 : ∃ t : ℕ, collatzStep^[t] (16 * 27 + 7) = 1 := by
  refine ⟨53, ?_⟩
  rw [show 53 = 38 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 27 + 7) = 628 by decide]
  rw [show 38 = 23 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (628) = 152 by decide]
  rw [show 23 = 8 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (152) = 40 by decide]
  decide
private theorem exists_28 : ∃ t : ℕ, collatzStep^[t] (16 * 28 + 7) = 1 := by
  refine ⟨40, ?_⟩
  rw [show 40 = 25 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 28 + 7) = 650 by decide]
  rw [show 25 = 10 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (650) = 160 by decide]
  decide
private theorem exists_29 : ∃ t : ℕ, collatzStep^[t] (16 * 29 + 7) = 1 := by
  refine ⟨128, ?_⟩
  rw [show 128 = 113 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 29 + 7) = 674 by decide]
  rw [show 113 = 98 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (674) = 970 by decide]
  rw [show 98 = 83 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (970) = 233 by decide]
  rw [show 83 = 68 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (233) = 334 by decide]
  rw [show 68 = 53 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (334) = 479 by decide]
  rw [show 53 = 38 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (479) = 4102 by decide]
  rw [show 38 = 23 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (4102) = 976 by decide]
  rw [show 23 = 8 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (976) = 40 by decide]
  decide
private theorem exists_block_0_14 (k : ℕ) (hlo : 0 ≤ k) (hhi : k ≤ 14) :
    ∃ t : ℕ, collatzStep^[t] (16 * k + 7) = 1 := by
  interval_cases k
  · exact exists_0
  · exact exists_1
  · exact exists_2
  · exact exists_3
  · exact exists_4
  · exact exists_5
  · exact exists_6
  · exact exists_7
  · exact exists_8
  · exact exists_9
  · exact exists_10
  · exact exists_11
  · exact exists_12
  · exact exists_13
  · exact exists_14
private theorem exists_block_15_29 (k : ℕ) (hlo : 15 ≤ k) (hhi : k ≤ 29) :
    ∃ t : ℕ, collatzStep^[t] (16 * k + 7) = 1 := by
  interval_cases k
  · exact exists_15
  · exact exists_16
  · exact exists_17
  · exact exists_18
  · exact exists_19
  · exact exists_20
  · exact exists_21
  · exact exists_22
  · exact exists_23
  · exact exists_24
  · exact exists_25
  · exact exists_26
  · exact exists_27
  · exact exists_28
  · exact exists_29

def H1 : Prop := ∀ k : ℕ, k ≤ 29 → ∃ t : ℕ, collatzStep^[t] (16 * k + 7) = 1

def H2 : Prop := ∀ k : ℕ, 29 < k → ∃ t : ℕ, collatzStep^[t] (16 * k + 7) = 1

theorem H1_holds : H1 := by
  intro k hk
  rcases Nat.lt_or_ge k 15 with h15 | h15
  · exact exists_block_0_14 k (Nat.zero_le k) (Nat.lt_succ_iff.mp h15)
  exact exists_block_15_29 k h15 hk

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R5_H1_R1.H1 := by
  intro h1 h2 k
  rcases Nat.lt_or_ge 29 k with h | h
  · exact h2 k h
  · exact h1 k h

end OMA.R_CollatzConjecture_collatz_conjecture_R5_H1_R1_H1_R1
