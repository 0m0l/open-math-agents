import OMAReductions.R_CollatzConjecture_collatz_conjecture_R5_H1_R1
import Mathlib

/-!
  Threshold split for H3 of CollatzConjecture.collatz_conjecture.R5.H1.R1 at k = 29.
  For every k ≤ 29, we exhibit t such that collatzStep^[t] (16 * k + 15) = 1.
  The leftover is every k > 29.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R5_H1_R1_H3_R1

open CollatzConjecture

private theorem exists_0 : ∃ t : ℕ, collatzStep^[t] (16 * 0 + 15) = 1 := by
  refine ⟨17, ?_⟩
  rw [show 17 = 2 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 0 + 15) = 4 by decide]
  decide
private theorem exists_1 : ∃ t : ℕ, collatzStep^[t] (16 * 1 + 15) = 1 := by
  refine ⟨106, ?_⟩
  rw [show 106 = 91 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 1 + 15) = 274 by decide]
  rw [show 91 = 76 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (274) = 395 by decide]
  rw [show 76 = 61 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (395) = 566 by decide]
  rw [show 61 = 46 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (566) = 4858 by decide]
  rw [show 46 = 31 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (4858) = 1154 by decide]
  rw [show 31 = 16 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1154) = 46 by decide]
  rw [show 16 = 1 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (46) = 2 by decide]
  decide
private theorem exists_2 : ∃ t : ℕ, collatzStep^[t] (16 * 2 + 15) = 1 := by
  refine ⟨104, ?_⟩
  rw [show 104 = 89 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 2 + 15) = 412 by decide]
  rw [show 89 = 74 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (412) = 593 by decide]
  rw [show 74 = 59 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (593) = 850 by decide]
  rw [show 59 = 44 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (850) = 7288 by decide]
  rw [show 44 = 29 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (7288) = 1732 by decide]
  rw [show 29 = 14 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1732) = 70 by decide]
  decide
private theorem exists_3 : ∃ t : ℕ, collatzStep^[t] (16 * 3 + 15) = 1 := by
  refine ⟨107, ?_⟩
  rw [show 107 = 92 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 3 + 15) = 91 by decide]
  rw [show 92 = 77 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (91) = 790 by decide]
  rw [show 77 = 62 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (790) = 1132 by decide]
  rw [show 62 = 47 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1132) = 1619 by decide]
  rw [show 47 = 32 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1619) = 2308 by decide]
  rw [show 32 = 17 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (2308) = 92 by decide]
  rw [show 17 = 2 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (92) = 4 by decide]
  decide
private theorem exists_4 : ∃ t : ℕ, collatzStep^[t] (16 * 4 + 15) = 1 := by
  refine ⟨35, ?_⟩
  rw [show 35 = 20 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 4 + 15) = 19 by decide]
  rw [show 20 = 5 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (19) = 5 by decide]
  decide
private theorem exists_5 : ∃ t : ℕ, collatzStep^[t] (16 * 5 + 15) = 1 := by
  refine ⟨105, ?_⟩
  rw [show 105 = 90 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 5 + 15) = 137 by decide]
  rw [show 90 = 75 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (137) = 1186 by decide]
  rw [show 75 = 60 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1186) = 283 by decide]
  rw [show 60 = 45 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (283) = 2429 by decide]
  rw [show 45 = 30 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (2429) = 577 by decide]
  rw [show 30 = 15 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (577) = 23 by decide]
  decide
private theorem exists_6 : ∃ t : ℕ, collatzStep^[t] (16 * 6 + 15) = 1 := by
  refine ⟨69, ?_⟩
  rw [show 69 = 54 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 6 + 15) = 958 by decide]
  rw [show 54 = 39 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (958) = 1367 by decide]
  rw [show 39 = 24 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1367) = 325 by decide]
  rw [show 24 = 9 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (325) = 80 by decide]
  decide
private theorem exists_7 : ∃ t : ℕ, collatzStep^[t] (16 * 7 + 15) = 1 := by
  refine ⟨46, ?_⟩
  rw [show 46 = 31 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 7 + 15) = 1093 by decide]
  rw [show 31 = 16 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1093) = 44 by decide]
  rw [show 16 = 1 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (44) = 2 by decide]
  decide
private theorem exists_8 : ∃ t : ℕ, collatzStep^[t] (16 * 8 + 15) = 1 := by
  refine ⟨103, ?_⟩
  rw [show 103 = 88 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 8 + 15) = 206 by decide]
  rw [show 88 = 73 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (206) = 1780 by decide]
  rw [show 73 = 58 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1780) = 425 by decide]
  rw [show 58 = 43 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (425) = 3644 by decide]
  rw [show 43 = 28 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (3644) = 866 by decide]
  rw [show 28 = 13 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (866) = 35 by decide]
  decide
private theorem exists_9 : ∃ t : ℕ, collatzStep^[t] (16 * 9 + 15) = 1 := by
  refine ⟨54, ?_⟩
  rw [show 54 = 39 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 9 + 15) = 1367 by decide]
  rw [show 39 = 24 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1367) = 325 by decide]
  rw [show 24 = 9 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (325) = 80 by decide]
  decide
private theorem exists_10 : ∃ t : ℕ, collatzStep^[t] (16 * 10 + 15) = 1 := by
  refine ⟨80, ?_⟩
  rw [show 80 = 65 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 10 + 15) = 251 by decide]
  rw [show 65 = 50 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (251) = 2158 by decide]
  rw [show 50 = 35 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (2158) = 3077 by decide]
  rw [show 35 = 20 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (3077) = 122 by decide]
  rw [show 20 = 5 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (122) = 5 by decide]
  decide
private theorem exists_11 : ∃ t : ℕ, collatzStep^[t] (16 * 11 + 15) = 1 := by
  refine ⟨44, ?_⟩
  rw [show 44 = 29 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 11 + 15) = 1640 by decide]
  rw [show 29 = 14 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1640) = 11 by decide]
  decide
private theorem exists_12 : ∃ t : ℕ, collatzStep^[t] (16 * 12 + 15) = 1 := by
  refine ⟨88, ?_⟩
  rw [show 88 = 73 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 12 + 15) = 1780 by decide]
  rw [show 73 = 58 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1780) = 425 by decide]
  rw [show 58 = 43 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (425) = 3644 by decide]
  rw [show 43 = 28 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (3644) = 866 by decide]
  rw [show 28 = 13 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (866) = 35 by decide]
  decide
private theorem exists_13 : ∃ t : ℕ, collatzStep^[t] (16 * 13 + 15) = 1 := by
  refine ⟨70, ?_⟩
  rw [show 70 = 55 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 13 + 15) = 319 by decide]
  rw [show 55 = 40 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (319) = 2734 by decide]
  rw [show 40 = 25 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (2734) = 650 by decide]
  rw [show 25 = 10 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (650) = 160 by decide]
  decide
private theorem exists_14 : ∃ t : ℕ, collatzStep^[t] (16 * 14 + 15) = 1 := by
  refine ⟨52, ?_⟩
  rw [show 52 = 37 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 14 + 15) = 2051 by decide]
  rw [show 37 = 22 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (2051) = 488 by decide]
  rw [show 22 = 7 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (488) = 20 by decide]
  decide
private theorem exists_15 : ∃ t : ℕ, collatzStep^[t] (16 * 15 + 15) = 1 := by
  refine ⟨47, ?_⟩
  rw [show 47 = 32 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 15 + 15) = 13120 by decide]
  rw [show 32 = 17 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (13120) = 88 by decide]
  rw [show 17 = 2 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (88) = 4 by decide]
  decide
private theorem exists_16 : ∃ t : ℕ, collatzStep^[t] (16 * 16 + 15) = 1 := by
  refine ⟨42, ?_⟩
  rw [show 42 = 27 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 16 + 15) = 65 by decide]
  rw [show 27 = 12 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (65) = 17 by decide]
  decide
private theorem exists_17 : ∃ t : ℕ, collatzStep^[t] (16 * 17 + 15) = 1 := by
  refine ⟨42, ?_⟩
  rw [show 42 = 27 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 17 + 15) = 410 by decide]
  rw [show 27 = 12 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (410) = 17 by decide]
  decide
private theorem exists_18 : ∃ t : ℕ, collatzStep^[t] (16 * 18 + 15) = 1 := by
  refine ⟨42, ?_⟩
  rw [show 42 = 27 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 18 + 15) = 433 by decide]
  rw [show 27 = 12 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (433) = 106 by decide]
  decide
private theorem exists_19 : ∃ t : ℕ, collatzStep^[t] (16 * 19 + 15) = 1 := by
  refine ⟨55, ?_⟩
  rw [show 55 = 40 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 19 + 15) = 2734 by decide]
  rw [show 40 = 25 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (2734) = 650 by decide]
  rw [show 25 = 10 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (650) = 160 by decide]
  decide
private theorem exists_20 : ∃ t : ℕ, collatzStep^[t] (16 * 20 + 15) = 1 := by
  refine ⟨68, ?_⟩
  rw [show 68 = 53 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 20 + 15) = 479 by decide]
  rw [show 53 = 38 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (479) = 4102 by decide]
  rw [show 38 = 23 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (4102) = 976 by decide]
  rw [show 23 = 8 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (976) = 40 by decide]
  decide
private theorem exists_21 : ∃ t : ℕ, collatzStep^[t] (16 * 21 + 15) = 1 := by
  refine ⟨81, ?_⟩
  rw [show 81 = 66 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 21 + 15) = 502 by decide]
  rw [show 66 = 51 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (502) = 719 by decide]
  rw [show 51 = 36 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (719) = 6154 by decide]
  rw [show 36 = 21 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (6154) = 244 by decide]
  rw [show 21 = 6 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (244) = 10 by decide]
  decide
private theorem exists_22 : ∃ t : ℕ, collatzStep^[t] (16 * 22 + 15) = 1 := by
  refine ⟨45, ?_⟩
  rw [show 45 = 30 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 22 + 15) = 524 by decide]
  rw [show 30 = 15 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (524) = 22 by decide]
  decide
private theorem exists_23 : ∃ t : ℕ, collatzStep^[t] (16 * 23 + 15) = 1 := by
  refine ⟨45, ?_⟩
  rw [show 45 = 30 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 23 + 15) = 3280 by decide]
  rw [show 30 = 15 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (3280) = 22 by decide]
  decide
private theorem exists_24 : ∃ t : ℕ, collatzStep^[t] (16 * 24 + 15) = 1 := by
  refine ⟨120, ?_⟩
  rw [show 120 = 105 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 24 + 15) = 95 by decide]
  rw [show 105 = 90 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (95) = 137 by decide]
  rw [show 90 = 75 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (137) = 1186 by decide]
  rw [show 75 = 60 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1186) = 283 by decide]
  rw [show 60 = 45 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (283) = 2429 by decide]
  rw [show 45 = 30 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (2429) = 577 by decide]
  rw [show 30 = 15 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (577) = 23 by decide]
  decide
private theorem exists_25 : ∃ t : ℕ, collatzStep^[t] (16 * 25 + 15) = 1 := by
  refine ⟨133, ?_⟩
  rw [show 133 = 118 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 25 + 15) = 3554 by decide]
  rw [show 118 = 103 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (3554) = 142 by decide]
  rw [show 103 = 88 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (142) = 206 by decide]
  rw [show 88 = 73 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (206) = 1780 by decide]
  rw [show 73 = 58 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (1780) = 425 by decide]
  rw [show 58 = 43 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (425) = 3644 by decide]
  rw [show 43 = 28 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (3644) = 866 by decide]
  rw [show 28 = 13 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (866) = 35 by decide]
  decide
private theorem exists_26 : ∃ t : ℕ, collatzStep^[t] (16 * 26 + 15) = 1 := by
  refine ⟨40, ?_⟩
  rw [show 40 = 25 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 26 + 15) = 616 by decide]
  rw [show 25 = 10 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (616) = 26 by decide]
  decide
private theorem exists_27 : ∃ t : ℕ, collatzStep^[t] (16 * 27 + 15) = 1 := by
  refine ⟨97, ?_⟩
  rw [show 97 = 82 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 27 + 15) = 3827 by decide]
  rw [show 82 = 67 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (3827) = 5453 by decide]
  rw [show 67 = 52 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (5453) = 7774 by decide]
  rw [show 52 = 37 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (7774) = 11072 by decide]
  rw [show 37 = 22 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (11072) = 74 by decide]
  rw [show 22 = 7 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (74) = 20 by decide]
  decide
private theorem exists_28 : ∃ t : ℕ, collatzStep^[t] (16 * 28 + 15) = 1 := by
  refine ⟨128, ?_⟩
  rw [show 128 = 113 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 28 + 15) = 661 by decide]
  rw [show 113 = 98 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (661) = 161 by decide]
  rw [show 98 = 83 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (161) = 233 by decide]
  rw [show 83 = 68 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (233) = 334 by decide]
  rw [show 68 = 53 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (334) = 479 by decide]
  rw [show 53 = 38 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (479) = 4102 by decide]
  rw [show 38 = 23 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (4102) = 976 by decide]
  rw [show 23 = 8 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (976) = 40 by decide]
  decide
private theorem exists_29 : ∃ t : ℕ, collatzStep^[t] (16 * 29 + 15) = 1 := by
  refine ⟨53, ?_⟩
  rw [show 53 = 38 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (16 * 29 + 15) = 4102 by decide]
  rw [show 38 = 23 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (4102) = 976 by decide]
  rw [show 23 = 8 + 15 by rfl, Function.iterate_add_apply, show collatzStep^[15] (976) = 40 by decide]
  decide
private theorem exists_block_0_14 (k : ℕ) (hlo : 0 ≤ k) (hhi : k ≤ 14) :
    ∃ t : ℕ, collatzStep^[t] (16 * k + 15) = 1 := by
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
    ∃ t : ℕ, collatzStep^[t] (16 * k + 15) = 1 := by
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

def H1 : Prop := ∀ k : ℕ, k ≤ 29 → ∃ t : ℕ, collatzStep^[t] (16 * k + 15) = 1

def H2 : Prop := ∀ k : ℕ, 29 < k → ∃ t : ℕ, collatzStep^[t] (16 * k + 15) = 1

theorem H1_holds : H1 := by
  intro k hk
  rcases Nat.lt_or_ge k 15 with h15 | h15
  · exact exists_block_0_14 k (Nat.zero_le k) (Nat.lt_succ_iff.mp h15)
  exact exists_block_15_29 k h15 hk

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R5_H1_R1.H3 := by
  intro h1 h2 k
  rcases Nat.lt_or_ge 29 k with h | h
  · exact h2 k h
  · exact h1 k h

end OMA.R_CollatzConjecture_collatz_conjecture_R5_H1_R1_H3_R1
