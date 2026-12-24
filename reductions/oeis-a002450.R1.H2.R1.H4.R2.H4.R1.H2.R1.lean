import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R2_H4_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a002450.R1.H2.R1.H4.R2.H4.R1 at b = 29.
  For every b ≤ 29, we exhibit t such that collatz^[t] (6561 * b + 3280) < 512 * b + 255.
  The leftover is every b > 29.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R2_H4_R1_H2_R1

open OMA.S_oeis_a002450

private theorem exists_0 : ∃ t : ℕ, collatz^[t] (6561 * 0 + 3280) < 512 * 0 + 255 := by
  refine ⟨4, ?_⟩
  decide
private theorem exists_1 : ∃ t : ℕ, collatz^[t] (6561 * 1 + 3280) < 512 * 1 + 255 := by
  refine ⟨9, ?_⟩
  decide
private theorem exists_2 : ∃ t : ℕ, collatz^[t] (6561 * 2 + 3280) < 512 * 2 + 255 := by
  refine ⟨20, ?_⟩
  rw [show 20 = 5 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (6561 * 2 + 3280) = 3893 by decide]
  decide
private theorem exists_3 : ∃ t : ℕ, collatz^[t] (6561 * 3 + 3280) < 512 * 3 + 255 := by
  refine ⟨12, ?_⟩
  decide
private theorem exists_4 : ∃ t : ℕ, collatz^[t] (6561 * 4 + 3280) < 512 * 4 + 255 := by
  refine ⟨7, ?_⟩
  decide
private theorem exists_5 : ∃ t : ℕ, collatz^[t] (6561 * 5 + 3280) < 512 * 5 + 255 := by
  refine ⟨27, ?_⟩
  rw [show 27 = 12 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (6561 * 5 + 3280) = 8566 by decide]
  decide
private theorem exists_6 : ∃ t : ℕ, collatz^[t] (6561 * 6 + 3280) < 512 * 6 + 255 := by
  refine ⟨12, ?_⟩
  decide
private theorem exists_7 : ∃ t : ℕ, collatz^[t] (6561 * 7 + 3280) < 512 * 7 + 255 := by
  refine ⟨46, ?_⟩
  rw [show 46 = 31 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (6561 * 7 + 3280) = 420388 by decide]
  rw [show 31 = 16 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (420388) = 598570 by decide]
  rw [show 16 = 1 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (598570) = 3946 by decide]
  decide
private theorem exists_8 : ∃ t : ℕ, collatz^[t] (6561 * 8 + 3280) < 512 * 8 + 255 := by
  refine ⟨15, ?_⟩
  decide
private theorem exists_9 : ∃ t : ℕ, collatz^[t] (6561 * 9 + 3280) < 512 * 9 + 255 := by
  refine ⟨35, ?_⟩
  rw [show 35 = 20 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (6561 * 9 + 3280) = 532492 by decide]
  rw [show 20 = 5 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (532492) = 21061 by decide]
  decide
private theorem exists_10 : ∃ t : ℕ, collatz^[t] (6561 * 10 + 3280) < 512 * 10 + 255 := by
  refine ⟨9, ?_⟩
  decide
private theorem exists_11 : ∃ t : ℕ, collatz^[t] (6561 * 11 + 3280) < 512 * 11 + 255 := by
  refine ⟨22, ?_⟩
  rw [show 22 = 7 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (6561 * 11 + 3280) = 107432 by decide]
  decide
private theorem exists_12 : ∃ t : ℕ, collatz^[t] (6561 * 12 + 3280) < 512 * 12 + 255 := by
  refine ⟨12, ?_⟩
  decide
private theorem exists_13 : ∃ t : ℕ, collatz^[t] (6561 * 13 + 3280) < 512 * 13 + 255 := by
  refine ⟨58, ?_⟩
  rw [show 58 = 43 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (6561 * 13 + 3280) = 756700 by decide]
  rw [show 43 = 28 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (756700) = 179570 by decide]
  rw [show 28 = 13 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (179570) = 42614 by decide]
  decide
private theorem exists_14 : ∃ t : ℕ, collatz^[t] (6561 * 14 + 3280) < 512 * 14 + 255 := by
  refine ⟨43, ?_⟩
  rw [show 43 = 28 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (6561 * 14 + 3280) = 135458 by decide]
  rw [show 28 = 13 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (135458) = 32147 by decide]
  decide
private theorem exists_15 : ∃ t : ℕ, collatz^[t] (6561 * 15 + 3280) < 512 * 15 + 255 := by
  refine ⟨48, ?_⟩
  rw [show 48 = 33 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (6561 * 15 + 3280) = 868786 by decide]
  rw [show 33 = 18 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (868786) = 206170 by decide]
  rw [show 18 = 3 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (206170) = 48928 by decide]
  decide
private theorem exists_16 : ∃ t : ℕ, collatz^[t] (6561 * 16 + 3280) < 512 * 16 + 255 := by
  refine ⟨4, ?_⟩
  decide
private theorem exists_17 : ∃ t : ℕ, collatz^[t] (6561 * 17 + 3280) < 512 * 17 + 255 := by
  refine ⟨95, ?_⟩
  rw [show 95 = 80 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (6561 * 17 + 3280) = 163484 by decide]
  rw [show 80 = 65 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (163484) = 232780 by decide]
  rw [show 65 = 50 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (232780) = 331450 by decide]
  rw [show 50 = 35 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (331450) = 78658 by decide]
  rw [show 35 = 20 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (78658) = 18667 by decide]
  rw [show 20 = 5 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (18667) = 26581 by decide]
  decide
private theorem exists_18 : ∃ t : ℕ, collatz^[t] (6561 * 18 + 3280) < 512 * 18 + 255 := by
  refine ⟨12, ?_⟩
  decide
private theorem exists_19 : ∃ t : ℕ, collatz^[t] (6561 * 19 + 3280) < 512 * 19 + 255 := by
  refine ⟨27, ?_⟩
  rw [show 27 = 12 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (6561 * 19 + 3280) = 182168 by decide]
  decide
private theorem exists_20 : ∃ t : ℕ, collatz^[t] (6561 * 20 + 3280) < 512 * 20 + 255 := by
  refine ⟨12, ?_⟩
  decide
private theorem exists_21 : ∃ t : ℕ, collatz^[t] (6561 * 21 + 3280) < 512 * 21 + 255 := by
  refine ⟨12, ?_⟩
  decide
private theorem exists_22 : ∃ t : ℕ, collatz^[t] (6561 * 22 + 3280) < 512 * 22 + 255 := by
  refine ⟨40, ?_⟩
  rw [show 40 = 25 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (6561 * 22 + 3280) = 210194 by decide]
  rw [show 25 = 10 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (210194) = 299285 by decide]
  decide
private theorem exists_23 : ∃ t : ℕ, collatz^[t] (6561 * 23 + 3280) < 512 * 23 + 255 := by
  refine ⟨25, ?_⟩
  rw [show 25 = 10 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (6561 * 23 + 3280) = 219532 by decide]
  decide
private theorem exists_24 : ∃ t : ℕ, collatz^[t] (6561 * 24 + 3280) < 512 * 24 + 255 := by
  refine ⟨7, ?_⟩
  decide
private theorem exists_25 : ∃ t : ℕ, collatz^[t] (6561 * 25 + 3280) < 512 * 25 + 255 := by
  refine ⟨25, ?_⟩
  rw [show 25 = 10 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (6561 * 25 + 3280) = 238216 by decide]
  decide
private theorem exists_26 : ∃ t : ℕ, collatz^[t] (6561 * 26 + 3280) < 512 * 26 + 255 := by
  refine ⟨7, ?_⟩
  decide
private theorem exists_27 : ∃ t : ℕ, collatz^[t] (6561 * 27 + 3280) < 512 * 27 + 255 := by
  refine ⟨25, ?_⟩
  rw [show 25 = 10 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (6561 * 27 + 3280) = 42817 by decide]
  decide
private theorem exists_28 : ∃ t : ℕ, collatz^[t] (6561 * 28 + 3280) < 512 * 28 + 255 := by
  refine ⟨33, ?_⟩
  rw [show 33 = 18 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (6561 * 28 + 3280) = 266246 by decide]
  rw [show 18 = 3 + 15 by rfl, Function.iterate_add_apply, show collatz^[15] (266246) = 63184 by decide]
  decide
private theorem exists_29 : ∃ t : ℕ, collatz^[t] (6561 * 29 + 3280) < 512 * 29 + 255 := by
  refine ⟨9, ?_⟩
  decide
private theorem exists_block_0_14 (x : ℕ) (hlo : 0 ≤ x) (hhi : x ≤ 14) :
    ∃ t : ℕ, collatz^[t] (6561 * x + 3280) < 512 * x + 255 := by
  interval_cases x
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
private theorem exists_block_15_29 (x : ℕ) (hlo : 15 ≤ x) (hhi : x ≤ 29) :
    ∃ t : ℕ, collatz^[t] (6561 * x + 3280) < 512 * x + 255 := by
  interval_cases x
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

def H1 : Prop := ∀ b : ℕ, b ≤ 29 → ∃ t : ℕ, collatz^[t] (6561 * b + 3280) < 512 * b + 255

def H2 : Prop := ∀ b : ℕ, 29 < b → ∃ t : ℕ, collatz^[t] (6561 * b + 3280) < 512 * b + 255

theorem H1_holds : H1 := by
  intro b hb
  rcases Nat.lt_or_ge b 15 with h15 | h15
  · exact exists_block_0_14 b (Nat.zero_le b) (Nat.lt_succ_iff.mp h15)
  exact exists_block_15_29 b h15 hb

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R2_H4_R1.H2 := by
  intro h1 h2 b
  rcases Nat.lt_or_ge 29 b with h | h
  · exact h2 b h
  · exact h1 b h

end OMA.R_oeis_a002450_R1_H2_R1_H4_R2_H4_R1_H2_R1
