import OMAReductions.R_oeis_a324037_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a324037.R1 at n = 29.
  For every n ≤ 29, we exhibit k such that fs^[k] (1 + 2 * n) = 1.
  The leftover is every n > 29.
-/

namespace OMA.R_oeis_a324037_R1_H1_R1

open OMA.S_oeis_a324037

private theorem exists_0 : ∃ k, fs^[k] (1 + 2 * 0) = 1 := by
  exact ⟨0, rfl⟩
private theorem exists_1 : ∃ k, fs^[k] (1 + 2 * 1) = 1 := by
  refine ⟨2, ?_⟩
  decide
private theorem exists_2 : ∃ k, fs^[k] (1 + 2 * 2) = 1 := by
  refine ⟨1, ?_⟩
  decide
private theorem exists_3 : ∃ k, fs^[k] (1 + 2 * 3) = 1 := by
  refine ⟨6, ?_⟩
  decide
private theorem exists_4 : ∃ k, fs^[k] (1 + 2 * 4) = 1 := by
  refine ⟨7, ?_⟩
  decide
private theorem exists_5 : ∃ k, fs^[k] (1 + 2 * 5) = 1 := by
  refine ⟨5, ?_⟩
  decide
private theorem exists_6 : ∃ k, fs^[k] (1 + 2 * 6) = 1 := by
  refine ⟨3, ?_⟩
  decide
private theorem exists_7 : ∃ k, fs^[k] (1 + 2 * 7) = 1 := by
  refine ⟨7, ?_⟩
  decide
private theorem exists_8 : ∃ k, fs^[k] (1 + 2 * 8) = 1 := by
  refine ⟨4, ?_⟩
  decide
private theorem exists_9 : ∃ k, fs^[k] (1 + 2 * 9) = 1 := by
  refine ⟨8, ?_⟩
  decide
private theorem exists_10 : ∃ k, fs^[k] (1 + 2 * 10) = 1 := by
  refine ⟨2, ?_⟩
  decide
private theorem exists_11 : ∃ k, fs^[k] (1 + 2 * 11) = 1 := by
  refine ⟨6, ?_⟩
  decide
private theorem exists_12 : ∃ k, fs^[k] (1 + 2 * 12) = 1 := by
  refine ⟨9, ?_⟩
  decide
private theorem exists_13 : ∃ k, fs^[k] (1 + 2 * 13) = 1 := by
  refine ⟨48, ?_⟩
  rw [show 48 = 33 + 15 by rfl, Function.iterate_add_apply, show fs^[15] (1 + 2 * 13) = 395 by decide]
  rw [show 33 = 18 + 15 by rfl, Function.iterate_add_apply, show fs^[15] (395) = 607 by decide]
  rw [show 18 = 3 + 15 by rfl, Function.iterate_add_apply, show fs^[15] (607) = 13 by decide]
  decide
private theorem exists_14 : ∃ k, fs^[k] (1 + 2 * 14) = 1 := by
  refine ⟨7, ?_⟩
  decide
private theorem exists_15 : ∃ k, fs^[k] (1 + 2 * 15) = 1 := by
  refine ⟨46, ?_⟩
  rw [show 46 = 31 + 15 by rfl, Function.iterate_add_apply, show fs^[15] (1 + 2 * 15) = 445 by decide]
  rw [show 31 = 16 + 15 by rfl, Function.iterate_add_apply, show fs^[15] (445) = 1367 by decide]
  rw [show 16 = 1 + 15 by rfl, Function.iterate_add_apply, show fs^[15] (1367) = 5 by decide]
  decide
private theorem exists_16 : ∃ k, fs^[k] (1 + 2 * 16) = 1 := by
  refine ⟨10, ?_⟩
  decide
private theorem exists_17 : ∃ k, fs^[k] (1 + 2 * 17) = 1 := by
  refine ⟨5, ?_⟩
  decide
private theorem exists_18 : ∃ k, fs^[k] (1 + 2 * 18) = 1 := by
  refine ⟨8, ?_⟩
  decide
private theorem exists_19 : ∃ k, fs^[k] (1 + 2 * 19) = 1 := by
  refine ⟨14, ?_⟩
  decide
private theorem exists_20 : ∃ k, fs^[k] (1 + 2 * 20) = 1 := by
  refine ⟨47, ?_⟩
  rw [show 47 = 32 + 15 by rfl, Function.iterate_add_apply, show fs^[15] (1 + 2 * 20) = 593 by decide]
  rw [show 32 = 17 + 15 by rfl, Function.iterate_add_apply, show fs^[15] (593) = 911 by decide]
  rw [show 17 = 2 + 15 by rfl, Function.iterate_add_apply, show fs^[15] (911) = 3 by decide]
  decide
private theorem exists_21 : ∃ k, fs^[k] (1 + 2 * 21) = 1 := by
  refine ⟨11, ?_⟩
  decide
private theorem exists_22 : ∃ k, fs^[k] (1 + 2 * 22) = 1 := by
  refine ⟨6, ?_⟩
  decide
private theorem exists_23 : ∃ k, fs^[k] (1 + 2 * 23) = 1 := by
  refine ⟨45, ?_⟩
  rw [show 45 = 30 + 15 by rfl, Function.iterate_add_apply, show fs^[15] (1 + 2 * 23) = 111 by decide]
  rw [show 30 = 15 + 15 by rfl, Function.iterate_add_apply, show fs^[15] (111) = 2051 by decide]
  decide
private theorem exists_24 : ∃ k, fs^[k] (1 + 2 * 24) = 1 := by
  refine ⟨9, ?_⟩
  decide
private theorem exists_25 : ∃ k, fs^[k] (1 + 2 * 25) = 1 := by
  refine ⟨10, ?_⟩
  decide
private theorem exists_26 : ∃ k, fs^[k] (1 + 2 * 26) = 1 := by
  refine ⟨4, ?_⟩
  decide
private theorem exists_27 : ∃ k, fs^[k] (1 + 2 * 27) = 1 := by
  refine ⟨49, ?_⟩
  rw [show 49 = 34 + 15 by rfl, Function.iterate_add_apply, show fs^[15] (1 + 2 * 27) = 263 by decide]
  rw [show 34 = 19 + 15 by rfl, Function.iterate_add_apply, show fs^[15] (263) = 2429 by decide]
  rw [show 19 = 4 + 15 by rfl, Function.iterate_add_apply, show fs^[15] (2429) = 53 by decide]
  decide
private theorem exists_28 : ∃ k, fs^[k] (1 + 2 * 28) = 1 := by
  refine ⟨12, ?_⟩
  decide
private theorem exists_29 : ∃ k, fs^[k] (1 + 2 * 29) = 1 := by
  refine ⟨13, ?_⟩
  decide
private theorem exists_block_0_14 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 14) :
    ∃ k, fs^[k] (1 + 2 * n) = 1 := by
  interval_cases n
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
private theorem exists_block_15_29 (n : ℕ) (hlo : 15 ≤ n) (hhi : n ≤ 29) :
    ∃ k, fs^[k] (1 + 2 * n) = 1 := by
  interval_cases n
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

def H1 : Prop := ∀ n : ℕ, n ≤ 29 → ∃ k, fs^[k] (1 + 2 * n) = 1

def H2 : Prop := ∀ n : ℕ, 29 < n → ∃ k, fs^[k] (1 + 2 * n) = 1

theorem H1_holds : H1 := by
  intro n hn
  rcases Nat.lt_or_ge n 15 with h15 | h15
  · exact exists_block_0_14 n (Nat.zero_le n) (Nat.lt_succ_iff.mp h15)
  exact exists_block_15_29 n h15 hn

theorem main : H1 → H2 → OMA.R_oeis_a324037_R1.H1 := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 29 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a324037_R1_H1_R1
