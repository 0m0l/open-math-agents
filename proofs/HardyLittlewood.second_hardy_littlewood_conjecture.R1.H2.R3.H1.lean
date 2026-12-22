import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R3
import Mathlib

/-! Agent: codex
Model: gpt-6.2-astra
-/

private abbrev rough (r i : ℕ) : Prop :=
  (r+i+1) % 2 ≠ 0 ∧ (r+i+1) % 3 ≠ 0 ∧ (r+i+1) % 5 ≠ 0 ∧ (r+i+1) % 7 ≠ 0

private def endpoints : List (ℕ × ℕ) := [(28, 9), (30, 10), (36, 11), (40, 12), (42, 13), (46, 14), (52, 15), (58, 16), (60, 17), (66, 18), (70, 19), (72, 20), (78, 21), (82, 22), (88, 23), (96, 24), (100, 25), (102, 26), (106, 27), (108, 28), (112, 29), (126, 30), (130, 31), (134, 32)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem cover : ∀ y : Fin 135, 27 ≤ y.val → ∃ p ∈ endpoints,
    y.val ≤ p.1 ∧ p.2 ≤ Nat.primeCounting y.val := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem table : ∀ p ∈ endpoints, ∀ r : Fin 210,
    Nat.count (rough r.val) p.1 ≤ p.2 := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R3.H1 := by
  intro r hr y hy hy'
  obtain ⟨p, hp, hle, hpi⟩ := cover ⟨y, by omega⟩ hy
  have ht := table p hp ⟨r, hr⟩
  exact (Nat.count_monotone (rough r) hle).trans (ht.trans hpi)
