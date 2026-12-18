import OMAStatements.S_mo_303323
import Mathlib.Tactic.Ring

open OMA.S_mo_303323

theorem OMA.solution : type_of% @OMA.S_mo_303323.main := by
  constructor
  · intro R _ A
    unfold minor2
    ring
  · intro n A hA i j hij
    have hi : (i : ℕ) < n := by
      have hjle : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
      exact lt_of_lt_of_le hij hjle
    unfold minor2 twistedShift
    by_cases hj : (j : ℕ) < n
    · simp only [hi, hj, ↓reduceDIte]
      have hlt : (⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩ : Fin (n + 1)) <
          ⟨(j : ℕ) + 1, Nat.succ_lt_succ hj⟩ := Nat.succ_lt_succ hij
      exact hA _ _ hlt
    · simp only [hi, hj, ↓reduceDIte]
      have heq : A 0 ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩ * -A 1 0 -
          A 1 ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩ * -A 0 0 =
          minor2 A 0 ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩ := by
        unfold minor2
        ring
      rw [heq]
      exact hA 0 ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩ (Nat.succ_pos (i : ℕ))
