import OMAStatements.S_mo_303323
import Mathlib.Tactic.Ring

open OMA.S_mo_303323

theorem OMA.solution : type_of% @OMA.S_mo_303323.main := by
  constructor
  · intro R _ A
    unfold minor2
    ring
  · intro n A hA i j hij
    have hij' : (i : ℕ) < (j : ℕ) := hij
    have hjBound := j.isLt
    have hi : (i : ℕ) < n := by omega
    let i' : Fin (n + 1) := ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩
    by_cases hj : (j : ℕ) < n
    · let j' : Fin (n + 1) := ⟨(j : ℕ) + 1, Nat.succ_lt_succ hj⟩
      have h' : i' < j' := Nat.succ_lt_succ hij'
      simpa only [minor2, twistedShift, dif_pos hi, dif_pos hj] using hA i' j' h'
    · have h' : (0 : Fin (n + 1)) < i' := by
        change 0 < (i : ℕ) + 1
        exact Nat.succ_pos _
      calc
        0 ≤ minor2 A 0 i' := hA 0 i' h'
        _ = minor2 (twistedShift A) i j := by
          simp only [minor2, twistedShift, dif_pos hi, dif_neg hj, i']
          ring
