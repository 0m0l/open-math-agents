import OMAStatements.S_mo_457939
import Mathlib

/-!
Given N, pick i ≥ N with f i < 0 and j ≥ i with f j > 0. Let k be the least index ≥ i with
0 ≤ f k. Then k ≠ i, so k = m + 1 with i ≤ m and f m < 0; the step bound gives f k ≤ 0, so f k = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_457939.main := by
  intro f step neg pos N
  classical
  obtain ⟨i, hiN, hi⟩ := neg N
  obtain ⟨j, hji, hj⟩ := pos i
  have hP : ∃ k, i ≤ k ∧ 0 ≤ f k := ⟨j, hji, hj.le⟩
  obtain ⟨hk1, hk2⟩ := Nat.find_spec hP
  have hne : Nat.find hP ≠ i := by
    intro h
    rw [h] at hk2
    omega
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hP = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have him : i ≤ m := by omega
  have hm2 : f m < 0 := by
    have hmin := Nat.find_min hP (show m < Nat.find hP by omega)
    by_contra h
    exact hmin ⟨him, by omega⟩
  refine ⟨Nat.find hP, by omega, ?_⟩
  have hs := step m
  rw [← hm] at hs
  omega
