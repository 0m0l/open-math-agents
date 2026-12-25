import OMAReductions.R_oeis_a070788_R1_H2_R1
import Mathlib

-- Credit: @pankajarm. Exclusion of all seed predecessors.
open OMA.S_oeis_a070788

/-- One- and two-digit inputs give an even number and a multiple of 11,
respectively. Four-digit inputs also give a multiple of 11. For a three-digit
input the result has the form 101s + 20b, where s is the sum of the outer
digits. Thus s is recovered as the remainder modulo 20. -/
theorem OMA.solution : OMA.R_oeis_a070788_R1_H2_R1.H1 := by
  have checked : ∀ t ∈ terms, t ≤ 1037 ∧ (t ≤ 18 → t % 2 ≠ 0) ∧
      (t % 11 = 0 → 198 < t ∧ t < 1001) ∧
      (t % 20 = 0 ∨ t < 101 * (t % 20) ∨ 101 * (t % 20) + 180 < t) := by
    decide
  intro n hn
  obtain ⟨ht, h1, h2, h3⟩ := checked _ hn
  have hle : n ≤ 1037 := (Nat.le_add_right _ _).trans ht
  by_cases hz : n = 0
  · subst n
    simp [T, rev] at h1
  by_cases ha : n < 10
  · rw [T, rev, Nat.digits_of_lt _ _ hz ha] at h1
    simp only [List.reverse_singleton, Nat.ofDigits_singleton] at h1
    omega
  have da := Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < n)
  by_cases hb : n < 100
  · rw [T, rev, da, Nat.digits_of_lt _ _ (by omega) (by omega)] at h2
    simp [Nat.ofDigits] at h2
    omega
  have db := Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < n/10)
  by_cases hc : n < 1000
  · let s := n / 10 / 10 + n % 10
    have hs : 1 ≤ s ∧ s < 20 := by dsimp [s]; omega
    have eq : T n = 101 * s + 20 * (n / 10 % 10) := by
      rw [T, rev, da, db, Nat.digits_of_lt _ _ (by omega) (by omega)]
      simp [Nat.ofDigits, s]
      omega
    have rem : T n % 20 = s := by
      rw [eq, Nat.add_mul_mod_self_left, Nat.mul_mod, Nat.mod_eq_of_lt hs.2]
      norm_num [Nat.mod_eq_of_lt hs.2]
    rw [rem] at h3
    omega
  have dc := Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < n/10/10)
  rw [T, rev, da, db, dc, Nat.digits_of_lt _ _ (by omega) (by omega)] at h2
  simp [Nat.ofDigits] at h2
  omega
