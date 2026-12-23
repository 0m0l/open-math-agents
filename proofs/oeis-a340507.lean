import OMAStatements.S_oeis_a340507
import Mathlib

open OMA.S_oeis_a340507

theorem OMA.solution : type_of% @OMA.S_oeis_a340507.main := by
  intro n
  have h1 := Nat.sqrt_le' (8 * n + 1)
  have h2 := Nat.lt_succ_sqrt' (8 * n + 1)
  have hs : 1 ≤ (8 * n + 1).sqrt := Nat.le_sqrt.2 (by omega)
  have : 2 * row n + 1 ≤ (8 * n + 1).sqrt ∧ (8 * n + 1).sqrt ≤ 2 * row n + 2 := by unfold row; omega
  have : row n * (row n + 1) ≤ 2 * n ∧ 2 * n < (row n + 1) * (row n + 2) := by constructor <;> nlinarith
  have := Nat.div_mul_cancel (Nat.even_mul_succ_self (row n)).two_dvd
  have : (row n + 1) * (row n + 2) = row n * (row n + 1) + 2 * (row n + 1) := by ring
  have : pointY n ≤ row n ∧ 2 * n = row n * (row n + 1) + 2 * pointY n := by unfold pointY; omega
  unfold difference pointX
  generalize row n = r, pointY n = y at *
  rw [this.2, show (r * (r + 1) + 2 * y).sqrt = if r - y < y then r + 1 else r by
    rcases (by omega : r + 1 ≤ 2 * y ∧ r - y < y ∨ 2 * y ≤ r ∧ ¬r - y < y) with ⟨h, g⟩ | ⟨h, g⟩ <;>
      simp only [g, if_true, if_false] <;> rw [eq_comm, Nat.eq_sqrt] <;> constructor <;> nlinarith]
  simp only [variantX, originalX, abs_eq_max_neg]
  split_ifs <;> omega
