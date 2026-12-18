import OMAStatements.S_oeis_a295293
import Mathlib

/-! A295293: closed form of the sum up to m (K = number of contributing i ≤ m) by induction, then the recurrence follows by `ring`. -/
open OMA.S_oeis_a295293 Finset

lemma c (n m : ℕ) (h : m ≤ n) :
    ((∑ i ∈ Icc 1 m, i * (n - i) * ((n - i + 1) % 2) : ℕ) : ℚ) =
      let q := n % 2
      let K := (m + q) / 2
      (↑K : ℚ) * ((↑K + 1) * (↑n + 2 * ↑q - (4 * ↑K + 2) / 3) - ↑q * (↑n + ↑q)) := by
  dsimp only
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), Nat.cast_add, ih (by omega)]
    generalize hq : n % 2 = q
    generalize hK : (m + q) / 2 = K
    generalize he : (m + q) % 2 = e
    rw [show (n - (m + 1) + 1) % 2 = e by omega, show (m + 1 + q) / 2 = K + e by omega]
    have : e < 2 := by omega
    interval_cases e
    · simp
    · push_cast [Nat.cast_sub h]
      linear_combination (n - m - 1 - (2 * K + 2 - q)) *
        (mod_cast (by omega : m + 1 + q = 2 * K + 2) : (m : ℚ) + 1 + q = 2 * K + 2)

theorem OMA.solution : type_of% @OMA.S_oeis_a295293.main := by
  intro n h
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 h.le
  qify
  simp only [Nat.reduceSubDiff, a, c, Nat.div_le_self, (by omega : ∀ y, (y + 4) % 2 = y % 2),
    (by omega : ∀ y q, ((y + 4) / 2 + q) / 2 = (y / 2 + q) / 2 + 1)]
  push_cast
  ring
