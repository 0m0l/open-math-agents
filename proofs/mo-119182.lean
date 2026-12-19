import OMAStatements.S_mo_119182
import Mathlib

namespace OMA.P_mo_119182

open OMA.S_mo_119182

theorem a_pos {q : ℝ} (hq : 0 < q) : ∀ p, 0 < a q p := by
  intro p
  induction p with
  | zero => simp [a]
  | succ p ih =>
    simp only [a]
    have : 0 ≤ ((p : ℝ) + 1) / q * a q p := by positivity
    linarith

theorem b_pos {q : ℝ} (hq : 0 < q) : ∀ p, 0 < b q p := by
  intro p
  induction p with
  | zero => simp only [b]; positivity
  | succ p ih =>
    simp only [b]
    have := a_pos hq (p + 1)
    positivity

end OMA.P_mo_119182

open OMA.P_mo_119182 OMA.S_mo_119182 in
theorem OMA.solution : type_of% @OMA.S_mo_119182.main := by
  intro n M N hn hN0 hM1 hNp hMp
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  set X := M (n - 1) with hX
  set w := X / n - 1 with hw
  have L1 : ∀ p, p ≤ n - 2 → N p = X - w * a n p := by
    intro p
    induction p with
    | zero =>
      intro _
      rw [hN0]
      simp only [a]
      rw [hw]
      field_simp
      ring
    | succ p ih =>
      intro hp
      have h := hNp (p + 1) (by omega) hp
      rw [h, show p + 1 - 1 = p from rfl, ih (by omega)]
      simp only [a]
      rw [hw]
      push_cast
      field_simp
      ring
  have L2 : ∀ p, p + 1 ≤ n - 1 → M (p + 1) = X - (w * b n p - a n p) := by
    intro p
    induction p with
    | zero =>
      intro _
      rw [hM1, L1 0 (by omega)]
      simp only [a, b]
      rw [hw]
      field_simp
      ring
    | succ p ih =>
      intro hp
      have h := hMp (p + 2) (by omega) (by omega)
      rw [h, show p + 2 - 1 = p + 1 from rfl, L1 (p + 1) (by omega), ih (by omega)]
      simp only [a, b]
      rw [hw]
      push_cast
      field_simp
      ring
  have key := L2 (n - 2) (by omega)
  rw [show n - 2 + 1 = n - 1 by omega] at key
  have hb := b_pos (show (0 : ℝ) < n by positivity) (n - 2)
  have hwb : w * b n (n - 2) = a n (n - 2) := by
    have : X = X - (w * b n (n - 2) - a n (n - 2)) := key
    linarith
  have hw' : w = a n (n - 2) / b n (n - 2) := by
    rw [eq_div_iff hb.ne']; exact hwb
  have : X = n * (w + 1) := by rw [hw]; field_simp; ring
  rw [this, hw']
  ring
