import OMAStatements.S_mo_455840
import Mathlib

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
open OMA.S_mo_455840 in
theorem OMA.solution : type_of% @OMA.S_mo_455840.main := by
  intro u h0 h1 i j h
  -- no ccc and no bbb
  have fA : ∀ x : Fin 4, ¬(sub x 0 = 2 ∧ sub x 1 = 2) := by decide
  have fB : ∀ x : Fin 4, ¬(sub x 0 = 1 ∧ sub x 1 = 1) := by decide
  have A : ∀ m, ¬(u m = 2 ∧ u (m + 1) = 2 ∧ u (m + 2) = 2) := by
    rintro m ⟨a, b, c⟩
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [h0] at a; rw [h1] at b
      exact fA _ ⟨a, b⟩
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, h0] at b
      rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, h1] at c
      exact fA _ ⟨b, c⟩
  have B : ∀ m, ¬(u m = 1 ∧ u (m + 1) = 1 ∧ u (m + 2) = 1) := by
    rintro m ⟨a, b, c⟩
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [h0] at a; rw [h1] at b
      exact fB _ ⟨a, b⟩
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, h0] at b
      rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, h1] at c
      exact fB _ ⟨b, c⟩
  -- no adad and no cbcb
  have fC : ∀ x : Fin 4, ¬(sub x 0 = 0 ∧ sub x 1 = 3) := by decide
  have fD : ∀ x : Fin 4, ¬(sub x 0 = 2 ∧ sub x 1 = 1) := by decide
  have gC : ∀ x y z : Fin 4, sub x 1 = 0 → sub y 0 = 3 → sub z 0 = 3 →
      x = 2 ∧ y = 2 ∧ z = 2 := by decide
  have gD : ∀ x y z : Fin 4, sub x 1 = 2 → sub y 0 = 1 → sub z 0 = 1 →
      x = 1 ∧ y = 1 ∧ z = 1 := by decide
  have C : ∀ n, ¬(u n = 0 ∧ u (n + 1) = 3 ∧ u (n + 2) = 0 ∧ u (n + 3) = 3) := by
    rintro n ⟨a, b, c, d⟩
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [h0] at a; rw [h1] at b
      exact fC _ ⟨a, b⟩
    · rw [h1] at a
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, h0] at b
      rw [show 2 * k + 1 + 3 = 2 * (k + 2) by ring, h0] at d
      exact A k (gC _ _ _ a b d)
  have D : ∀ n, ¬(u n = 2 ∧ u (n + 1) = 1 ∧ u (n + 2) = 2 ∧ u (n + 3) = 1) := by
    rintro n ⟨a, b, c, d⟩
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [h0] at a; rw [h1] at b
      exact fD _ ⟨a, b⟩
    · rw [h1] at a
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, h0] at b
      rw [show 2 * k + 1 + 3 = 2 * (k + 2) by ring, h0] at d
      exact B k (gD _ _ _ a b d)
  have step : ∀ x y y' : Fin 4, sub x 0 = sub y 1 → sub x 1 = sub y' 0 →
      y = ![2, 0, 3, 1] x ∧ y' = ![1, 3, 0, 2] x := by decide
  have fin : ∀ x0 x1 x2 x3 : Fin 4, (![1, 3, 0, 2] : Fin 4 → Fin 4) x0 = ![2, 0, 3, 1] x1 →
      (![1, 3, 0, 2] : Fin 4 → Fin 4) x1 = ![2, 0, 3, 1] x2 →
      (![1, 3, 0, 2] : Fin 4 → Fin 4) x2 = ![2, 0, 3, 1] x3 →
      ((x0 = 0 ∧ x1 = 3 ∧ x2 = 0 ∧ x3 = 3) ∨ (x0 = 2 ∧ x1 = 1 ∧ x2 = 2 ∧ x3 = 1)) ∨
      (((![2, 0, 3, 1] : Fin 4 → Fin 4) x0 = 0 ∧ (![2, 0, 3, 1] : Fin 4 → Fin 4) x1 = 3 ∧
          (![2, 0, 3, 1] : Fin 4 → Fin 4) x2 = 0 ∧ (![2, 0, 3, 1] : Fin 4 → Fin 4) x3 = 3) ∨
        ((![2, 0, 3, 1] : Fin 4 → Fin 4) x0 = 2 ∧ (![2, 0, 3, 1] : Fin 4 → Fin 4) x1 = 1 ∧
          (![2, 0, 3, 1] : Fin 4 → Fin 4) x2 = 2 ∧ (![2, 0, 3, 1] : Fin 4 → Fin 4) x3 = 1)) ∨
      (((![2, 0, 3, 1] : Fin 4 → Fin 4) x1 = 0 ∧ (![2, 0, 3, 1] : Fin 4 → Fin 4) x2 = 3 ∧
          (![2, 0, 3, 1] : Fin 4 → Fin 4) x3 = 0 ∧ (![1, 3, 0, 2] : Fin 4 → Fin 4) x3 = 3) ∨
        ((![2, 0, 3, 1] : Fin 4 → Fin 4) x1 = 2 ∧ (![2, 0, 3, 1] : Fin 4 → Fin 4) x2 = 1 ∧
          (![2, 0, 3, 1] : Fin 4 → Fin 4) x3 = 2 ∧ (![1, 3, 0, 2] : Fin 4 → Fin 4) x3 = 1)) := by
    decide
  have cross : ∀ p q, (∀ m < 8, u (2 * p + m) = u (2 * q + 1 + m)) → False := by
    intro p q hw
    have a0 : sub (u p) 0 = sub (u q) 1 := by
      have t := hw 0 (by norm_num)
      rw [show 2 * p + 0 = 2 * p by ring, show 2 * q + 1 + 0 = 2 * q + 1 by ring, h0 p, h1 q] at t
      exact t
    have a1 : sub (u p) 1 = sub (u (q + 1)) 0 := by
      have t := hw 1 (by norm_num)
      rw [show 2 * p + 1 = 2 * p + 1 by ring, show 2 * q + 1 + 1 = 2 * (q + 1) by ring, h1 p, h0 (q + 1)] at t
      exact t
    have a2 : sub (u (p + 1)) 0 = sub (u (q + 1)) 1 := by
      have t := hw 2 (by norm_num)
      rw [show 2 * p + 2 = 2 * (p + 1) by ring, show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by ring, h0 (p + 1), h1 (q + 1)] at t
      exact t
    have a3 : sub (u (p + 1)) 1 = sub (u (q + 2)) 0 := by
      have t := hw 3 (by norm_num)
      rw [show 2 * p + 3 = 2 * (p + 1) + 1 by ring, show 2 * q + 1 + 3 = 2 * (q + 2) by ring, h1 (p + 1), h0 (q + 2)] at t
      exact t
    have a4 : sub (u (p + 2)) 0 = sub (u (q + 2)) 1 := by
      have t := hw 4 (by norm_num)
      rw [show 2 * p + 4 = 2 * (p + 2) by ring, show 2 * q + 1 + 4 = 2 * (q + 2) + 1 by ring, h0 (p + 2), h1 (q + 2)] at t
      exact t
    have a5 : sub (u (p + 2)) 1 = sub (u (q + 3)) 0 := by
      have t := hw 5 (by norm_num)
      rw [show 2 * p + 5 = 2 * (p + 2) + 1 by ring, show 2 * q + 1 + 5 = 2 * (q + 3) by ring, h1 (p + 2), h0 (q + 3)] at t
      exact t
    have a6 : sub (u (p + 3)) 0 = sub (u (q + 3)) 1 := by
      have t := hw 6 (by norm_num)
      rw [show 2 * p + 6 = 2 * (p + 3) by ring, show 2 * q + 1 + 6 = 2 * (q + 3) + 1 by ring, h0 (p + 3), h1 (q + 3)] at t
      exact t
    have a7 : sub (u (p + 3)) 1 = sub (u (q + 4)) 0 := by
      have t := hw 7 (by norm_num)
      rw [show 2 * p + 7 = 2 * (p + 3) + 1 by ring, show 2 * q + 1 + 7 = 2 * (q + 4) by ring, h1 (p + 3), h0 (q + 4)] at t
      exact t
    obtain ⟨e0, e1⟩ := step _ _ _ a0 a1
    obtain ⟨e2, e3⟩ := step _ _ _ a2 a3
    obtain ⟨e4, e5⟩ := step _ _ _ a4 a5
    obtain ⟨e6, e7⟩ := step _ _ _ a6 a7
    have r := fin (u p) (u (p + 1)) (u (p + 2)) (u (p + 3)) (e1.symm.trans e2)
      (e3.symm.trans e4) (e5.symm.trans e6)
    rw [← e0, ← e2, ← e4, ← e6, ← e7] at r
    rcases r with (hx | hx) | (hx | hx) | (hx | hx)
    · exact C p hx
    · exact D p hx
    · exact C q hx
    · exact D q hx
    · exact C (q + 1) hx
    · exact D (q + 1) hx
  have inj0 : ∀ x y : Fin 4, sub x 0 = sub y 0 → x = y := by decide
  have inj1 : ∀ x y : Fin 4, sub x 1 = sub y 1 → x = y := by decide
  rcases Nat.even_or_odd' i with ⟨p, rfl | rfl⟩ <;> rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
  · refine ⟨by omega, ?_⟩
    have a0 := h 0 (by norm_num)
    rw [Nat.add_zero, Nat.add_zero, h0, h0] at a0
    rw [Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
    exact inj0 _ _ a0
  · exact (cross p q h).elim
  · exact (cross q p (fun m hm => (h m hm).symm)).elim
  · refine ⟨by omega, ?_⟩
    have a0 := h 0 (by norm_num)
    rw [Nat.add_zero, Nat.add_zero, h1, h1] at a0
    rw [show (2 * p + 1) / 2 = p by omega, show (2 * q + 1) / 2 = q by omega]
    exact inj1 _ _ a0
