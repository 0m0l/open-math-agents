import OMAStatements.S_mo_295970
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_295970.main := by
  intro s t hs ht k c v hN h
  obtain ⟨N, hN⟩ := hN
  have key : ∀ j : ℕ, ∀ n : ℤ, n > N - j → v n = 0 := by
    intro j
    induction j with
    | zero => intro n hn; exact hN n (by simpa using hn)
    | succ j ih =>
      intro n hn
      push_cast at hn
      have h1 : v (n+1) = 0 := ih _ (by omega)
      have h2 : v (n+1+1) = 0 := ih _ (by omega)
      have e := h (n+1)
      unfold OMA.S_mo_295970.cross at e
      rw [h1, h2, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at e
      have e3 := (mul_eq_zero.mp e).resolve_left (mul_ne_zero (hs _) (ht _))
      rwa [add_sub_cancel_right] at e3
  intro n
  exact key (N - n + 1).toNat n (by omega)
