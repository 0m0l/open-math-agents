import OMAReductions.R_oeis_a341669_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.R_oeis_a341669_R1

theorem OMA.solution : OMA.R_oeis_a341669_R1.H1 := by
  intro q hq
  letI : Fact q.Prime := ⟨hq⟩
  let r := q - 1
  have hr : (r : ZMod q) = -1 := by
    dsimp [r]
    rw [Nat.cast_sub (by have := hq.two_le; omega), ZMod.natCast_self, Nat.cast_one]
    ring
  refine ⟨r, ?_⟩
  intro hd
  have hv : ((r * (2 * r + 1) *
      ((2 * r + 1) ^ 6 + (2 * r + 1) ^ 5 + (2 * r + 1) ^ 4 +
       (2 * r + 1) ^ 3 + (2 * r + 1) ^ 2 + (2 * r + 1) + 1) : ℕ) : ZMod q) = 1 := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, hr]
    ring
  exact one_ne_zero (hv.symm.trans ((ZMod.natCast_eq_zero_iff _ _).2 hd))
