import OMAStatements.S_oeis_a216440

-- Shortened from the upstream argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e365addd0889b331ab5b42500d85b3d84f65a8cb/proofs/oeis-a216440.lean

open OMA.S_oeis_a216440

theorem deck_inv (k m j) (hj : j < 2 * k) :
    deck k m j < 2 * k ∧ (2 ^ m * (deck k m j + 1) : ZMod (2 * k + 1)) = j + 1 := by
  induction m generalizing j with
  | zero => simp [deck, hj]
  | succ m ih =>
    refine (ih _ (by grind [src])).imp_right fun b => ?_
    rw [deck, pow_succ', mul_assoc,b]
    have hz := ZMod.natCast_self (2*k+1)
    obtain ⟨u,rfl|rfl⟩ := Nat.even_or_odd' j <;> simp [src,Nat.mul_add_div]
    · push_cast at hz
      linear_combination hz
    · ring

theorem rev_iff (k m) : Reverses k m ↔ 2 * k + 1 ∣ 2 ^ m + 1 := by
  obtain rfl|hk := k.eq_zero_or_pos
  · simp [Reverses]
  rw [← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have := (deck_inv k m 0 (by omega)).2
    rw [h _ (by omega), Nat.sub_zero,Nat.cast_sub (by omega)] at this
    have hz := ZMod.natCast_self (2*k+1)
    push_cast at *
    linear_combination 2 ^ m * hz - this
  · intro h j hj
    obtain ⟨a, b⟩ := deck_inv k m j hj
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) ((ZMod.natCast_eq_zero_iff (deck k m j + j + 2) (2*k+1)).1 (by
      push_cast at *
      linear_combination (↑(deck k m j) + 1) * h - b)) (by omega)
    omega

open Classical in
theorem OMA.solution : type_of% @OMA.S_oeis_a216440.main := by
  rintro (_ | k) h <;> simp_all [shuffles, a, rev_iff, Nat.mul_add]
