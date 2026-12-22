import OMAReductions.R_mse_3897185_R3

/- Credit: @bigdegenenergy. -/

theorem OMA.solution : OMA.R_mse_3897185_R3.H1 := by
  intro n hn
  constructor
  · intro h
    have ha : Nat.ModEq 3 (n - 1) 1 := by
      change (n - 1) % 3 = 1
      omega
    have hb : Nat.ModEq 3 n 2 := h
    apply Nat.modEq_zero_iff_dvd.mp
    exact ((ha.pow n).add hb).trans (by simp [Nat.ModEq])
  · intro hp
    haveI : Fact (Nat.Prime (n + 1)) := ⟨hp⟩
    have ha : ((n - 1 : ℕ) : ZMod (n + 1)) ≠ 0 := by
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff (n - 1) (n + 1)).mp hz
      have hle := Nat.le_of_dvd (show 0 < n - 1 by omega) hd
      omega
    have hpow := ZMod.pow_card_sub_one_eq_one ha
    rw [Nat.add_sub_cancel] at hpow
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_pow, hpow]
    exact (add_comm (1 : ZMod (n + 1)) (n : ZMod (n + 1))).trans (ZMod.natCast_self' n)
