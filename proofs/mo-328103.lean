import OMAStatements.S_mo_328103

open OMA.S_mo_328103

theorem OMA.solution : type_of% @OMA.S_mo_328103.main := by
  intro A _ a ha
  have hpos (n : ℕ) (hn : 1 ≤ n) : 0 < ‖a ^ n‖ :=
    norm_pos_iff.mpr (ha n hn)
  constructor
  · intro m n hm hn
    have hmn : 1 ≤ m + n := hm.trans (Nat.le_add_right m n)
    have hp := hpos (m + n) hmn
    rw [pow_add] at hp ⊢
    rw [← Real.log_mul (ne_of_gt (hpos m hm)) (ne_of_gt (hpos n hn))]
    exact Real.log_le_log hp (norm_mul_le _ _)
  · intro n hn
    rw [← Real.log_pow]
    exact Real.log_le_log (hpos n hn) (norm_pow_le' a hn)
