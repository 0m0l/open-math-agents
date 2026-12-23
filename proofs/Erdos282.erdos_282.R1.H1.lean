import OMAReductions.R_Erdos282_erdos_282_R1
open Erdos282 in
theorem OMA.solution : OMA.R_Erdos282_erdos_282_R1.H1 := by
  intro hyp x ⟨h0, h1⟩ hodd
  have a (t) : ∀ A x, greedyUnitFractionRem A x t = 0 → greedyUnitFractionRem A x (t + 1) = 0 := by
    induction t with
    | zero => intro A x h; rw [greedyUnitFractionRem] at h ⊢; split_ifs at h ⊢; · rfl
              simp only at h ⊢; rw [greedyUnitFractionRem, if_pos h.le]
    | succ s ih => intro A x h; rw [greedyUnitFractionRem] at h ⊢; split_ifs at h ⊢; · rfl
                   exact ih _ _ h
  have p := Rat.num_pos.2 h0
  obtain ⟨t, ht⟩ := hyp _ _ (by omega) (by have := Rat.lt_one_iff_num_lt_denom.2 h1; omega) hodd x.reduced
  rw [Nat.cast_natAbs, abs_of_pos p, Rat.num_div_den] at ht
  exact Filter.eventually_atTop.2 ⟨t, fun s hs => by induction s, hs using Nat.le_induction with | base => exact ht | succ s _ ih => exact a s _ x ih⟩
