import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H3_R1

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H3.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H3.R1.H3.R1
-- Credit: @NathanNT
-- H1 := ∀ p : ℕ, p.Prime →     ((Finset.range p).filter (fun r => p ∣ 1 + r ^ 2)).card ≤ 2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H3_R1.H1 := by
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  let S := (Finset.range p).filter fun r => p ∣ 1 + r ^ 2
  change S.card ≤ 2
  have root (r : ℕ) (hr : r ∈ S) : (1 : ZMod p) + (r : ZMod p) ^ 2 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (1 + r ^ 2) p).mpr (Finset.mem_filter.mp hr).2
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using h
  have representative (r : ℕ) (hr : r ∈ S) : (r : ZMod p).val = r :=
    ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
  rcases S.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · simp [h]
  refine le_trans (Finset.card_le_card_of_injOn (fun r : ℕ => (r : ZMod p))
    (t := {(a : ZMod p), -(a : ZMod p)}) ?_ ?_) Finset.card_le_two
  · intro r hr
    have hs : (r : ZMod p) ^ 2 = (a : ZMod p) ^ 2 :=
      add_left_cancel ((root r hr).trans (root a ha).symm)
    exact Finset.mem_insert.mpr ((sq_eq_sq_iff_eq_or_eq_neg.mp hs).imp_right
      Finset.mem_singleton.mpr)
  · intro r hr t ht h
    exact (representative r hr).symm.trans ((congrArg ZMod.val h).trans (representative t ht))
