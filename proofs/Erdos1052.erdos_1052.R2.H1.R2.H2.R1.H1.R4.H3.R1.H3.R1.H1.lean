import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H3_R1

/-!
If three distinct `a, b, c < p` had `p ∣ 1 + x ^ 2`, then in `ZMod p` each squares to `-1`.
From `x ^ 2 = y ^ 2` we get `x = y` or `x = -y`. Distinct residues force `a = -b` and `a = -c`,
hence `b = c` in `ZMod p`, and so `b = c` as numbers below `p`: a contradiction.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H3_R1.H1 := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  by_contra hcon
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (Nat.lt_of_not_le hcon)
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb hc
  have sq : ∀ x : ℕ, p ∣ 1 + x ^ 2 → (x : ZMod p) ^ 2 = -1 := by
    intro x hx
    have hz : ((1 + x ^ 2 : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hx
    push_cast at hz
    linear_combination hz
  have inj : ∀ x y : ℕ, x < p → y < p → (x : ZMod p) = (y : ZMod p) → x = y := by
    intro x y hx hy hxy
    have := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  have pm : ∀ x y : ℕ, p ∣ 1 + x ^ 2 → p ∣ 1 + y ^ 2 →
      (x : ZMod p) = y ∨ (x : ZMod p) = -y := by
    intro x y hx hy
    have h0 : ((x : ZMod p) - y) * ((x : ZMod p) + y) = 0 := by
      linear_combination sq x hx - sq y hy
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rcases pm a b ha.2 hb.2 with h1 | h1
  · exact hab (inj a b ha.1 hb.1 h1)
  rcases pm a c ha.2 hc.2 with h2 | h2
  · exact hac (inj a c ha.1 hc.1 h2)
  exact hbc (inj b c hb.1 hc.1 (neg_inj.mp (h1.symm.trans h2)))
