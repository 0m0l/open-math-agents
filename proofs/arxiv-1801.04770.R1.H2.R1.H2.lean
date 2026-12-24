import OMAReductions.R_arxiv_1801_04770_R1_H2_R1

theorem OMA.solution : OMA.R_arxiv_1801_04770_R1_H2_R1.H2 := by
  intro a b n x ha hab _ _ ao bo hn bad eq
  obtain ⟨m, rfl⟩ := hn
  have oddVal (t : ℕ) (h : t%2 = 1) : (t : ZMod 8).val%2 = 1 := by
    rw [ZMod.val_natCast]; omega
  have power (t : ℕ) (h : t%2 = 1) : (t : ZMod 8)^(2*m+1) = t := by
    have squares : ∀ u : ZMod 8, u.val%2 = 1 → u^2 = 1 := by decide
    rw [pow_succ, pow_mul, squares _ (oddVal t h), one_pow, one_mul]
  have castEq := congrArg (Int.cast : ℤ → ZMod 8) eq
  push_cast at castEq
  rw [power _ ao, power _ bo] at castEq
  have check : ∀ a b x : ZMod 8, a.val%2 = 1 → b.val%2 = 1 →
      (a-2)*(b-2) = x^2 → (a-2)*(b-2) = 1 := by decide
  apply bad
  apply (ZMod.natCast_eq_natCast_iff' _ 1 8).mp
  push_cast [Nat.cast_sub ha.le, Nat.cast_sub (ha.trans hab).le]
  exact check _ _ _ (oddVal a ao) (oddVal b bo) castEq

