import OMAReductions.R_arxiv_1801_04770_R1_H2_R1

/-- From exponent two onward all powers modulo four repeat after two steps. -/
private theorem q (m : ℕ) : ∀ a b x : ZMod 4, (a.val+b.val)%2 = 1 →
    (a^(m+2)-2)*(b^(m+2)-2) ≠ x^2 := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more m ih _ =>
    intro a b x h
    have p (z : ZMod 4) : z^(m+4) = z^(m+2) := by rw [pow_add, pow_add, (by decide : ∀ t : ZMod 4, t^4 = t^2) z]
    simpa only [show m+2+2 = m+4 by omega, p] using ih a b x h

theorem OMA.solution : OMA.R_arxiv_1801_04770_R1_H2_R1.H1 := by
  intro a b n x _ _ hn _ hab eq
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  apply q m a b x (by simp only [ZMod.val_natCast]; omega)
  simpa using congrArg (Int.cast : ℤ → ZMod 4) eq
