import OMAReductions.R_oeis_a069198_R2

namespace OMA.A069198R2H1

open OMA.S_oeis_a069198

/-- Pairs of consecutive terms from which the sequence can reach two consecutive ones. -/
def Bad (x y : ℕ) : Prop :=
  x = 0 ∨ y = 0 ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨
    (x = 3 ∧ y = 1) ∨ (x = 5 ∧ y = 1)

/-- Bad pairs are closed under going one step backward. -/
theorem bad_back (x y : ℕ) (h : Bad y (step (x + y))) : Bad x y := by
  unfold Bad at h ⊢
  unfold step at h
  split_ifs at h <;> omega

theorem not_bad (n : ℕ) : ¬ Bad (a (n + 1)) (a (n + 2)) := by
  induction n with
  | zero =>
    unfold Bad
    simp [a]
  | succ n ih =>
    intro h
    apply ih
    apply bad_back
    have e : a (n + 1 + 2) = step (a (n + 2) + a (n + 1)) := rfl
    rw [Nat.add_comm (a (n + 1)) (a (n + 2)), ← e]
    exact h

end OMA.A069198R2H1

theorem OMA.solution : OMA.R_oeis_a069198_R2.H1 := by
  intro n h
  apply OMA.A069198R2H1.not_bad n
  exact Or.inr (Or.inr (Or.inl h))
