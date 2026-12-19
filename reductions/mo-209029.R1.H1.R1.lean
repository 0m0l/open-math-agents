import OMAReductions.R_mo_209029_R1

-- Reduction mo-209029.R1.H1.R1 of step mo-209029.R1.H1
-- Credit: @dchaplinsky

/-!
The sequence is OEIS A257883 (values) and A175499 (differences); that every integer occurs among
the differences is a conjecture of Clark Kimberling recorded there.

`H1` says that every positive integer `z` occurs as a difference with at least one sign. It is
provable. Sketch (after A. Floros, A note on the Slater-Velez permutation, arXiv:2610.15860, where
the absolute differences are distinct): if neither `z` nor `-z` occurs, then from some index on
every value `v` left by an up-step has `v + z` visited earlier, and at that earlier moment `v` was
unvisited and `-z` was unused, so `v + z` is left by a down-step. Hence at most about half of the
values `1, ..., X` are left by an up-step, for every `X`. That is impossible: if it held, the sum of
the down values below `X` would be so small that their targets and their magnitudes, two families
of distinct positive integers, would have to be nearly initial segments, leaving room for only
`O(sqrt X)` targets of up-steps below `X`; but `a k ≤ 2 k`, and at least `n / 8` of the first `n`
steps are up-steps, so there are linearly many. (Floros handles a finite exceptional set through
the injectivity of absolute differences; here only signed differences are distinct, which is why
the targets of up-steps are counted instead.)

`H2` is what is left of the step: a missing positive difference `z` forces `-z` to be missing as
well. Simple counting does not seem to decide it: once `-z` has been used, a value left by an
up-step may sit `z` below another such value that was visited earlier, and the densities observed
in computation (about 0.618 of the values are left by an up-step) are compatible with that.
-/

namespace OMA.R_mo_209029_R1_H1_R1

/-- Every positive integer occurs as a difference with at least one sign. -/
def H1 : Prop := ∀ a d : ℕ → ℤ, a 0 = 0 → d 0 = 0 →
    (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
      (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1)) →
    ∀ z : ℤ, 0 < z → (∃ k, d k = z) ∨ ∃ k, d k = -z

/-- If the negative of a positive integer occurs as a difference, so does the integer itself. -/
def H2 : Prop := ∀ a d : ℕ → ℤ, a 0 = 0 → d 0 = 0 →
    (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
      (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1)) →
    ∀ z : ℤ, 0 < z → (∃ k, d k = -z) → ∃ k, d k = z

theorem main : H1 → H2 → OMA.R_mo_209029_R1.H1 := by
  intro h1 h2 a d ha hd hr z hz
  rcases h1 a d ha hd hr z hz with h | h
  · exact h
  · exact h2 a d ha hd hr z hz h

end OMA.R_mo_209029_R1_H1_R1
