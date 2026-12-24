import OMAStatements.S_mo_462423

/-!
Credit: @Kay0k1 for the Lean statement of this special case of MathOverflow 462423.
Source: https://mathoverflow.net/questions/462423

Induct on the page to preserve off-diagonal vanishing. With nonzero source degree on the diagonal the target lies off the diagonal since twice the page index cannot equal one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_462423.main := by
  intro E _ h1 hs
  have vanish : ∀ r : ℕ, 1 ≤ r → ∀ p q : ℤ, p ≠ q → ∀ x : E r p q, x = 0 := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact h1
    | succ r _ ih =>
      intro p q h
      exact hs r p q (ih p q h)
  intro r hr p q d
  apply AddMonoidHom.ext
  intro x
  by_cases h : p = q
  · exact vanish r hr _ _ (by omega) (d x)
  · simp [vanish r hr p q h x]
