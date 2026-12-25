import OMAStatements.S_mo_233094

-- Shorter proof by @CheeseKirby. Original solution by @AndrewG179 in #171751.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8c99acb962903b673d09893bdbe4f1ca27a85770/proofs/mo-233094.lean (via LTS Wiki)
open OMA.S_mo_233094

theorem OMA.solution : type_of% @OMA.S_mo_233094.main := by
  intro n m _ _ P _ D br hD hB R skew _ pair xx yy _ _ _ _ _ _ cyc a b c d p
  -- Pair exchange puts the mixed indices on the invariant bundle and its normal.
  have xy (i : Fin n) (j : Fin m) (u v : I n m) : R (.inl i) (.inr j) u v p = 0 := by
    have h : InX (frame (P := P) (m := m) (.inl i)) := by simp [InX, frame]
    rw [pair]
    simp only [R, curv, hD u _ (hD v _ h) j p, hD v _ (hD u _ h) j p, hB u v _ h j p, sub_zero]
  have yx (j : Fin m) (i : Fin n) (u v : I n m) : R (.inr j) (.inl i) u v p = 0 := by
    rw [skew, xy, neg_zero]
  -- When a,b lie in the same summand and c in the other, both cyclic terms vanish.
  have h := cyc a b c d p
  cases a <;> cases b <;> cases c <;> simp only [xx, yy, xy, yx, add_zero] at h ⊢ <;> exact h
