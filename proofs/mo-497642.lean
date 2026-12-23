import OMAStatements.S_mo_497642

-- Problem: linearly ordered extensions of ℚ (MathOverflow 497642)
-- Credit: @yhay81
-- Counterexample: A is the graph of the sum map p on the free abelian group on ℚ, as a subgroup of
-- ℚ ×ₗ Lex (ℚ →₀ ℤ), so its order instances come from Mathlib; a section would give a nonzero
-- infinitely divisible element of ℚ →₀ ℤ, impossible since every hom ℚ →+ ℤ vanishes at 1.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497642.main) := fun h => by
  let p : (ℚ →₀ ℤ) →+ ℚ := Finsupp.liftAddHom (zmultiplesHom ℚ)
  let g := AddMonoidHom.mk' (fun x : ℚ →₀ ℤ => toLex (p x, toLex x)) fun a b => Prod.ext (map_add p a b) rfl
  have key (t : ℚ →+ ℤ) : t 1 = 0 := by
    have := map_zsmul t (|t 1| + 1) (1 / ((|t 1| + 1 : ℤ) : ℚ))
    rw [zsmul_eq_mul, mul_one_div_cancel (by positivity)] at this
    exact Int.eq_zero_of_abs_lt_dvd ⟨_, this.trans (smul_eq_mul ..)⟩ (lt_add_one _)
  obtain ⟨s, hs⟩ := h g.range (AddMonoidHom.mk' (fun a => (ofLex a.1).1) fun _ _ => rfl) (fun _ _ => Prod.Lex.monotone_fst _ _) fun q => ⟨⟨_, .single q 1, rfl⟩, (by simp [p] : p (.single q 1) = q)⟩
  obtain ⟨x, hx⟩ := (s 1).2
  obtain rfl : x = 0 := Finsupp.ext fun q => (congrArg (fun y => (ofLex (ofLex y).2) q) hx).trans (key (.mk' (fun r => (ofLex (ofLex (s r).1).2) q) fun a b => by simp))
  exact one_ne_zero ((hs 1).symm.trans ((congrArg (fun y => (ofLex y).1) hx.symm).trans (map_zero p)))
