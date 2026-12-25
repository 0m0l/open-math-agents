import OMAStatements.S_mo_321674

/-!
Source: https://mathoverflow.net/questions/321674
Credit: @Kay0k1

Conditional Abel-Jacobi bound: if distinct rational points have nonzero divisor-class difference and multiplication by m kills their images, the point count is bounded by rational m-torsion. No construction of the Jacobian.
-/

theorem OMA.solution : type_of% @OMA.S_mo_321674.main := by
  intro C J _ _ m a T sep killed tors
  let f : C → ↥T := fun x => ⟨a x, (tors _).2 (killed x)⟩
  have inj : Function.Injective f := by
    intro x y h
    by_contra ne
    exact sep x y ne (sub_eq_zero.mpr (congrArg Subtype.val h))
  simpa using Fintype.card_le_of_injective f inj
