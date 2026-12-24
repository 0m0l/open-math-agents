import OMAStatements.S_mo_334984

-- Refines @max-otc's proof (PR #105855).
theorem OMA.solution : type_of% @OMA.S_mo_334984.main := by
  intro F _ _ E _ A _ _ _
  dsimp only
  intro n hn hd f g
  let κ := IsLocalRing.ResidueField A
  let _ : FiniteDimensional F κ :=
    Module.finite_of_finrank_pos (hd.symm ▸ Nat.zero_lt_of_lt hn)
  let _ : Algebra.IsAlgebraic F κ := Algebra.IsAlgebraic.of_finite F κ
  let σ : κ →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  exact ⟨(A.valuation_lt_one_iff (f - g)).symm.trans Ideal.Quotient.eq.symm,
    ⟨fun h τ => congrArg τ h, fun h => σ.injective (h σ)⟩⟩
