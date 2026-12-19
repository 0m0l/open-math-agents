import OMAStatements.S_mo_309273

/- The torsor description is given in the discussion of MathOverflow 309273.
   The common image of two embeddings follows from normality over ℚ. -/
theorem OMA.solution : type_of% @OMA.S_mo_309273.main := by
  intro F Ω _ _ _ _ _
  let : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) :=
    Algebra.IsAlgebraic.trans ℚ F (AlgebraicClosure F)
  let : Normal ℚ (AlgebraicClosure F) := { splits' := fun _ => IsAlgClosed.splits _ }
  refine ⟨⟨IsAlgClosed.lift⟩, ?_, Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly Ω⟩
  intro f g
  let : Algebra (AlgebraicClosure F) Ω := f.toRingHom.toAlgebra
  let : IsScalarTower ℚ (AlgebraicClosure F) Ω :=
    IsScalarTower.of_algebraMap_eq fun q => (f.commutes q).symm
  let σ := g.restrictNormal' (AlgebraicClosure F)
  have hσ : f.comp σ.toAlgHom = g := by
    ext x
    exact g.restrictNormal_commutes (AlgebraicClosure F) x
  refine ⟨σ, hσ, ?_⟩
  intro τ hτ
  ext x
  apply f.injective
  exact DFunLike.congr_fun (hτ.trans hσ.symm) x
