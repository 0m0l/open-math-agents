import OMAStatements.S_mo_223444

/-- Proof of relative basis multiplicativity in a tower of rings `W → V → U` via `Module.Basis.smulTower`. -/
theorem OMA.solution : type_of% @OMA.S_mo_223444.main := by
  intro W V U _ _ _ _ _ _ _ ι κ u v
  refine ⟨(v.smulTower u).reindex (Equiv.prodComm κ ι), fun i j => ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.prodComm_symm, Equiv.prodComm_apply]
  change (v.smulTower u) (j, i) = u i * algebraMap V U (v j)
  rw [Module.Basis.smulTower_apply, Algebra.smul_def, Algebra.commutes]
