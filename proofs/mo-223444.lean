import OMAStatements.S_mo_223444
import Mathlib

-- The tower basis from Mathlib, reindexed; scalar action is multiplication by algebraMap, which commutes.
theorem OMA.solution : type_of% @OMA.S_mo_223444.main := by
  intro W V U _ _ _ _ _ _ _ ι κ u v
  refine ⟨(v.smulTower u).reindex (Equiv.prodComm κ ι), ?_⟩
  intro i j
  simp [Module.Basis.smulTower_apply, Algebra.smul_def, Algebra.commutes]
