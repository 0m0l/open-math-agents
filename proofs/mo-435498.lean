import OMAStatements.S_mo_435498

open OMA.S_mo_435498 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_435498.main := by
  refine ⟨fun F => ?_⟩
  have hbase : F.left.base ≫ F.right.2 = some := congrArg Operator.Hom.base F.factors
  have h0 : (F.left.base (0 : Fin 2)).bind F.right.2 = some (0 : Fin 2) := congrFun hbase (0 : Fin 2)
  have h1 : (F.left.base (1 : Fin 2)).bind F.right.2 = some (1 : Fin 2) := congrFun hbase (1 : Fin 2)
  cases hj0 : F.left.base (0 : Fin 2) with
  | none => rw [hj0] at h0; cases h0
  | some j0 =>
    cases hj1 : F.left.base (1 : Fin 2) with
    | none => rw [hj1] at h1; cases h1
    | some j1 =>
      have hc0 : mixed.color (0 : Fin 2) = (diagonal.obj F.middle).color j0 := F.inert.2 (0 : Fin 2) j0 hj0
      have hc1 : mixed.color (1 : Fin 2) = (diagonal.obj F.middle).color j1 := F.inert.2 (1 : Fin 2) j1 hj1
      have h01 : (0 : Fin 2) = 1 := hc0.trans hc1.symm
      exact absurd h01 (by decide)
