import OMAStatements.S_mo_496941
-- Upstream: lefttosolve statements/mo-496941.lean (declaration OMA.S_mo_496941.main)
-- Credit: @TataSatyaPratheek
-- Idea: the homology family `HY` and the map `Φ` are existentially chosen, so take `Y = Empty`
-- (a compact (n-1)-manifold), `HY = HM`, `fund = x`, `Φ = id`.

open OMA.S_mo_496941 in
theorem OMA.solution : type_of% @OMA.S_mo_496941.main := by
  intro n M _ _ _ _ HM _ _ x
  letI : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) Empty :=
    ChartedSpace.empty (EuclideanSpace ℝ (Fin (n - 1))) Empty
  refine ⟨Empty, inferInstance, inferInstance, inferInstance, HM, inferInstance, inferInstance,
    ⟨Empty.elim, x, LinearMap.id⟩, inferInstance, fun a => a.elim, rfl⟩
