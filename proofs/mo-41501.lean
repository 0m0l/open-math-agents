import OMAStatements.S_mo_41501
/-- Mathlib hausdorffDist_nonneg, hausdorffDist_comm, hausdorffDist_triangle. -/
theorem OMA.solution : type_of% @OMA.S_mo_41501.main := fun _ _ _ _ _ => ⟨Metric.hausdorffDist_nonneg, Metric.hausdorffDist_comm, fun h1 _ => Metric.hausdorffDist_triangle h1⟩
