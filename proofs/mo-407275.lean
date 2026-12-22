import OMAStatements.S_mo_407275
import Mathlib

open scoped Manifold ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_407275.main := by
  intro C S _ _ _ _ _ _ hne hΦ
  obtain ⟨Φ⟩ := hΦ
  have h := Φ.preimage_boundary (by simp)
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty, Set.preimage_empty] at h
  rw [← h] at hne
  exact Set.not_nonempty_empty hne
