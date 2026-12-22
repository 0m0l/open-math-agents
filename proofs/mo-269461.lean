import OMAStatements.S_mo_269461

open AlgebraicGeometry CategoryTheory

/-- A quasi-compact scheme is covered by finitely many affine opens; their disjoint union is
an affine scheme mapping surjectively onto it (Mathlib: `compactSpace_iff_exists`).
Composing with the structure morphism makes this cover a morphism over `k`. -/
theorem OMA.solution : type_of% @OMA.S_mo_269461.main := by
  intro k _ X _ p
  obtain ⟨R, f, hf⟩ := AlgebraicGeometry.compactSpace_iff_exists.mp ‹CompactSpace X›
  exact ⟨Spec R, inferInstance, f ≫ p, f, rfl, ⟨hf⟩⟩
