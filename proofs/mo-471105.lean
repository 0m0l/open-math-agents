import OMAStatements.S_mo_471105
import Mathlib

/-- A complete nontrivially normed field has at least continuum many elements, so no surjection from ℕ exists. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471105.main) := by
  rintro ⟨p, hp, g, hg⟩
  have h1 : Cardinal.mk ℚ_[p] ≤ Cardinal.aleph0 := by
    have := Cardinal.mk_le_of_surjective hg
    simpa using this
  have h2 : Cardinal.continuum ≤ Cardinal.mk ℚ_[p] :=
    continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]
  exact absurd (h2.trans h1) (not_le.mpr Cardinal.aleph0_lt_continuum)
