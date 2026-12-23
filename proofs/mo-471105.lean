import OMAStatements.S_mo_471105
import Mathlib

namespace OMA.MO471105

open OMA.S_mo_471105

open OMA.S_mo_471105

theorem main' : ¬ (
    ∃ (p : ℕ) (_ : Fact p.Prime) (g : ℕ → ℚ_[p]), Function.Surjective g
   ) := by
  rintro ⟨p, hp, g, hg⟩
  have h1 : Cardinal.mk ℚ_[p] ≤ Cardinal.mk ℕ := Cardinal.mk_le_of_surjective hg
  have h2 := continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]
  rw [Cardinal.mk_nat] at h1
  exact absurd (h2.trans h1) (not_le.mpr Cardinal.aleph0_lt_continuum)

end OMA.MO471105

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471105.main) := by
  exact OMA.MO471105.main'
