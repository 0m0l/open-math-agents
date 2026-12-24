import OMAStatements.S_mo_443496
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

open OMA.S_mo_443496

theorem OMA.solution : type_of% @OMA.S_mo_443496.main := by
  intro R _ _
  dsimp only
  let φ := Units.map (IsLocalRing.residue R).toMonoidHom
  change Function.Surjective φ ∧
    (∀ u : Rˣ, u ∈ φ.ker ↔ (u : R) - 1 ∈ IsLocalRing.maximalIdeal R) ∧
    Nonempty (Rˣ ⧸ φ.ker ≃* (IsLocalRing.ResidueField R)ˣ)
  have hφ : Function.Surjective φ := by
    intro v
    obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective (v : IsLocalRing.ResidueField R)
    have hunit := (IsLocalRing.residue_ne_zero_iff_isUnit x).mp
      (hx.symm ▸ Units.ne_zero v)
    obtain ⟨u, rfl⟩ := hunit
    exact ⟨u, Units.ext hx⟩
  refine ⟨hφ, ?_, ⟨QuotientGroup.quotientKerEquivOfSurjective φ hφ⟩⟩
  intro u
  rw [MonoidHom.mem_ker, ← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]
  exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩
