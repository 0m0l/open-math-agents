import OMAStatements.S_mo_443496
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

open OMA.S_mo_443496

theorem OMA.solution : type_of% @OMA.S_mo_443496.main := by
  intro R _ _
  dsimp only
  let φ : Rˣ →* (IsLocalRing.ResidueField R)ˣ :=
    Units.map (IsLocalRing.residue R).toMonoidHom
  have hsurj : Function.Surjective φ := by
    intro v
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (v : IsLocalRing.ResidueField R)
    have hr_not_mem : r ∉ IsLocalRing.maximalIdeal R := by
      intro hmem
      have h0 : IsLocalRing.residue R r = 0 := (IsLocalRing.residue_eq_zero_iff r).2 hmem
      have hv0 : (v : IsLocalRing.ResidueField R) = 0 := by rw [← hr]; exact h0
      exact v.ne_zero hv0
    have hu : IsUnit r := (IsLocalRing.notMem_maximalIdeal).1 hr_not_mem
    obtain ⟨u, rfl⟩ := hu
    refine ⟨u, ?_⟩
    ext
    exact hr
  refine ⟨hsurj, ?_, ⟨QuotientGroup.quotientKerEquivOfSurjective φ hsurj⟩⟩
  intro u
  rw [MonoidHom.mem_ker, Units.ext_iff, Units.val_one]
  change IsLocalRing.residue R (u : R) = 1 ↔ (u : R) - 1 ∈ IsLocalRing.maximalIdeal R
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]
