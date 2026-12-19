import OMAStatements.S_mo_379036
import Mathlib

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379036.main) := by
  intro H
  have : HenselianLocalRing ℤ_[2] :=
    { is_henselian := fun f hf a₀ h₁ h₂ =>
        HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal ℤ_[2]) f hf a₀ h₁
          (h₂.map _) }
  let c : ℤ_[2] := ((2 : ℕ) : ℤ_[2])
  have hc0 : c ≠ 0 := by
    simp [c]
  have hcm : c ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff]
    simp only [c, PadicInt.norm_p]
    norm_num
  let q : ℤ_[2][X] := 1 + C c * X
  let S := Localization.Away q
  have : Algebra.FinitePresentation ℤ_[2][X] S := inferInstance
  have : Algebra.Smooth ℤ_[2][X] S := ⟨inferInstance, inferInstance⟩
  have : Algebra.FiniteType ℤ_[2] S :=
    Algebra.FiniteType.trans (S := ℤ_[2][X]) inferInstance inferInstance
  obtain ⟨g, hg⟩ := H ℤ_[2] ℤ_[2][X] S (by
    let I := (IsLocalRing.maximalIdeal ℤ_[2]).map (algebraMap ℤ_[2] ℤ_[2][X])
    have hu : IsUnit ((Ideal.Quotient.mk I) q) := by
      have : (Ideal.Quotient.mk I) (C c) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem _ hcm
      simp [q, this]
    exact ⟨IsLocalization.Away.lift q hu, IsLocalization.lift_comp _⟩)
  have h1 : IsUnit (g (algebraMap ℤ_[2][X] S q)) :=
    (IsLocalization.Away.algebraMap_isUnit q).map g
  rw [← RingHom.comp_apply, hg, RingHom.id_apply, Polynomial.isUnit_iff] at h1
  obtain ⟨r, -, hr⟩ := h1
  have := congrArg (fun p => Polynomial.coeff p 1) hr
  simp [q, Polynomial.coeff_one] at this
  exact hc0 this.symm
