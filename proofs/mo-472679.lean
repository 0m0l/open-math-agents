import OMAStatements.S_mo_472679
import Mathlib

open OMA.S_mo_472679 in
theorem OMA.mo472679_lift {r n : ℕ} (A : IntegralLattice r →ₗ[ℤ] IntegralLattice n)
    (hA : Function.Injective A) (f : IntegralLattice n →ₗ[ℤ] IntegralLattice n)
    (hf : ∀ x ∈ LinearMap.range A, f x ∈ LinearMap.range A) :
    ∃! B : IntegralLattice r →ₗ[ℤ] IntegralLattice r, f.comp A = A.comp B := by
  let e := LinearEquiv.ofInjective A hA
  let g : IntegralLattice r →ₗ[ℤ] LinearMap.range A :=
    LinearMap.codRestrict (LinearMap.range A) (f.comp A) (fun y => hf _ ⟨y, rfl⟩)
  refine ⟨e.symm.toLinearMap.comp g, ?_, ?_⟩
  · refine LinearMap.ext fun y => ?_
    have h := e.apply_symm_apply (g y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have h2 : (e (e.symm (g y)) : IntegralLattice n) = A (e.symm (g y)) := rfl
    rw [← h2, h]
    rfl
  · intro B hB
    refine LinearMap.ext fun y => ?_
    apply hA
    have h1 := LinearMap.congr_fun hB y
    simp only [LinearMap.comp_apply] at h1
    rw [← h1]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have h2 : (e (e.symm (g y)) : IntegralLattice n) = A (e.symm (g y)) := rfl
    rw [← h2, e.apply_symm_apply]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_472679.main := by
  intro G _ _ n ρ H
  constructor
  · intro hH
    obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) H
    have hr : r ≤ n := by
      have h1 := Submodule.finrank_le H
      rw [Module.finrank_eq_card_basis b, Module.finrank_fin_fun] at h1
      simpa using h1
    let A : (Fin r → ℤ) →ₗ[ℤ] (Fin n → ℤ) := H.subtype.comp b.equivFun.symm.toLinearMap
    have hA : Function.Injective A :=
      H.injective_subtype.comp b.equivFun.symm.injective
    have hR : LinearMap.range A = H := by
      simp only [A, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
        Submodule.range_subtype]
    refine ⟨r, hr, A, hA, hR, fun g => OMA.mo472679_lift A hA _ ?_⟩
    intro x hx
    rw [hR] at hx ⊢
    exact hH g x hx
  · rintro ⟨r, -, A, hA, hR, hB⟩ g x hx
    rw [← hR] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨B, hB1, -⟩ := hB g
    have := LinearMap.congr_fun hB1 y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    exact ⟨B y, this.symm⟩
