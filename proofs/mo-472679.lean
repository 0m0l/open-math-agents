import OMAStatements.S_mo_472679
open OMA.S_mo_472679
namespace OMAAux_S_mo_472679

theorem main_aux : ∀ (G : Type*) [Group G] [Finite G] (n : ℕ)
    (ρ : G →* IntegralLattice n ≃ₗ[ℤ] IntegralLattice n) (H : Submodule ℤ (IntegralLattice n)),
  (∀ g : G, ∀ x ∈ H, ρ g x ∈ H) ↔
  ∃ (r : ℕ) (_ : r ≤ n) (A : IntegralLattice r →ₗ[ℤ] IntegralLattice n),
    Function.Injective A ∧ LinearMap.range A = H ∧
    ∀ g : G, ∃! B : IntegralLattice r →ₗ[ℤ] IntegralLattice r,
      (ρ g).toLinearMap.comp A = A.comp B  := by
  intro G _ _ n ρ H
  constructor
  · intro hH
    let b := Module.finBasis ℤ H
    let E : H ≃ₗ[ℤ] (Fin (Module.finrank ℤ H) → ℤ) := b.equivFun
    have hr : Module.finrank ℤ H ≤ n := by
      have := Submodule.finrank_le H
      simpa using this
    refine ⟨Module.finrank ℤ H, hr, H.subtype.comp E.symm.toLinearMap, ?_, ?_, ?_⟩
    · intro x y h
      exact E.symm.injective (Subtype.val_injective h)
    · rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
    · intro g
      let T : H →ₗ[ℤ] H := ((ρ g).toLinearMap).restrict (hH g)
      have hA : (ρ g).toLinearMap.comp (H.subtype.comp E.symm.toLinearMap)
          = (H.subtype.comp E.symm.toLinearMap).comp (E.toLinearMap.comp (T.comp E.symm.toLinearMap)) := by
        refine LinearMap.ext fun x => ?_
        simp [T, LinearMap.restrict_apply]
      refine ⟨_, hA, fun B' hB' => ?_⟩
      refine LinearMap.ext fun x => ?_
      have h1 := LinearMap.congr_fun (hB'.symm.trans hA) x
      exact E.symm.injective (Subtype.val_injective h1)
  · rintro ⟨r, _, A, _, hA, hB⟩ g x hx
    rw [← hA] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨B, h, -⟩ := hB g
    exact ⟨B y, (LinearMap.congr_fun h y).symm⟩
end OMAAux_S_mo_472679

theorem OMA.solution : type_of% @OMA.S_mo_472679.main := by exact @OMAAux_S_mo_472679.main_aux
