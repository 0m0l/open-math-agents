import OMAStatements.S_mo_85086
import Mathlib

open scoped KaehlerDifferential TensorProduct

namespace OMA_H_S

theorem et (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.FormallyEtale R S] :
    Function.Bijective (KaehlerDifferential.mapBaseChange ℤ R S) := by
  exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ R S).bijective

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_85086.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R S _ _ _ _
    exact ⟨OMA_H_S.et R S, ⟨LinearEquiv.ofBijective _ (OMA_H_S.et R S)⟩⟩
  · intro R S _ _ _ _
    exact OMA_H_S.et R S
  · have h1 : Subsingleton Ω[ℤ⁄ℤ] := inferInstance
    have h2 : Subsingleton (Polynomial ℤ ⊗[ℤ] Ω[ℤ⁄ℤ]) := inferInstance
    have h3 : Nontrivial Ω[Polynomial ℤ⁄ℤ] := (KaehlerDifferential.polynomialEquiv ℤ).toEquiv.nontrivial
    refine ⟨h2, h3, ?_, ?_⟩
    · intro hs
      have := hs.subsingleton
      exact not_subsingleton _ this
    · rintro ⟨e⟩
      have := e.symm.toEquiv.subsingleton
      exact not_subsingleton _ this
  · letI : Algebra (Polynomial ℤ) ℤ := OMA.S_mo_85086.evalZeroAlg
    have h1 : Subsingleton Ω[ℤ⁄ℤ] := inferInstance
    have h3 : Nontrivial (ℤ ⊗[Polynomial ℤ] Ω[Polynomial ℤ⁄ℤ]) := by
      have e : ℤ ⊗[Polynomial ℤ] Ω[Polynomial ℤ⁄ℤ] ≃ₗ[Polynomial ℤ] ℤ :=
        (TensorProduct.congr (LinearEquiv.refl (Polynomial ℤ) ℤ) (KaehlerDifferential.polynomialEquiv ℤ)).trans
          (TensorProduct.rid (Polynomial ℤ) ℤ)
      exact e.toEquiv.nontrivial
    refine ⟨h3, h1, ?_, ?_⟩
    · intro hi
      have := hi.subsingleton
      exact not_subsingleton _ this
    · rintro ⟨e⟩
      have := e.toEquiv.subsingleton
      exact not_subsingleton _ this
  · intro R S T _ _ _ _ _ _ _ t s ω
    simp only [KaehlerDifferential.mapBaseChange_tmul, map_smul]
    have : (KaehlerDifferential.map ℤ ℤ S T) ((KaehlerDifferential.map ℤ ℤ R S) ω) = KaehlerDifferential.map ℤ ℤ R T ω := by
      have hω : ω ∈ Submodule.span R (Set.range (KaehlerDifferential.D ℤ R)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      induction hω using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨r, rfl⟩ := hx
        simp [← IsScalarTower.algebraMap_apply]
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul r x _ hx =>
        rw [LinearMap.map_smul, ← algebraMap_smul S r, LinearMap.map_smul, LinearMap.map_smul, hx,
          algebraMap_smul]
    rw [this, mul_smul, algebraMap_smul]
  · intro R S M N _ _ _ _ _ _ _ _ f
    exact LinearMap.exact_iff.mp (Module.Flat.lTensor_exact S f.exact_subtype_ker_map)
