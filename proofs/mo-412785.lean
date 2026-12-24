import OMAStatements.S_mo_412785

open OMA.S_mo_412785

namespace OMA.P_mo_412785

lemma rng (n : ℕ) (U : Submodule ℂ (Ambient n)) :
    LinearMap.range (U.starProjection : Ambient n →ₗ[ℂ] Ambient n) = U :=
  U.range_starProjection

noncomputable def toSub (n : ℕ) :
    Projections n ≃ { H : Submodule ℂ (Ambient n) // Module.finrank ℂ H = 1 } where
  toFun P := ⟨LinearMap.range P.val, P.2.2.2⟩
  invFun H := ⟨(H.1.starProjection : Ambient n →ₗ[ℂ] Ambient n),
    (H.1.isSymmetricProjection_starProjection).isIdempotentElem,
    (H.1.isSymmetricProjection_starProjection).isSymmetric,
    by rw [rng]; exact H.2⟩
  left_inv P := by
    apply Subtype.ext
    have hP : P.val.IsSymmetricProjection := ⟨P.2.1, P.2.2.1⟩
    exact (LinearMap.IsSymmetricProjection.ext
      ((LinearMap.range P.val).isSymmetricProjection_starProjection) hP) (rng n _)
  right_inv H := by
    apply Subtype.ext
    exact rng n H.1

end OMA.P_mo_412785

theorem OMA.solution : type_of% @OMA.S_mo_412785.main := by
  intro n
  refine ⟨(OMA.P_mo_412785.toSub n).trans (Projectivization.equivSubmodule ℂ (Ambient n)).symm, ?_⟩
  intro P
  exact Projectivization.submodule_mk'' _ _
