import OMAStatements.S_mo_474198
import Mathlib
-- Credit: @pankajarm

namespace OMA.W8_474198

open Module in
theorem lin_equiv_aux {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] (f g : V →ₗ[F] W)
    (h : finrank F (LinearMap.range f) = finrank F (LinearMap.range g)) :
    ∃ (e1 : V ≃ₗ[F] V) (e2 : W ≃ₗ[F] W), ∀ x, g x = e2 (f (e1 x)) := by
  obtain ⟨Cf, hCf⟩ := (LinearMap.ker f).exists_isCompl
  obtain ⟨Cg, hCg⟩ := (LinearMap.ker g).exists_isCompl
  obtain ⟨Df, hDf⟩ := (LinearMap.range f).exists_isCompl
  obtain ⟨Dg, hDg⟩ := (LinearMap.range g).exists_isCompl
  have hK : finrank F (LinearMap.ker g) = finrank F (LinearMap.ker f) := by
    have := f.finrank_range_add_finrank_ker
    have := g.finrank_range_add_finrank_ker
    omega
  have hD : finrank F Dg = finrank F Df := by
    have := Submodule.finrank_add_eq_of_isCompl hDf
    have := Submodule.finrank_add_eq_of_isCompl hDg
    omega
  let iK : LinearMap.ker g ≃ₗ[F] LinearMap.ker f := LinearEquiv.ofFinrankEq _ _ hK
  let iR : LinearMap.range g ≃ₗ[F] LinearMap.range f := LinearEquiv.ofFinrankEq _ _ h.symm
  let iD : Dg ≃ₗ[F] Df := LinearEquiv.ofFinrankEq _ _ hD
  let σf : Cf ≃ₗ[F] LinearMap.range f :=
    (Submodule.quotientEquivOfIsCompl _ _ hCf).symm.trans f.quotKerEquivRange
  let σg : Cg ≃ₗ[F] LinearMap.range g :=
    (Submodule.quotientEquivOfIsCompl _ _ hCg).symm.trans g.quotKerEquivRange
  have hσf : ∀ c : Cf, ((σf c : LinearMap.range f) : W) = f c := by
    intro c
    have : (Submodule.quotientEquivOfIsCompl _ _ hCf).symm c = Submodule.Quotient.mk (c : V) := by
      rw [LinearEquiv.symm_apply_eq, Submodule.quotientEquivOfIsCompl_apply_mk_right]
    simp only [σf, LinearEquiv.trans_apply, this, LinearMap.quotKerEquivRange_apply_mk]
  have hσg : ∀ c : Cg, ((σg c : LinearMap.range g) : W) = g c := by
    intro c
    have : (Submodule.quotientEquivOfIsCompl _ _ hCg).symm c = Submodule.Quotient.mk (c : V) := by
      rw [LinearEquiv.symm_apply_eq, Submodule.quotientEquivOfIsCompl_apply_mk_right]
    simp only [σg, LinearEquiv.trans_apply, this, LinearMap.quotKerEquivRange_apply_mk]
  let e1 : V ≃ₗ[F] V := (Submodule.prodEquivOfIsCompl _ _ hCg).symm.trans
    ((iK.prodCongr (σg.trans (iR.trans σf.symm))).trans (Submodule.prodEquivOfIsCompl _ _ hCf))
  let e2 : W ≃ₗ[F] W := (Submodule.prodEquivOfIsCompl _ _ hDf).symm.trans
    ((iR.symm.prodCongr iD.symm).trans (Submodule.prodEquivOfIsCompl _ _ hDg))
  refine ⟨e1, e2, fun x => ?_⟩
  have he2 : ∀ y : LinearMap.range f, e2 (y : W) = iR.symm y := by
    intro y
    simp [e2]
  obtain ⟨p, rfl⟩ := (Submodule.prodEquivOfIsCompl _ _ hCg).surjective x
  have h1 : e1 (Submodule.prodEquivOfIsCompl _ _ hCg p) =
      (iK p.1 : V) + (σf.symm (iR (σg p.2)) : V) := by
    simp [e1]
  rw [h1, map_add, LinearMap.mem_ker.1 (iK p.1).2, zero_add, ← hσf, LinearEquiv.apply_symm_apply,
    he2, LinearEquiv.symm_apply_apply, hσg, Submodule.coe_prodEquivOfIsCompl', map_add,
    LinearMap.mem_ker.1 p.1.2, zero_add]

def unitOf {n : ℕ} {F : Type} [Field F] (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    Matrix.GeneralLinearGroup (Fin n) F :=
  ⟨LinearMap.toMatrix' (e.symm : (Fin n → F) →ₗ[F] (Fin n → F)),
   LinearMap.toMatrix' (e : (Fin n → F) →ₗ[F] (Fin n → F)),
   by rw [← LinearMap.toMatrix'_comp]; simp,
   by rw [← LinearMap.toMatrix'_comp]; simp⟩

end OMA.W8_474198

theorem OMA.solution : type_of% @OMA.S_mo_474198.main := by
  intro F _ m n A B
  constructor
  · rintro ⟨P, Q, rfl⟩
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_det_of_right_inverse Q.mul_inv),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_det_of_right_inverse P⁻¹.mul_inv)]
  · intro h
    obtain ⟨e1, e2, he⟩ := OMA.W8_474198.lin_equiv_aux A.mulVecLin B.mulVecLin h
    refine ⟨OMA.W8_474198.unitOf e2, (OMA.W8_474198.unitOf e1)⁻¹, ?_⟩
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    show B.mulVecLin x = _
    rw [he x]
    simp [OMA.W8_474198.unitOf, Matrix.toLin'_mul]
