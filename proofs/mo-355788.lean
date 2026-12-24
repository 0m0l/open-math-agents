import OMAStatements.S_mo_355788
import Mathlib

namespace OMA.S_mo_355788

noncomputable def psi {F π : Type} [Group F] [Group π] (φ : F →* π) :
    F →* MulAut (Abelianization φ.ker) where
  toFun x := MulEquiv.abelianizationCongr (MulAut.conjNormal x : MulAut φ.ker)
  map_one' := by
    refine MulEquiv.ext fun a => ?_
    induction a using QuotientGroup.induction_on with
    | H k =>
      show Abelianization.of ((MulAut.conjNormal (1 : F) : MulAut φ.ker) k) = Abelianization.of k
      rw [map_one]
      rfl
  map_mul' x y := by
    refine MulEquiv.ext fun a => ?_
    induction a using QuotientGroup.induction_on with
    | H k =>
      show Abelianization.of ((MulAut.conjNormal (x * y) : MulAut φ.ker) k)
        = Abelianization.of
          ((MulAut.conjNormal x : MulAut φ.ker) ((MulAut.conjNormal y : MulAut φ.ker) k))
      rw [map_mul]
      rfl

theorem psi_apply {F π : Type} [Group F] [Group π] (φ : F →* π) (x : F) (k : φ.ker) :
    psi φ x (Abelianization.of k)
      = Abelianization.of ((MulAut.conjNormal x : MulAut φ.ker) k) := rfl

theorem psi_ker {F π : Type} [Group F] [Group π] (φ : F →* π) : φ.ker ≤ (psi φ).ker := by
  intro k' hk'
  rw [MonoidHom.mem_ker]
  refine MulEquiv.ext fun a => ?_
  induction a using QuotientGroup.induction_on with
  | H k =>
    show psi φ k' (Abelianization.of k) = Abelianization.of k
    rw [psi_apply]
    have e : ((MulAut.conjNormal k' : MulAut φ.ker) k) = ⟨k', hk'⟩ * k * (⟨k', hk'⟩ : φ.ker)⁻¹ := by
      apply Subtype.ext
      rw [MulAut.conjNormal_apply]
      rfl
    rw [e, map_mul, map_mul, map_inv, mul_inv_cancel_comm]

end OMA.S_mo_355788

theorem OMA.solution : type_of% @OMA.S_mo_355788.main := by
  intro F π _ _ φ hφ
  have hr : Function.RightInverse (Function.surjInv hφ) φ := Function.rightInverse_surjInv hφ
  obtain ⟨ρ₀, hρ⟩ : ∃ ρ₀ : π →* MulAut (Abelianization φ.ker),
      ∀ x, ρ₀ (φ x) = OMA.S_mo_355788.psi φ x :=
    ⟨φ.liftOfRightInverse (Function.surjInv hφ) hr
        ⟨OMA.S_mo_355788.psi φ, OMA.S_mo_355788.psi_ker φ⟩,
      fun x => φ.liftOfRightInverse_comp_apply (Function.surjInv hφ) hr
        ⟨OMA.S_mo_355788.psi φ, OMA.S_mo_355788.psi_ker φ⟩ x⟩
  refine ⟨ρ₀, ?_, ?_⟩
  · intro x k
    rw [hρ x, OMA.S_mo_355788.psi_apply]
    exact congrArg Abelianization.of (Subtype.ext (MulAut.conjNormal_apply x k))
  · intro ρ' h
    refine MonoidHom.ext fun y => ?_
    obtain ⟨x, rfl⟩ := hφ y
    refine MulEquiv.ext fun a => ?_
    induction a using QuotientGroup.induction_on with
    | H k =>
      show ρ' (φ x) (Abelianization.of k) = ρ₀ (φ x) (Abelianization.of k)
      rw [h x k, hρ x, OMA.S_mo_355788.psi_apply]
      exact congrArg Abelianization.of (Subtype.ext (MulAut.conjNormal_apply x k).symm)
