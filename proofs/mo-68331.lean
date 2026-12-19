import OMAStatements.S_mo_68331
import Mathlib

theorem Ymem {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    {I : Type*} {A : Type*} (q : (I → M) → A) (g : M ≃ₗ[R] M) :
    g ∈ OMA.S_mo_68331.isometries q ↔ ∀ x, q (fun j => g (x j)) = q x := by
  unfold OMA.S_mo_68331.isometries
  letI := OMA.S_mo_68331.pullbackAction (R := R) (M := M) I A
  rw [MulAction.mem_stabilizer_iff]
  change (fun x => q (fun j => g.symm (x j))) = q ↔ _
  constructor
  · intro h x
    have := congrFun h (fun j => g (x j))
    simp only [LinearEquiv.symm_apply_apply] at this
    exact this.symm
  · intro h
    funext x
    have := h (fun j => g.symm (x j))
    simp only [LinearEquiv.apply_symm_apply] at this
    exact this.symm

theorem OMA.solution : type_of% @OMA.S_mo_68331.main := by
  refine ⟨fun {R} _ {M} _ _ {N} _ _ {I} {A} q => ⟨Ymem q, fun e => ?_⟩, ?_⟩
  · ext h
    rw [Subgroup.mem_map, Ymem]
    constructor
    · rintro ⟨g, hg, rfl⟩ x
      rw [Ymem] at hg
      simp only [OMA.S_mo_68331.transport, MulEquiv.coe_toMonoidHom, OMA.S_mo_68331.conjugate,
        MulEquiv.coe_mk, Equiv.coe_fn_mk, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      exact hg _
    · intro hh
      refine ⟨(OMA.S_mo_68331.conjugate e).symm h, ?_, by simp⟩
      rw [Ymem]
      intro y
      have := hh (fun j => e (y j))
      simpa [OMA.S_mo_68331.transport, OMA.S_mo_68331.conjugate] using this
  · intro R _ n _ _ I A q
    let φ : Matrix.GeneralLinearGroup n R ≃* ((n → R) ≃ₗ[R] (n → R)) :=
      Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv R (n → R))
    have hφ : ∀ g v, φ g v = (↑g : Matrix n n R).mulVec v := fun g v => rfl
    refine ⟨(OMA.S_mo_68331.isometries (R := R) q).map φ.symm.toMonoidHom, fun g => ?_,
      ⟨((OMA.S_mo_68331.isometries (R := R) q).equivMapOfInjective φ.symm.toMonoidHom
        φ.symm.injective).symm⟩⟩
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_symm, Ymem]
    simp only [hφ]
