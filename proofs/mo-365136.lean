import OMAStatements.S_mo_365136
import Mathlib

-- Credit: @pankajarm

noncomputable def OMA.aux_invHom (k G : Type*) [CommRing k] [Group G] :
    G →* (MonoidAlgebra k G)ᵐᵒᵖ where
  toFun g := MulOpposite.op (MonoidAlgebra.single g⁻¹ 1)
  map_one' := by simp [MonoidAlgebra.one_def]
  map_mul' g h := by
    apply MulOpposite.unop_injective
    simp [MonoidAlgebra.single_mul_single]

noncomputable def OMA.aux_f (k G : Type*) [CommRing k] [Group G] :
    MonoidAlgebra k G →ₐ[k] (MonoidAlgebra k G)ᵐᵒᵖ :=
  MonoidAlgebra.lift k (MonoidAlgebra k G)ᵐᵒᵖ G (OMA.aux_invHom k G)

theorem OMA.aux_f_single (k G : Type*) [CommRing k] [Group G] (g : G) (c : k) :
    OMA.aux_f k G (MonoidAlgebra.single g c) = MulOpposite.op (MonoidAlgebra.single g⁻¹ c) := by
  rw [OMA.aux_f, MonoidAlgebra.lift_single]
  apply MulOpposite.unop_injective
  simp [OMA.aux_invHom, MonoidAlgebra.smul_single]

noncomputable def OMA.aux_g (k G : Type*) [CommRing k] [Group G] :
    (MonoidAlgebra k G)ᵐᵒᵖ →ₐ[k] MonoidAlgebra k G :=
  (AlgEquiv.opOp k (MonoidAlgebra k G)).symm.toAlgHom.comp (AlgHom.op (OMA.aux_f k G))

theorem OMA.aux_g_apply (k G : Type*) [CommRing k] [Group G] (x : (MonoidAlgebra k G)ᵐᵒᵖ) :
    OMA.aux_g k G x = MulOpposite.unop (OMA.aux_f k G (MulOpposite.unop x)) := rfl

theorem OMA.aux_invol (k G : Type*) [CommRing k] [Group G] (y : MonoidAlgebra k G) :
    MulOpposite.unop (OMA.aux_f k G (MulOpposite.unop (OMA.aux_f k G y))) = y := by
  have h : (OMA.aux_g k G).comp (OMA.aux_f k G) = AlgHom.id k _ := by
    apply MonoidAlgebra.algHom_ext
    · intro x
      rw [AlgHom.comp_apply, OMA.aux_g_apply, OMA.aux_f_single, MulOpposite.unop_op,
        OMA.aux_f_single, MulOpposite.unop_op, inv_inv, AlgHom.id_apply]
    · exact Subsingleton.elim _ _
  have := congrArg (fun φ => φ y) h
  simpa [OMA.aux_g_apply] using this

theorem OMA.solution : type_of% @OMA.S_mo_365136.main := by
  intro k G _ _
  let e : MonoidAlgebra k G ≃ₐ[k] (MonoidAlgebra k G)ᵐᵒᵖ :=
    AlgEquiv.ofAlgHom (OMA.aux_f k G) (OMA.aux_g k G)
      (by
        refine AlgHom.ext fun x => ?_
        apply MulOpposite.unop_injective
        simp only [AlgHom.comp_apply, OMA.aux_g_apply, AlgHom.id_apply]
        exact OMA.aux_invol k G (MulOpposite.unop x))
      (by
        refine AlgHom.ext fun y => ?_
        simp only [AlgHom.comp_apply, OMA.aux_g_apply, AlgHom.id_apply]
        exact OMA.aux_invol k G y)
  refine ⟨e, fun g c => OMA.aux_f_single k G g c, fun x => OMA.aux_invol k G x⟩
