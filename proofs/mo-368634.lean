import OMAStatements.S_mo_368634

open scoped TensorProduct
open OMA.S_mo_368634

namespace OMA.Counterexample

variable (H : Type) [Ring H] [HopfAlgebra ℂ H]

private lemma quasi [Coalgebra.IsCocomm ℂ H] :
    IsQuasitriangular (1 : H ⊗[ℂ] H) := by
  refine ⟨isUnit_one, ?_, ?_, ?_⟩
  · intro h
    rw [one_mul, mul_one]
    exact (Coalgebra.comm_comul ℂ h).symm
  · simp only [map_one, one_mul]
  · simp only [map_one, one_mul]

private noncomputable def triv : H →ₐ[ℂ] Module.End ℂ ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ).comp (Bialgebra.counitAlgHom ℂ H)

private lemma internal {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : H →ₐ[ℂ] Module.End ℂ V) :
    InternalModule (triv H) σ (Algebra.lsmul ℂ ℂ V) := by
  intro h a v
  let L : (H ⊗[ℂ] H) →ₗ[ℂ] V :=
    (TensorProduct.lift (Algebra.lsmul ℂ ℂ V).toLinearMap).comp
      ((tensorAct (triv H) σ).flip (a ⊗ₜ[ℂ] v))
  have e : L = (σ.toLinearMap.flip (a • v)) ∘ₗ (TensorProduct.lid ℂ H).toLinearMap ∘ₗ
      (Coalgebra.counit (R := ℂ) (A := H)).rTensor H := by
    apply TensorProduct.ext'
    intro x y
    simp [L, tensorAct, TensorProduct.map₂_apply_tmul, triv, smul_smul]
  change σ h (a • v) = L (Coalgebra.comul (R := ℂ) h)
  rw [e, LinearMap.comp_apply, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul]
  simp

private lemma braided : BraidedCommAlgebra (1 : H ⊗[ℂ] H) (triv H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rfl
  · intro h a b
    exact internal H (triv H) h a b
  · intro a b
    rw [show (1 : H ⊗[ℂ] H) = 1 ⊗ₜ[ℂ] 1 from rfl]
    simp [tensorAct, TensorProduct.map₂_apply_tmul, mul_comm]

abbrev V := Fin 2 → ℂ
abbrev G := V ≃ₗ[ℂ] V

private noncomputable def action : MonoidAlgebra ℂ G →ₐ[ℂ] Module.End ℂ V :=
  MonoidAlgebra.lift ℂ (Module.End ℂ V) G
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom

private lemma simple : SimpleInternalModule (A := ℂ) action (Algebra.lsmul ℂ ℂ V) := by
  refine ⟨inferInstance, ?_⟩
  intro W stable _
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  apply top_unique
  intro w _
  by_cases hw : w = 0
  · exact hw.symm ▸ W.zero_mem
  let e := LinearEquiv.toSpanNonzeroSingleton ℂ V v hv0
  let f := LinearEquiv.toSpanNonzeroSingleton ℂ V w hw
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (e.symm.trans f)
  have he : w = g v := by
    have h := hg (e 1)
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h
    simpa [e, f] using h
  have hm := stable (MonoidAlgebra.of ℂ G g) v hv
  rw [action, MonoidAlgebra.lift_of] at hm
  rw [he]
  exact hm

end OMA.Counterexample

open OMA.Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368634.main) := by
  intro h
  have bad := h (MonoidAlgebra ℂ G) 1 (quasi _) ℂ (triv _) (braided _)
    V action (Algebra.lsmul ℂ ℂ V) (internal _ _) simple
  simp [V] at bad
