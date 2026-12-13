import OMAStatements.S_mo_354088
import Mathlib

namespace OMA.P354088

open Cardinal

theorem gen (R : Type) [CommRing R] (d : ℕ) (Q : Type) [AddCommGroup Q] [Module R Q] :
    Cardinal.mk {N : Submodule R (Fin d → R) // Nonempty (((Fin d → R) ⧸ N) ≃ₗ[R] Q)} *
      Cardinal.mk (Q ≃ₗ[R] Q) =
    Cardinal.mk {v : Fin d → Q // Submodule.span R (Set.range v) = ⊤} := by
  classical
  let M := Fin d → R
  let S := {N : Submodule R M // Nonempty ((M ⧸ N) ≃ₗ[R] Q)}
  let L := {f : M →ₗ[R] Q // Function.Surjective f}
  -- tuples generating Q are surjective linear maps
  have eTL : {v : Fin d → Q // Submodule.span R (Set.range v) = ⊤} ≃ L :=
    { toFun := fun v => ⟨(Pi.basisFun R (Fin d)).constr R v.1, by
        rw [← LinearMap.range_eq_top, Module.Basis.constr_range, v.2]⟩
      invFun := fun f => ⟨((Pi.basisFun R (Fin d)).constr R).symm f.1, by
        have h := f.2
        rw [← LinearMap.range_eq_top, ← ((Pi.basisFun R (Fin d)).constr R).apply_symm_apply f.1,
          Module.Basis.constr_range] at h
        exact h⟩
      left_inv := fun v => by ext1; simp
      right_inv := fun f => by ext1; simp }
  let g : L → S := fun f => ⟨LinearMap.ker f.1, ⟨LinearMap.quotKerEquivOfSurjective f.1 f.2⟩⟩
  have efib : ∀ N : S, {f : L // g f = N} ≃ (Q ≃ₗ[R] Q) := by
    intro N
    let e : (M ⧸ N.1) ≃ₗ[R] Q := Classical.choice N.2
    have hk : ∀ f : {f : L // g f = N}, LinearMap.ker f.1.1 = N.1 := fun f =>
      congrArg Subtype.val f.2
    exact
      { toFun := fun f => e.symm.trans ((Submodule.quotEquivOfEq N.1 _ (hk f).symm).trans
          (LinearMap.quotKerEquivOfSurjective f.1.1 f.1.2))
        invFun := fun σ => ⟨⟨(σ.toLinearMap.comp e.toLinearMap).comp N.1.mkQ, by
            intro q
            obtain ⟨x, hx⟩ := Submodule.mkQ_surjective N.1 (e.symm (σ.symm q))
            exact ⟨x, by simp [hx]⟩⟩, by
            apply Subtype.ext
            change LinearMap.ker ((σ.toLinearMap.comp e.toLinearMap).comp N.1.mkQ) = N.1
            rw [LinearMap.ker_comp, LinearEquiv.ker_comp, LinearEquiv.ker]
            exact Submodule.ker_mkQ _⟩
        left_inv := fun f => by
          apply Subtype.ext; apply Subtype.ext
          ext x
          simp
        right_inv := fun σ => by
          ext q
          obtain ⟨x, hx⟩ := Submodule.mkQ_surjective N.1 (e.symm q)
          have : q = e (N.1.mkQ x) := by rw [hx]; simp
          rw [this]
          simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
          erw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk] }
  rw [Cardinal.mk_congr eTL, ← Cardinal.mk_congr (Equiv.sigmaFiberEquiv g), Cardinal.mk_sigma]
  simp_rw [Cardinal.mk_congr (efib _)]
  rw [Cardinal.sum_const']

end OMA.P354088

theorem OMA.solution : type_of% @OMA.S_mo_354088.main := by
  intro K _ _ d I _
  exact OMA.P354088.gen _ d _
