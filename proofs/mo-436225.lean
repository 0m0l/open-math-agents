import OMAStatements.S_mo_436225
import Mathlib

theorem dsum436225 {k : Type*} [Field k] {n : ℕ} (s : Finset (Fin n))
    (D : Fin n → OMA.S_mo_436225.Derivations k n) (a : MvPolynomial (Fin n) k) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  show Derivation.coeFnAddMonoidHom (∑ i ∈ s, D i) a = _
  rw [map_sum, Finset.sum_apply]
  rfl

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_436225.main := by
  intro k _ _ n w _ _
  let e : OMA.S_mo_436225.Derivations k n ≃ₗ[MvPolynomial (Fin n) k] (Fin n → MvPolynomial (Fin n) k) :=
    { toFun := fun D i => D (X i)
      map_add' := fun D₁ D₂ => by funext i; simp
      map_smul' := fun a D => by funext i; simp
      invFun := fun f => mkDerivation k f
      left_inv := fun D => by
        apply derivation_ext
        intro i
        simp [mkDerivation_X]
      right_inv := fun f => by
        funext i
        simp [mkDerivation_X] }
  have hb : ∀ i, (Module.Basis.ofEquivFun e) i = pderiv i := by
    intro i
    rw [Module.Basis.coe_ofEquivFun]
    apply derivation_ext
    intro j
    simp [e, mkDerivation_X, pderiv_X]
  refine ⟨Module.Basis.ofEquivFun e, hb, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    rw [hb] at hj
    have := congrArg (fun D : OMA.S_mo_436225.Derivations k n => constantCoeff (D (X j))) hj
    simp only [OMA.S_mo_436225.euler, dsum436225, Derivation.smul_apply, smul_eq_mul] at this
    simp [pderiv_X] at this
  · intro m r
    simp only [OMA.S_mo_436225.euler, dsum436225,
      Derivation.smul_apply, smul_eq_mul, smul_mul_assoc, X_mul_pderiv_monomial]
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul]
