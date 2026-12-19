import OMAStatements.S_mo_418720

open OMA.S_mo_418720

namespace OMA.P_mo_418720
open MvPolynomial

lemma subst_comp {k : Type*} [Field k] {d : ℕ} (w : Fin d → ℕ) (a b : F k) (h : a * b = 1) :
    (subst w a).comp (subst w b) = AlgHom.id (F k) (P k d) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [subst, AlgHom.comp_apply, aeval_X, map_mul, aeval_C, AlgHom.id_apply]
  rw [algebraMap_eq, ← mul_assoc, ← C_mul, ← mul_pow, mul_comm b a, h, one_pow, C_1, one_mul]

lemma subst_lift {k : Type*} [Field k] {d : ℕ} (w : Fin d → ℕ) (f : MvPolynomial (Fin d) k) :
    subst w (RatFunc.X : F k)⁻¹ (liftF f) = C (((RatFunc.X : F k) ^ deg w f)⁻¹) * homF w f := by
  simp only [homF]
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), C_1, one_mul]

end OMA.P_mo_418720

open OMA.P_mo_418720 in
theorem OMA.solution : type_of% @OMA.S_mo_418720.main := by
  intro k _ d w I A B
  have hX : (RatFunc.X : F k)⁻¹ * RatFunc.X = 1 := inv_mul_cancel₀ RatFunc.X_ne_zero
  have hX' : (RatFunc.X : F k) * (RatFunc.X : F k)⁻¹ = 1 := mul_inv_cancel₀ RatFunc.X_ne_zero
  let σ : P k d ≃ₐ[F k] P k d :=
    AlgEquiv.ofAlgHom (subst w (RatFunc.X : F k)⁻¹) (subst w (RatFunc.X : F k))
      (subst_comp w _ _ hX) (subst_comp w _ _ hX')
  have hspan : Ideal.span (homF w '' I.carrier) =
      (Ideal.span (liftF '' I.carrier)).map (σ : P k d →+* P k d) := by
    rw [Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨f, hf, rfl⟩
      have : homF w f = MvPolynomial.C ((RatFunc.X : F k) ^ deg w f) * σ (liftF f) := by
        show _ = _ * subst w (RatFunc.X : F k)⁻¹ (liftF f)
        rw [subst_lift, ← mul_assoc, ← MvPolynomial.C_mul,
          mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), MvPolynomial.C_1, one_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨liftF f, ⟨f, hf, rfl⟩, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      show subst w (RatFunc.X : F k)⁻¹ (liftF f) ∈ _
      rw [subst_lift]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨f, hf, rfl⟩)
  let e : A ≃ₐ[F k] B := Ideal.quotientEquivAlg _ _ σ hspan
  exact ⟨e, ⟨e.restrictScalars k, fun _ => rfl⟩,
    ⟨e.toLinearEquiv.restrictScalars (Polynomial k), fun _ => rfl⟩⟩
