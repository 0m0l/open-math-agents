import OMAStatements.S_mo_280548
import Mathlib

open DualNumber TensorProduct Polynomial

noncomputable def OMA.Phi : (Polynomial ℚ)ᵐᵒᵖ ⊗[ℚ] Polynomial ℚ →ₐ[ℚ] DualNumber ℚ :=
  Algebra.TensorProduct.lift ((Polynomial.aeval (0 : DualNumber ℚ)).comp (AlgEquiv.toOpposite ℚ (Polynomial ℚ)).symm.toAlgHom) (Polynomial.aeval DualNumber.eps) (fun _ _ => Commute.all _ _)

theorem OMA.key (T : (Polynomial ℚ)ᵐᵒᵖ ⊗[ℚ] Polynomial ℚ) :
    (OMA.Phi T).fst = (OMA.S_mo_280548.mult ℚ (Polynomial ℚ) T).eval 0 := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul x q =>
    obtain ⟨p, rfl⟩ := MulOpposite.op_surjective x
    have h1 : (Polynomial.aeval (DualNumber.eps : DualNumber ℚ) q).fst = q.eval 0 := by
      have := Polynomial.aeval_algHom_apply (TrivSqZeroExt.fstHom ℚ ℚ ℚ) (DualNumber.eps : DualNumber ℚ) q
      simp only [TrivSqZeroExt.fstHom_apply] at this
      rw [← this]
      simp [Polynomial.coe_aeval_eq_eval]
    have h0 : (Polynomial.aeval (0 : DualNumber ℚ) p) = algebraMap ℚ _ (p.eval 0) := by
      rw [show (0:DualNumber ℚ) = algebraMap ℚ _ 0 from (map_zero _).symm, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]
    simp [OMA.Phi, OMA.S_mo_280548.mult, Algebra.TensorProduct.lift_tmul, h0, h1, Polynomial.eval_mul]
    left
    simp [TrivSqZeroExt.algebraMap_eq_inl]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280548.main) := by
  intro h
  obtain ⟨T, hcomm, hmult, -⟩ := h ℚ (Polynomial ℚ)
  have h2 := congrArg OMA.Phi (hcomm X)
  rw [map_mul, map_mul] at h2
  have e1 : OMA.Phi (MulOpposite.op X ⊗ₜ[ℚ] 1) = 0 := by
    simp [OMA.Phi, Algebra.TensorProduct.lift_tmul]
  have e2 : OMA.Phi (1 ⊗ₜ[ℚ] X) = DualNumber.eps := by
    simp [OMA.Phi, Algebra.TensorProduct.lift_tmul]
  rw [e1, e2, mul_zero] at h2
  have h3 := congrArg TrivSqZeroExt.snd h2
  simp at h3
  have h4 := OMA.key T
  rw [hmult] at h4
  simp at h4
  exact zero_ne_one (h3.trans h4)
