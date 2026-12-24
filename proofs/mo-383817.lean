import OMAStatements.S_mo_383817
import Mathlib.LinearAlgebra.Finsupp.LSum

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_383817.main := by
  intro R A E _ _ _ _ _ _ _ hp
  obtain ⟨s, hs⟩ := hp.out
  let D := KaehlerDifferential.D R A
  let L : (E →₀ A) →ₗ[R] (E ⊗[A] KaehlerDifferential R A) :=
    Finsupp.lsum R fun x =>
      ((TensorProduct.mk A E (KaehlerDifferential R A) x).restrictScalars R).comp D.toLinearMap
  refine ⟨L.comp (s.restrictScalars R), ?_⟩
  intro a e
  have h (f : E →₀ A) :
      L (a • f) = a • L f + (Finsupp.linearCombination A id f) ⊗ₜ[A] D a := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [smul_add, map_add, hf, hg, map_add, map_add, smul_add, TensorProduct.add_tmul]
      exact add_add_add_comm _ _ _ _
    | single x b =>
      rw [Finsupp.smul_single, smul_eq_mul, Finsupp.linearCombination_single]
      simp only [L, Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        TensorProduct.mk_apply, id_eq]
      change x ⊗ₜ[A] D (a * b) = a • (x ⊗ₜ[A] D b) + (b • x) ⊗ₜ[A] D a
      rw [D.leibniz, TensorProduct.tmul_add, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul, TensorProduct.smul_tmul]
  change L (s (a • e)) = a • L (s e) + e ⊗ₜ[A] D a
  rw [map_smul, h, hs e]
