import OMAStatements.S_mo_383817

open OMA.S_mo_383817
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_383817.main := by
  intro R A E _ _ _ _ _ _ _ _
  obtain ⟨s, hs⟩ := Module.Projective.out (R := A) (P := E)
  let D := KaehlerDifferential.D R A
  let f (e : E) : A →ₗ[R] E ⊗[A] KaehlerDifferential R A :=
    ((TensorProduct.mk A E (KaehlerDifferential R A) e).restrictScalars R).comp D.toLinearMap
  let d : (E →₀ A) →ₗ[R] E ⊗[A] KaehlerDifferential R A := Finsupp.lsum R f
  have h (a : A) (v : E →₀ A) :
      d (a • v) = a • d v + Finsupp.linearCombination A id v ⊗ₜ[A] D a := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw =>
        simp only [smul_add, map_add, TensorProduct.add_tmul, hv, hw]
        ac_rfl
    | single e b =>
        simp only [d, Finsupp.smul_single, Finsupp.lsum_single,
          Finsupp.linearCombination_single, id_eq]
        change e ⊗ₜ[A] D (a * b) = a • (e ⊗ₜ[A] D b) + (b • e) ⊗ₜ[A] D a
        rw [D.leibniz]
        simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  refine ⟨d.comp (s.restrictScalars R), ?_⟩
  intro a e
  change d (s (a • e)) = a • d (s e) + e ⊗ₜ[A] D a
  rw [s.map_smul, h, hs e]
