import OMAStatements.S_mo_383817

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_383817.main := by
  intro R A E _ _ _ _ _ _ _ _
  obtain ⟨s, hs⟩ := Module.projective_def.mp (inferInstance : Module.Projective A E)
  let φ : (E →₀ A) →ₗ[R] (E ⊗[A] KaehlerDifferential R A) :=
    Finsupp.lsum R fun i : E =>
      ((TensorProduct.mk A E (KaehlerDifferential R A) i).restrictScalars R).comp
        (KaehlerDifferential.D R A).toLinearMap
  have hφ_single : ∀ (i : E) (a : A),
      φ (Finsupp.single i a) = i ⊗ₜ[A] KaehlerDifferential.D R A a := fun i a => by
    simp [φ]
  have hleib : ∀ (b : A) (f : E →₀ A),
      φ (b • f) = b • φ f + (Finsupp.linearCombination A id f) ⊗ₜ[A] KaehlerDifferential.D R A b := by
    intro b f
    induction f using Finsupp.induction with
    | zero =>
      simp
    | single_add i a f _ _ ih =>
      rw [smul_add, Finsupp.smul_single, smul_eq_mul, map_add, map_add, map_add,
        smul_add, TensorProduct.add_tmul, ih]
      have hsingle : φ (Finsupp.single i (b * a)) =
          b • φ (Finsupp.single i a) +
          (Finsupp.linearCombination A id (Finsupp.single i a)) ⊗ₜ[A]
            KaehlerDifferential.D R A b := by
        rw [hφ_single, hφ_single, Finsupp.linearCombination_single, id_eq,
          Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.smul_tmul',
          ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, add_comm]
      rw [hsingle]
      abel
  refine ⟨φ.comp (s.restrictScalars R), fun a e => ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, map_smul]
  rw [hleib a (s e)]
  rw [hs e]
