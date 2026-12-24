import OMAStatements.S_mo_507953
import Mathlib

abbrev OMA.D507A : Type := Π i : Fin 2, MvPolynomial (Fin i) ℚ
abbrev OMA.D507B : Type := Fin 2 → ℚ

open scoped TensorProduct in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507953.main) := by
  intro h
  let iBC : Algebra OMA.D507B ℚ := (Pi.evalRingHom (fun _ => ℚ) 0).toAlgebra
  have : IsScalarTower ℚ OMA.D507B OMA.D507A := inferInstance
  have : IsScalarTower ℚ OMA.D507B ℚ :=
    IsScalarTower.of_algebraMap_eq (R := ℚ) (S := OMA.D507B) (A := ℚ) (fun c => rfl)
  let f : OMA.D507A →ₐ[OMA.D507B] ℚ :=
    { toRingHom := (MvPolynomial.constantCoeff).comp (Pi.evalRingHom _ (0 : Fin 2))
      commutes' := fun b => by
        change MvPolynomial.constantCoeff (algebraMap ℚ _ (b 0)) = b 0
        simp }
  have key : ∀ a : OMA.D507A, a ⊗ₜ[OMA.D507B] (1 : ℚ) = 1 ⊗ₜ (f a) := by
    intro a
    have hdec : a = algebraMap OMA.D507B OMA.D507A (Pi.single (M := fun _ : Fin 2 => ℚ) 0 (f a))
        + (Pi.single (M := fun _ : Fin 2 => ℚ) 1 1) • a := by
      funext i
      fin_cases i
      · simp
        change a 0 = algebraMap ℚ (MvPolynomial (Fin 0) ℚ) (Pi.single (M := fun _ : Fin 2 => ℚ) 0 (f a) 0)
        rw [Pi.single_eq_same]
        exact @MvPolynomial.eq_C_of_isEmpty ℚ (Fin 0) _ Fin.isEmpty' (a 0)
      · simp
        change algebraMap ℚ (MvPolynomial (Fin 1) ℚ) (Pi.single (M := fun _ : Fin 2 => ℚ) 0 (f a) 1) = 0
        simp
    conv_lhs => rw [hdec]
    rw [TensorProduct.add_tmul, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
    have h1 : (Pi.single (M := fun _ : Fin 2 => ℚ) 0 (f a)) • (1 : ℚ) = f a := by
      rw [Algebra.smul_def, mul_one]; change Pi.single (M := fun _ : Fin 2 => ℚ) 0 (f a) 0 = f a; simp
    have h2 : (Pi.single (M := fun _ : Fin 2 => ℚ) 1 1) • (1 : ℚ) = 0 := by
      rw [Algebra.smul_def, mul_one]; change Pi.single (M := fun _ : Fin 2 => ℚ) 1 1 0 = 0; simp
    rw [h1, h2, TensorProduct.tmul_zero, add_zero]
  let φ : OMA.D507A ⊗[OMA.D507B] ℚ →ₐ[OMA.D507B] ℚ :=
    Algebra.TensorProduct.lift f (AlgHom.id _ _) (fun _ _ => Commute.all _ _)
  let e : OMA.D507A ⊗[OMA.D507B] ℚ ≃ₐ[OMA.D507B] ℚ :=
    AlgEquiv.ofAlgHom φ Algebra.TensorProduct.includeRight
      (by ext c; simp [φ])
      (by
        apply Algebra.TensorProduct.ext'
        intro a c
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq, φ,
          Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
        have : a ⊗ₜ[OMA.D507B] c = (a ⊗ₜ[OMA.D507B] (1 : ℚ)) * ((1 : OMA.D507A) ⊗ₜ c) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [this, key, Algebra.TensorProduct.tmul_mul_tmul, mul_one])
  let s : OMA.D507A →ₐ[ℚ] OMA.D507B :=
    AlgHom.pi (fun i => (MvPolynomial.aeval (fun _ => (0 : ℚ))).comp (Pi.evalAlgHom ℚ _ i))
  have hs : s.comp (IsScalarTower.toAlgHom ℚ OMA.D507B OMA.D507A) = AlgHom.id ℚ OMA.D507B := by
    ext b i
    change MvPolynomial.aeval (fun _ => (0 : ℚ)) (algebraMap ℚ (MvPolynomial (Fin i) ℚ) (b i)) = b i
    simp
  have hg : (IsScalarTower.toAlgHom ℚ OMA.D507B ℚ).comp (Algebra.ofId ℚ OMA.D507B) = AlgHom.id ℚ ℚ :=
    Subsingleton.elim _ _
  have : Algebra.Smooth ℚ OMA.D507A :=
    { formallySmooth := inferInstance, finitePresentation := inferInstance }
  have : Algebra.Smooth ℚ OMA.D507B :=
    { formallySmooth := inferInstance, finitePresentation := inferInstance }
  haveI : Nontrivial (OMA.D507A ⊗[OMA.D507B] ℚ) := e.toRingEquiv.symm.injective.nontrivial
  have hsm : Algebra.Smooth ℚ (OMA.D507A ⊗[OMA.D507B] ℚ) :=
    Algebra.Smooth.of_equiv (e.symm.restrictScalars ℚ)
  have := h ℚ OMA.D507A OMA.D507B ℚ ⟨s, hs⟩ (Or.inl ⟨Algebra.ofId ℚ OMA.D507B, hg⟩) hsm inferInstance
  rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv, ringKrullDim_eq_zero_of_field,
    (ringKrullDimZero_iff_ringKrullDim_eq_zero).mp inferInstance, add_zero, add_zero] at this
  have hA : (1 : WithBot ℕ∞) ≤ ringKrullDim OMA.D507A := by
    have h1 := ringKrullDim_le_of_surjective (Pi.evalRingHom (fun i : Fin 2 => MvPolynomial (Fin i) ℚ) 1)
      (Function.surjective_eval 1)
    have h2 : (1 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin 1) ℚ) := by
      have := ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R := ℚ) (Fin 1)
      rw [ringKrullDim_eq_zero_of_field] at this
      simpa using this
    exact h2.trans h1
  rw [← this] at hA
  exact absurd hA (by decide)

