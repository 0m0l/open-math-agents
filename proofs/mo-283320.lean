import OMAStatements.S_mo_283320
import Mathlib

lemma OMA.exists_sigma_283320 :
    ∃ σ : ℂ ≃+* ℂ, σ ((Real.sqrt 2 : ℝ) : ℂ) = -((Real.sqrt 2 : ℝ) : ℂ) := by
  classical
  let f : ℤ√2 →+* ℂ := Complex.ofRealHom.comp (Zsqrtd.toReal (by norm_num))
  have hf : Function.Injective f :=
    Complex.ofReal_injective.comp (Zsqrtd.toReal_injective (by norm_num) (by
      intro n h
      have h1 : n ≤ 1 := by nlinarith
      have h2 : -1 ≤ n := by nlinarith
      interval_cases n <;> omega))
  let _ : Algebra (ℤ√2) ℂ := f.toAlgebra
  have : FaithfulSMul (ℤ√2) ℂ := (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' (ℤ√2) ℂ
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let e : Algebra.adjoin (ℤ√2) (Set.range v) ≃+* Algebra.adjoin (ℤ√2) (Set.range v) :=
    (hv.1.aevalEquiv.symm.toRingEquiv.trans
      (MvPolynomial.mapEquiv ι (starRingAut : ℤ√2 ≃+* ℤ√2))).trans hv.1.aevalEquiv.toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, ?_⟩
  have h1 : ((Real.sqrt 2 : ℝ) : ℂ) = algebraMap (Algebra.adjoin (ℤ√2) (Set.range v)) ℂ
      (algebraMap (ℤ√2) (Algebra.adjoin (ℤ√2) (Set.range v)) ⟨0, 1⟩) := by
    rw [← IsScalarTower.algebraMap_apply]
    simp [RingHom.algebraMap_toAlgebra, f]
  have h2 : e (algebraMap (ℤ√2) (Algebra.adjoin (ℤ√2) (Set.range v)) ⟨0, 1⟩)
      = algebraMap (ℤ√2) (Algebra.adjoin (ℤ√2) (Set.range v)) ⟨0, -1⟩ := by
    simp [e]
    rw [← MvPolynomial.algebraMap_eq]
    exact AlgEquiv.commutes _ _
  rw [h1, IsAlgClosure.equivOfEquiv_algebraMap, h2, ← IsScalarTower.algebraMap_apply]
  simp [RingHom.algebraMap_toAlgebra, f]

theorem OMA.solution : type_of% @OMA.S_mo_283320.main := by
  obtain ⟨σ, hσ⟩ := OMA.exists_sigma_283320
  let ρ : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    { toFun := fun g => ⟨(σ : ℂ →+* ℂ).mapMatrix g.1, by
        rw [← RingHom.map_det, (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2, map_one]⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := fun a b => by
        apply Subtype.ext
        simp [Matrix.map_mul]
        rfl }
  have hρ : ∀ g : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ((ρ g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
        = (g : Matrix (Fin 2) (Fin 2) ℂ).map σ := fun g => rfl
  refine ⟨ρ, ?_, ?_⟩
  · intro a b h
    have h' := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) ℂ =>
      (x : Matrix (Fin 2) (Fin 2) ℂ)) h
    simp only [hρ] at h'
    exact Subtype.ext (Matrix.map_injective σ.injective h')
  · rintro ⟨P, hP⟩
    let ζ : ℂ := ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hζ : ζ * (starRingEnd ℂ) ζ = 1 := by
      apply Complex.ext
      · simp [ζ]
        nlinarith
      · simp [ζ]
    have hζ' : (starRingEnd ℂ) ζ * ζ = 1 := by rw [mul_comm]; exact hζ
    have hsum : ζ + (starRingEnd ℂ) ζ = ((Real.sqrt 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [ζ]
    have hmem : (!![ζ, 0; 0, (starRingEnd ℂ) ζ] : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose, hζ, hζ']
      · simp [Matrix.det_fin_two, hζ]
    have h := congrArg Matrix.trace (hP ⟨_, hmem⟩)
    rw [hρ, Matrix.trace_units_conj] at h
    simp only [Matrix.trace_fin_two, Matrix.map_apply] at h
    simp at h
    rw [← map_add, hsum, hσ] at h
    have h3 : ((Real.sqrt 2 : ℝ) : ℂ) = 0 := by linear_combination (-1 / 2 : ℂ) * h
    have h4 : Real.sqrt 2 = 0 := by exact_mod_cast h3
    rw [h4] at hs
    norm_num at hs
