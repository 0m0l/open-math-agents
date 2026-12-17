import OMAStatements.S_mo_139028

open OMA.S_mo_139028
open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_139028.main := by
  classical
  constructor
  · intro S R P Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ hφ
    ext x
    rw [LinearMap.zero_apply]
    apply (Module.forall_dual_apply_eq_zero_iff R (φ x)).mp
    intro d
    apply isNilpotent_iff_eq_zero.mp
    apply nilpotent_iff_mem_prime.mpr
    intro J hJ
    letI : J.IsPrime := hJ
    let q : PrimeSpectrum R := ⟨J, hJ⟩
    let p := PrimeSpectrum.comap (algebraMap S R) q
    let g : R →ₐ[S] J.ResidueField := IsScalarTower.toAlgHom S R J.ResidueField
    let f : p.asIdeal.ResidueField →ₐ[S] J.ResidueField :=
      { toRingHom := Ideal.ResidueField.map p.asIdeal J (algebraMap S R) rfl
        commutes' := fun s => (Ideal.ResidueField.map_algebraMap p.asIdeal J (algebraMap S R) rfl s).trans
          (IsScalarTower.algebraMap_apply S R J.ResidueField s).symm }
    have hz : (1 : p.asIdeal.ResidueField) ⊗ₜ[S] φ x = 0 := by
      have hh := LinearMap.congr_fun (hφ p) ((1 : p.asIdeal.ResidueField) ⊗ₜ[S] x)
      simpa only [LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply, LinearMap.zero_apply] using hh
    have hz' : (1 : p.asIdeal.ResidueField) ⊗ₜ[S] d (φ x) = 0 := by
      have hh := congrArg
        (TensorProduct.map (LinearMap.id : p.asIdeal.ResidueField →ₗ[S] p.asIdeal.ResidueField)
          (d.restrictScalars S)) hz
      simpa only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.restrictScalars_apply, map_zero] using hh
    let L := Algebra.TensorProduct.lift f g (fun u v => mul_comm (f u) (g v))
    have hh : g (d (φ x)) = 0 := calc
      _ = f 1 * g (d (φ x)) := by rw [map_one, one_mul]
      _ = L ((1 : p.asIdeal.ResidueField) ⊗ₜ[S] d (φ x)) := by rfl
      _ = L 0 := congrArg L hz'
      _ = 0 := map_zero L
    exact Ideal.algebraMap_residueField_eq_zero.mp hh
  · intro R _ _ hn
    rw [isReduced_iff] at hn
    push_neg at hn
    obtain ⟨a, ha, hne⟩ := hn
    refine ⟨LinearMap.mulLeft R a, ?_, ?_⟩
    · intro p
      apply AlgebraTensorModule.ext
      intro k x
      rw [LinearMap.baseChange_tmul, LinearMap.zero_apply, LinearMap.restrictScalars_apply,
        LinearMap.mulLeft_apply]
      change k ⊗ₜ[R] (a • x) = 0
      rw [TensorProduct.tmul_smul]
      have hk : a • k = 0 := by
        rw [Algebra.smul_def (R := R) (A := p.asIdeal.ResidueField)]
        rw [Ideal.algebraMap_residueField_eq_zero.mpr (nilpotent_iff_mem_prime.mp ha _ p.isPrime),
          zero_mul]
      calc
        _ = (0 : p.asIdeal.ResidueField) ⊗ₜ[R] x :=
          congrArg (fun t : p.asIdeal.ResidueField => t ⊗ₜ[R] x) hk
        _ = 0 := TensorProduct.zero_tmul _ _
    · intro he
      have hh := LinearMap.congr_fun he 1
      exact hne (by simpa [LinearMap.mulLeft_apply] using hh)
