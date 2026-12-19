import OMAStatements.S_mo_288833

open OMA.S_mo_288833
open scoped TensorProduct
open Algebra.TensorProduct

private theorem conjEmb (k K L : Type) [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Normal k K] (s t : K →ₐ[k] L) :
    ∃ σ : K ≃ₐ[k] K, ∀ x, s (σ x) = t x := by
  letI : Algebra K L := s.toRingHom.toAlgebra
  letI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun r => (s.commutes r).symm
  refine ⟨t.restrictNormal' K, ?_⟩
  intro x
  exact t.restrictNormal_commutes K x

theorem OMA.solution : type_of% @OMA.S_mo_288833.main := by
  classical
  intro k _ A _ _
  let K := AlgebraicClosure k
  let B := A ⊗[k] K
  let i : A →+* B := includeLeftRingHom
  constructor
  · intro p hp
    obtain ⟨P, hP, h⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := B) p
    exact ⟨P, hP, h.over.symm⟩
  · intro P Q hP hQ
    constructor
    · intro h
      let p := P.comap i
      haveI : p.IsPrime := hP.comap i
      let u := Ideal.ResidueField.map p P i rfl
      let v := Ideal.ResidueField.map p Q i h
      letI : Algebra p.ResidueField P.ResidueField := u.toAlgebra
      letI : Algebra p.ResidueField Q.ResidueField := v.toAlgebra
      let T := P.ResidueField ⊗[p.ResidueField] Q.ResidueField
      obtain ⟨m, hm⟩ := Ideal.exists_maximal (α := T)
      let L := T ⧸ m
      letI : Field L := Ideal.Quotient.field m
      let eP : P.ResidueField →+* L := (Ideal.Quotient.mk m).comp includeLeftRingHom
      let eQ : Q.ResidueField →+* L := (Ideal.Quotient.mk m).comp includeRight.toRingHom
      have he (a : A) :
          eP (algebraMap B P.ResidueField (i a)) =
          eQ (algebraMap B Q.ResidueField (i a)) := by
        rw [← Ideal.ResidueField.map_algebraMap p P i rfl a,
          ← Ideal.ResidueField.map_algebraMap p Q i h a]
        change Ideal.Quotient.mk m (u (algebraMap A p.ResidueField a) ⊗ₜ[p.ResidueField] 1) =
          Ideal.Quotient.mk m (1 ⊗ₜ[p.ResidueField] v (algebraMap A p.ResidueField a))
        congr 1
        change (algebraMap p.ResidueField P.ResidueField _ ⊗ₜ[p.ResidueField] 1) =
          (1 ⊗ₜ[p.ResidueField] algebraMap p.ResidueField Q.ResidueField _)
        rw [Algebra.algebraMap_eq_smul_one (R := p.ResidueField) (A := P.ResidueField),
          Algebra.algebraMap_eq_smul_one (R := p.ResidueField) (A := Q.ResidueField),
          TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      let gP : B →+* L := eP.comp (algebraMap B P.ResidueField)
      let gQ : B →+* L := eQ.comp (algebraMap B Q.ResidueField)
      letI : Algebra k L := (gP.comp (algebraMap k B)).toAlgebra
      let fP : B →ₐ[k] L := ⟨gP, fun _ => rfl⟩
      let fQ : B →ₐ[k] L := ⟨gQ, fun r => by
        change gQ (algebraMap k B r) = gP (algebraMap k B r)
        exact (he (algebraMap k A r)).symm⟩
      let s : K →ₐ[k] L := fP.comp includeRight
      let t : K →ₐ[k] L := fQ.comp includeRight
      obtain ⟨σ, hs⟩ := conjEmb k K L s t
      have hf : fQ = fP.comp (Algebra.TensorProduct.map (AlgHom.id k A) σ.toAlgHom) := by
        apply AlgHom.coe_ringHom_injective
        apply Algebra.TensorProduct.ringHom_ext
        · apply RingHom.ext
          intro a
          change fQ (a ⊗ₜ[k] (1 : K)) =
            fP (Algebra.TensorProduct.map (AlgHom.id k A) σ.toAlgHom (a ⊗ₜ[k] (1 : K)))
          rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
          exact (he a).symm
        · apply RingHom.ext
          intro b
          change fQ ((1 : A) ⊗ₜ[k] b) =
            fP (Algebra.TensorProduct.map (AlgHom.id k A) σ.toAlgHom ((1 : A) ⊗ₜ[k] b))
          rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
          exact (hs b).symm
      refine ⟨σ, ?_⟩
      ext x
      have h1 (y : B) : fP y = 0 ↔ y ∈ P := by
        change eP (algebraMap B P.ResidueField y) = 0 ↔ _
        rw [map_eq_zero_iff eP eP.injective, Ideal.algebraMap_residueField_eq_zero]
      have h2 (y : B) : fQ y = 0 ↔ y ∈ Q := by
        change eQ (algebraMap B Q.ResidueField y) = 0 ↔ _
        rw [map_eq_zero_iff eQ eQ.injective, Ideal.algebraMap_residueField_eq_zero]
      rw [← h2, Ideal.mem_comap, ← h1, hf]
      rfl
    · rintro ⟨σ, rfl⟩
      ext a
      change i a ∈ P ↔ Algebra.TensorProduct.map (AlgHom.id k A) σ.toAlgHom (i a) ∈ P
      simp [i, includeLeftRingHom]
