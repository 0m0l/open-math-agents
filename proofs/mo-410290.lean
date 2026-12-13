import OMAStatements.S_mo_410290
import Mathlib

open scoped TensorProduct

namespace OMA.P_mo_410290

universe u

theorem key_le {B A K L F : Type*} [CommRing B] [CommRing A] [Field K] [Field L] [Field F]
    [Algebra B A] (iK : A →+* K) (iL : A →+* L) (j : B →+* F) (jK : F →+* K) (jL : F →+* L)
    (hK : iK.comp (algebraMap B A) = jK.comp j) (hL : iL.comp (algebraMap B A) = jL.comp j)
    (h : ∀ a : A, IsNilpotent (a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a))
    (a : A) (ha : iK a = 0) : iL a = 0 := by
  let : Algebra F K := jK.toAlgebra
  let : Algebra F L := jL.toAlgebra
  have : Nontrivial (K ⊗[F] L) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain F K L
      (RingHom.injective _) (RingHom.injective _)
  let : Algebra B (K ⊗[F] L) := ((algebraMap F (K ⊗[F] L)).comp j).toAlgebra
  let f : A →ₐ[B] K ⊗[F] L :=
    { toRingHom := (Algebra.TensorProduct.includeLeftRingHom).comp iK
      commutes' := fun b => by
        have := congrArg (fun g => g b) hK
        simp only [RingHom.coe_comp, Function.comp_apply] at this
        change iK (algebraMap B A b) ⊗ₜ[F] (1 : L) = algebraMap F (K ⊗[F] L) (j b)
        rw [this, Algebra.TensorProduct.algebraMap_apply]
        rfl }
  let g : A →ₐ[B] K ⊗[F] L :=
    { toRingHom := (Algebra.TensorProduct.includeRight (R := F) (A := K)).toRingHom.comp iL
      commutes' := fun b => by
        have := congrArg (fun g => g b) hL
        simp only [RingHom.coe_comp, Function.comp_apply] at this
        change (1 : K) ⊗ₜ[F] iL (algebraMap B A b) = algebraMap F (K ⊗[F] L) (j b)
        rw [this, Algebra.TensorProduct.algebraMap_apply']
        rfl }
  let φ := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  by_contra hne
  have hn := (h a).map φ
  rw [map_sub, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul] at hn
  have h1 : f a = 0 := by
    change iK a ⊗ₜ[F] (1 : L) = 0
    rw [ha, TensorProduct.zero_tmul]
  rw [h1, zero_mul, map_one, one_mul, zero_sub, isNilpotent_neg_iff] at hn
  have hu : IsUnit (g a) := by
    refine ⟨⟨g a, (1 : K) ⊗ₜ[F] (iL a)⁻¹, ?_, ?_⟩, rfl⟩
    · change ((1 : K) ⊗ₜ[F] iL a) * ((1 : K) ⊗ₜ[F] (iL a)⁻¹) = 1
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_inv_cancel₀ hne]
      rfl
    · change ((1 : K) ⊗ₜ[F] (iL a)⁻¹) * ((1 : K) ⊗ₜ[F] iL a) = 1
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, inv_mul_cancel₀ hne]
      rfl
  exact hn.not_isUnit hu

theorem rev {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
    (h : ∀ a : A, IsNilpotent (a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a)) :
    Function.Injective (PrimeSpectrum.comap (algebraMap B A)) := by
  have hle : ∀ p q : PrimeSpectrum A,
      PrimeSpectrum.comap (algebraMap B A) p = PrimeSpectrum.comap (algebraMap B A) q →
      p.asIdeal ≤ q.asIdeal := by
    intro p q hpq a ha
    set r := PrimeSpectrum.comap (algebraMap B A) p with hr
    have hp : r.asIdeal = p.asIdeal.comap (algebraMap B A) := rfl
    have hq : r.asIdeal = q.asIdeal.comap (algebraMap B A) := by rw [hpq]; rfl
    have := key_le (algebraMap A p.asIdeal.ResidueField) (algebraMap A q.asIdeal.ResidueField)
      (algebraMap B r.asIdeal.ResidueField)
      (Ideal.ResidueField.map r.asIdeal p.asIdeal (algebraMap B A) hp)
      (Ideal.ResidueField.map r.asIdeal q.asIdeal (algebraMap B A) hq)
      (by ext b; simp) (by ext b; simp) h a (by simpa using ha)
    simpa using this
  intro p q hpq
  exact PrimeSpectrum.ext (le_antisymm (hle p q hpq) (hle q p hpq.symm))

theorem nil_of_maximal {T : Type*} [CommRing T] [IsJacobsonRing T] (x : T)
    (hx : ∀ M : Ideal T, M.IsMaximal → x ∈ M) : IsNilpotent x := by
  have hj : x ∈ (⊥ : Ideal T).jacobson := Ideal.mem_sInf.mpr (fun J hJ => hx J hJ.2)
  rw [← Ideal.radical_eq_jacobson] at hj
  obtain ⟨n, hn⟩ := hj
  exact ⟨n, by simpa using hn⟩

theorem surj_of_ft {L : Type*} [Field L] (g : ℂ →+* L) (hg : g.FiniteType) :
    Function.Surjective g := by
  have hf : g.Finite := RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr hg
  exact (IsAlgClosed.ringHom_bijective_of_isIntegral g hf.to_isIntegral).2

theorem fwd {B A : Type u} [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A]
    [Algebra B A] [IsScalarTower ℂ B A]
    [Algebra.FiniteType ℂ B] [Algebra.FiniteType ℂ A]
    (hinj : Function.Injective (PrimeSpectrum.comap (algebraMap B A))) (a : A) :
    IsNilpotent (a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a) := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℂ)
  have : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType ℂ B A
  have : IsJacobsonRing (A ⊗[B] A) := isJacobsonRing_of_finiteType (A := A)
  apply nil_of_maximal
  intro M hM
  let L := A ⊗[B] A ⧸ M
  let _ : Field L := Ideal.Quotient.field M
  let f1 : A →+* L := (Ideal.Quotient.mk M).comp (algebraMap A (A ⊗[B] A))
  let f2 : A →+* L := (Ideal.Quotient.mk M).comp
    (Algebra.TensorProduct.includeRight (R := B) (A := A)).toRingHom
  have hT : (algebraMap A (A ⊗[B] A)).FiniteType := by
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hft : (f1.comp (algebraMap ℂ A)).FiniteType :=
    ((RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).comp hT).comp
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hsurj := surj_of_ft _ hft
  have hB : f1.comp (algebraMap B A) = f2.comp (algebraMap B A) := by
    ext b
    change Ideal.Quotient.mk M (algebraMap B A b ⊗ₜ[B] (1 : A)) =
      Ideal.Quotient.mk M ((1 : A) ⊗ₜ[B] algebraMap B A b)
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hk1 : (RingHom.ker f1).IsPrime := RingHom.ker_isPrime f1
  have hk2 : (RingHom.ker f2).IsPrime := RingHom.ker_isPrime f2
  have hker : RingHom.ker f1 = RingHom.ker f2 := by
    have := @hinj ⟨RingHom.ker f1, hk1⟩ ⟨RingHom.ker f2, hk2⟩ (by
      ext1
      ext x
      change f1 (algebraMap B A x) = 0 ↔ f2 (algebraMap B A x) = 0
      rw [show f1 (algebraMap B A x) = f2 (algebraMap B A x) from congrArg (fun g => g x) hB])
    exact congrArg PrimeSpectrum.asIdeal this
  obtain ⟨c, hc⟩ := hsurj (f1 a)
  have hc' : f1 (algebraMap ℂ A c) = f2 (algebraMap ℂ A c) := by
    rw [IsScalarTower.algebraMap_apply ℂ B A]
    exact congrArg (fun g => g (algebraMap ℂ B c)) hB
  have h1 : a - algebraMap ℂ A c ∈ RingHom.ker f1 := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hc.symm
  rw [hker, RingHom.mem_ker, map_sub, sub_eq_zero] at h1
  have h12 : f1 a = f2 a := by rw [h1, ← hc']; exact hc.symm
  rw [← Ideal.Quotient.eq]
  exact h12

end OMA.P_mo_410290

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_410290.main := by
  intro B A _ _ _ _ _ _ _ _ _ _
  exact ⟨fun h a => OMA.P_mo_410290.fwd h a, OMA.P_mo_410290.rev⟩
