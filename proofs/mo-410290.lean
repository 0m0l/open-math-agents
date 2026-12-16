import OMAStatements.S_mo_410290
import Mathlib

open scoped TensorProduct

universe u

theorem mo410290_fwd (B A : Type u) [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A]
    [Algebra B A] [IsScalarTower ℂ B A] [Algebra.FiniteType ℂ A]
    (hinj : Function.Injective (PrimeSpectrum.comap (algebraMap B A))) (a : A) :
    IsNilpotent (a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a) := by
  have hBA : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType ℂ B A
  have hAT : Algebra.FiniteType A (A ⊗[B] A) := inferInstance
  have hJA : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℂ) (B := A)
  have hJT : IsJacobsonRing (A ⊗[B] A) := isJacobsonRing_of_finiteType (A := A) (B := A ⊗[B] A)
  have hrad : (nilradical (A ⊗[B] A)).jacobson = nilradical (A ⊗[B] A) :=
    hJT.out (Ideal.radical_isRadical _)
  rw [← mem_nilradical, ← hrad, Ideal.jacobson, Ideal.mem_sInf]
  rintro M ⟨-, hM⟩
  have := hM
  let _ : Field ((A ⊗[B] A) ⧸ M) := Ideal.Quotient.field M
  let π : (A ⊗[B] A) →+* (A ⊗[B] A) ⧸ M := Ideal.Quotient.mk M
  let φ1 : A →+* (A ⊗[B] A) ⧸ M := π.comp (algebraMap A (A ⊗[B] A))
  let φ2 : A →+* (A ⊗[B] A) ⧸ M :=
    π.comp (Algebra.TensorProduct.includeRight : A →ₐ[B] A ⊗[B] A).toRingHom
  have h1 : ∀ x : A, φ1 x = π (x ⊗ₜ[B] (1 : A)) := fun x => rfl
  have h2 : ∀ x : A, φ2 x = π ((1 : A) ⊗ₜ[B] x) := fun x => rfl
  have hB : φ1.comp (algebraMap B A) = φ2.comp (algebraMap B A) := by
    refine RingHom.ext fun b => ?_
    show π ((algebraMap B A b) ⊗ₜ[B] (1 : A)) = π ((1 : A) ⊗ₜ[B] (algebraMap B A b))
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hker : RingHom.ker φ1 = RingHom.ker φ2 := by
    have hc : PrimeSpectrum.comap (algebraMap B A) ⟨RingHom.ker φ1, RingHom.ker_isPrime φ1⟩ =
        PrimeSpectrum.comap (algebraMap B A) ⟨RingHom.ker φ2, RingHom.ker_isPrime φ2⟩ := by
      apply PrimeSpectrum.ext
      show Ideal.comap (algebraMap B A) (RingHom.ker φ1) =
        Ideal.comap (algebraMap B A) (RingHom.ker φ2)
      rw [RingHom.comap_ker, RingHom.comap_ker, hB]
    exact congrArg PrimeSpectrum.asIdeal (hinj hc)
  let ι : ℂ →+* (A ⊗[B] A) ⧸ M := φ1.comp (algebraMap ℂ A)
  have hft : ι.FiniteType :=
    ((RingHom.FiniteType.of_surjective π Ideal.Quotient.mk_surjective).comp
      (RingHom.finiteType_algebraMap.mpr hAT)).comp
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hfin : ι.Finite := RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr hft
  have hsurj : Function.Surjective ι :=
    (IsAlgClosed.ringHom_bijective_of_isIntegral ι hfin.to_isIntegral).2
  obtain ⟨c, hc⟩ := hsurj (φ1 a)
  have hmem : a - algebraMap ℂ A c ∈ RingHom.ker φ1 := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hc.symm
  rw [hker, RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
  have h3 : φ2 (algebraMap ℂ A c) = φ1 (algebraMap ℂ A c) := by
    rw [IsScalarTower.algebraMap_apply ℂ B A c]
    exact (RingHom.congr_fun hB (algebraMap ℂ B c)).symm
  have h6 : φ1 a = φ2 a := hc.symm.trans (h3.symm.trans hmem.symm)
  have h5 : π (a ⊗ₜ[B] (1 : A)) = π ((1 : A) ⊗ₜ[B] a) := (h1 a).symm.trans (h6.trans (h2 a))
  exact Ideal.Quotient.eq.mp h5

theorem mo410290_bwd (B A : Type u) [CommRing B] [CommRing A] [Algebra B A]
    (hnil : ∀ a : A, IsNilpotent (a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a))
    (p q : Ideal A) [p.IsPrime] [q.IsPrime] (h : p.under B = q.under B) : p ≤ q := by
  intro a hap
  by_contra haq
  have : q.LiesOver (p.under B) := ⟨h⟩
  have hinj1 : Function.Injective (algebraMap (B ⧸ p.under B) (A ⧸ p)) :=
    FaithfulSMul.algebraMap_injective _ _
  have hinj2 : Function.Injective (algebraMap (B ⧸ p.under B) (FractionRing (A ⧸ q))) := by
    rw [IsScalarTower.algebraMap_eq (B ⧸ p.under B) (A ⧸ q) (FractionRing (A ⧸ q))]
    exact (IsFractionRing.injective (A ⧸ q) (FractionRing (A ⧸ q))).comp
      (FaithfulSMul.algebraMap_injective _ _)
  have : Nontrivial ((A ⧸ p) ⊗[B ⧸ p.under B] (FractionRing (A ⧸ q))) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain _ _ _ hinj1 hinj2
  let f1 : A →ₐ[B] (A ⧸ p) := Ideal.Quotient.mkₐ B p
  let f2 : A →ₐ[B] FractionRing (A ⧸ q) :=
    (IsScalarTower.toAlgHom B (A ⧸ q) (FractionRing (A ⧸ q))).comp (Ideal.Quotient.mkₐ B q)
  let Φ : A ⊗[B] A →ₐ[B] (A ⧸ p) ⊗[B ⧸ p.under B] (FractionRing (A ⧸ q)) :=
    (Algebra.TensorProduct.mapOfCompatibleSMul (B ⧸ p.under B) B B (A ⧸ p)
      (FractionRing (A ⧸ q))).comp (Algebra.TensorProduct.map f1 f2)
  have hf1 : f1 a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hap
  have hΦ : Φ (a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a) =
      -((1 : A ⧸ p) ⊗ₜ[B ⧸ p.under B] (f2 a)) := by
    simp [Φ, hf1]
  have hne : f2 a ≠ 0 := by
    intro h0
    have h0' : algebraMap (A ⧸ q) (FractionRing (A ⧸ q)) (Ideal.Quotient.mk q a) = 0 := h0
    rw [map_eq_zero_iff _ (IsFractionRing.injective (A ⧸ q) (FractionRing (A ⧸ q)))] at h0'
    exact haq (Ideal.Quotient.eq_zero_iff_mem.mp h0')
  have hunit : IsUnit ((1 : A ⧸ p) ⊗ₜ[B ⧸ p.under B] (f2 a)) :=
    hne.isUnit.map (Algebra.TensorProduct.includeRight :
      FractionRing (A ⧸ q) →ₐ[B ⧸ p.under B] (A ⧸ p) ⊗[B ⧸ p.under B] (FractionRing (A ⧸ q)))
  obtain ⟨n, hn⟩ := (hnil a).map Φ
  rw [hΦ] at hn
  have hu := hunit.neg.pow n
  rw [hn] at hu
  exact not_isUnit_zero hu

theorem OMA.solution : type_of% @OMA.S_mo_410290.main := by
  intro B A _ _ _ _ _ _ _ _ _ _
  constructor
  · intro hinj a
    exact mo410290_fwd B A hinj a
  · intro hnil x y hxy
    have h : x.asIdeal.under B = y.asIdeal.under B := congrArg PrimeSpectrum.asIdeal hxy
    exact PrimeSpectrum.ext (le_antisymm (mo410290_bwd B A hnil x.asIdeal y.asIdeal h)
      (mo410290_bwd B A hnil y.asIdeal x.asIdeal h.symm))
