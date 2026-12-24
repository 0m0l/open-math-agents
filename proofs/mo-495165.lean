import OMAStatements.S_mo_495165

open OMA.S_mo_495165
open NumberField Module
open scoped NumberField

private abbrev E := CyclotomicField 13 ℚ

local instance : IsCyclotomicExtension {13} ℚ E :=
  CyclotomicField.isCyclotomicExtension (n := 13) (K := ℚ)
local instance : NumberField E := IsCyclotomicExtension.numberField {13} ℚ E
local instance : IsCMField E :=
  IsCyclotomicExtension.Rat.isCMField E (S := {13}) ⟨13, rfl, by decide⟩
local instance : IsGalois ℚ E := IsCyclotomicExtension.isGalois {13} ℚ E

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495165.main) := by
  intro claim
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let e := IsCyclotomicExtension.Rat.galEquivZMod 13 E
  let u : (ZMod 13)ˣ := ⟨4, 10, by decide, by decide⟩
  let G := Subgroup.zpowers (e.symm u)
  let F := IntermediateField.fixedField G
  have hg : Nat.card G = 6 := by
    rw [Nat.card_zpowers, MulEquiv.orderOf_eq, orderOf_eq_iff (by decide)]
    decide
  have degreeF : finrank ℚ F = 2 := by
    have h := finrank_mul_finrank ℚ F E
    rw [IntermediateField.finrank_fixedField_eq_card, hg,
      IsCyclotomicExtension.Rat.finrank (k := 13) E, show Nat.totient 13 = 12 by decide] at h
    omega
  have : IsTotallyReal F := by
    apply (isTotallyReal_iff_le_maximalRealSubfield (E := F.toSubfield)).2
    intro x hx
    rw [← IsCMField.complexConj_eq_self_iff]
    let c := (IsCMField.complexConj E).restrictScalars ℚ
    have hc : c ^ 2 = 1 := AlgEquiv.ext (IsCMField.complexConj_apply_apply E)
    have key : ∀ v : (ZMod 13)ˣ, v ^ 6 = 1 → ∃ k : Fin 6, u ^ k.val = v := by decide
    obtain ⟨k, hk⟩ := key (e c) (by
      rw [← map_pow, pow_mul c 2 3, hc, one_pow, map_one])
    have hm : c ∈ G := ⟨k.val, e.injective (by simp [hk])⟩
    exact (IntermediateField.mem_fixedField_iff G x).mp hx c hm
  let : Module (PadicInt 3) (ZMod 3) := PadicInt.toZMod.toModule
  let : TopologicalSpace (ZMod 3) := ⊥
  have : DiscreteTopology (ZMod 3) := ⟨rfl⟩
  let i : E →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let L := i.fieldRange
  let j : E ≃ₐ[F] L := i.equivFieldRange
  have : FiniteDimensional F L := Module.Finite.equiv j.toLinearEquiv
  have : IsGalois F L := IsGalois.of_algEquiv j
  let a := j.autCongr.symm.trans (IntermediateField.subgroupEquivAlgEquiv G).symm
  have : IsCyclic (L ≃ₐ[F] L) := a.isCyclic.2 inferInstance
  have h3 : 3 ∣ Nat.card (L ≃ₐ[F] L) := by
    rw [Nat.card_congr a.toEquiv, hg]; decide
  let b : (L ≃ₐ[F] L) →* Multiplicative (ZMod 3) :=
    (ZMod.castHom h3 (ZMod 3)).toAddMonoidHom.toMultiplicative.comp
      (zmodCyclicMulEquiv ‹_›).symm.toMonoidHom
  let J : Ideal (𝓞 F) := Ideal.span {3}
  have hJ : J ≠ ⊥ := by simp [J]
  have hJ' : J ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro h
    exact (by decide : ¬ IsUnit (3 : ℤ)) ((isUnit_map_iff (algebraMap ℤ (𝓞 F)) 3).1 (by simpa using h))
  obtain ⟨P, hP, hJP⟩ := J.exists_le_maximal hJ'
  let D : SRamifiedData F 3 (ZMod 3) :=
    { hpodd := by decide
      totallyReal := fun σ =>
        let h := IsTotallyReal.complexEmbedding_isReal σ
        ⟨h.embedding, fun x => (h.coe_embedding_apply x).symm⟩
      evenDegree := by rw [degreeF]; decide
      level := 1
      primeAbove := P
      primeAbove_prime := hP.isPrime
      primeAbove_above := Ideal.dvd_iff_le.mpr hJP
      S := (UniqueFactorizationMonoid.normalizedFactors J).toFinset
      S_prime_dvd := fun Q hQ => by
        rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hJ] at hQ
        rw [mul_one]
        exact ⟨hQ.1, Ideal.dvd_iff_le.mpr hQ.2⟩
      S_maximal := fun Q hQ h => by
        rw [mul_one] at h
        rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hJ]
        exact ⟨hQ, Ideal.dvd_iff_le.mp h⟩
      toXS := b.comp (AlgEquiv.restrictNormalHom L)
      toXS_surjective := ((ZMod.castHom_surjective h3).comp (zmodCyclicMulEquiv ‹_›).symm.surjective).comp
        (AlgEquiv.restrictNormalHom_surjective (K₁ := L) (SeparableClosure F))
      toXS_continuous := (continuous_of_discreteTopology (f := b)).comp
        (InfiniteGalois.restrictNormalHom_continuous L)
      rho := 1
      rho_continuous := continuous_const
      det_through_XS := ⟨1, by simp⟩ }
  obtain ⟨f, hf⟩ := claim 3 D
  have hmem : (1 : ZMod 3) ∈ torsionSubmodule 3 D :=
    Submodule.mem_iSup_of_mem 1 (by
      change PadicInt.toZMod ((3 : PadicInt 3) ^ 1) * 1 = 0
      rw [pow_one, map_ofNat]; rfl)
  have : Subsingleton (Additive (MonoidHom.range D.rho)) :=
    ⟨by rintro ⟨_, _, rfl⟩ ⟨_, _, rfl⟩; rfl⟩
  exact one_ne_zero (congrArg Subtype.val (hf (Subsingleton.elim (f ⟨1, hmem⟩) (f 0))))
