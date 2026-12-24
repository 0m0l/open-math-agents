import OMAStatements.S_mo_375313

open OMA.S_mo_375313
open groupCohomology

namespace OMA.P_mo_375313

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma invariantDelta_surjective [FiniteDimensional k K] :
    Function.Surjective (invariantDelta k K) := by
  intro f
  have hf : IsMulCocycle₁ (f : (K ≃ₐ[k] K) → Kˣ) := f.property.1
  obtain ⟨x, hx⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units _ hf
  have heq : delta k K x = (f : (K ≃ₐ[k] K) → Kˣ) := funext hx
  have hinv : x ∈ invariantGenerators k K := by
    change delta k K x ∈ unitCocycles k K
    rw [heq]
    exact f.property
  exact ⟨⟨x, hinv⟩, Subtype.ext heq⟩

lemma invariantDelta_ker [FiniteDimensional k K] [IsGalois k K] :
    (invariantDelta k K).ker = baseGenerators k K := by
  ext x
  change invariantDelta k K x = 1 ↔
    ∃ a : kˣ, Units.map (algebraMap k K).toMonoidHom a = (x : Kˣ)
  constructor
  · intro hx
    have hfun : delta k K (x : Kˣ) = 1 := congrArg Subtype.val hx
    have hfixed (σ : K ≃ₐ[k] K) : σ ((x : Kˣ) : K) = ((x : Kˣ) : K) := by
      have hσ : (σ • (x : Kˣ)) / (x : Kˣ) = 1 := congrFun hfun σ
      exact congrArg Units.val (div_eq_one.mp hσ)
    obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).2 hfixed
    have ha0 : a ≠ 0 := by
      intro h
      rw [h, map_zero] at ha
      exact Units.ne_zero (x : Kˣ) ha.symm
    exact ⟨Units.mk0 a ha0, Units.ext ha⟩
  · rintro ⟨a, ha⟩
    apply Subtype.ext
    funext σ
    change (σ • (x : Kˣ)) / (x : Kˣ) = 1
    apply div_eq_one.mpr
    rw [← ha]
    exact Units.ext (σ.commutes (a : k))

lemma relativePrincipalEquiv [FiniteDimensional k K] [IsGalois k K] :
    Nonempty (unitH1 k K ≃* relativePrincipal k K) := by
  let q := QuotientGroup.mk' ((integralGenerators k K).map (invariantDelta k K))
  have hsurj : Function.Surjective (q.comp (invariantDelta k K)) :=
    (QuotientGroup.mk'_surjective _).comp invariantDelta_surjective
  have hker : (q.comp (invariantDelta k K)).ker =
      integralGenerators k K ⊔ baseGenerators k K := by
    dsimp only [q]
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', Subgroup.comap_map_eq,
      invariantDelta_ker]
  exact ⟨((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hsurj)).symm⟩

end OMA.P_mo_375313

theorem OMA.solution : type_of% @OMA.S_mo_375313.main := by
  intro k K _ _ _ _ _ _
  exact OMA.P_mo_375313.relativePrincipalEquiv

