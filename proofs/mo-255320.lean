import OMAStatements.S_mo_255320

open OMA.S_mo_255320
open CategoryTheory AlgebraicGeometry NumberField Horizontal

namespace HorizontalProof

variable {X : Scheme.{0}} {U : X.Opens} {L : Type} [Field L] [NumberField L]

private lemma value_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : Spec (.of R) ⟶ X) (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(X, U))
    (h' : ⊤ ≤ (Spec.map (CommRingCat.ofHom φ) ≫ P) ⁻¹ᵁ U) :
    value (Spec.map (CommRingCat.ofHom φ) ≫ P) h' s = φ (value P h s) := by
  let f := Spec.map (CommRingCat.ofHom φ)
  have eq : (f ≫ P).appLE U ⊤ h' = P.appLE U ⊤ h ≫ f.appTop :=
    (Scheme.Hom.appLE_comp_appLE f P U ⊤ ⊤ h le_rfl).symm.trans
      (congrArg (fun g => P.appLE U ⊤ h ≫ g) (f.appLE_eq_app (U := ⊤)))
  unfold value
  rw [eq, CommRingCat.comp_apply]
  exact congrArg (fun g : Γ(Spec (.of R), ⊤) ⟶ CommRingCat.of S => g (P.appLE U ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ))

private lemma finite_eq (v : FinitePlace L) (Q : Spec (.of (DVR v)) ⟶ X)
    (h : ⊤ ≤ (genericMap v ≫ Q) ⁻¹ᵁ U) (s : Γ(X, U)) :
    finiteFactor v Q h s = v (value (genericMap v ≫ Q) h s) := by
  unfold finiteFactor value
  rw [Scheme.Hom.comp_appLE, CommRingCat.comp_apply]

private lemma detects_zero (v : FinitePlace L) (Q : Spec (.of (DVR v)) ⟶ X)
    (h : ⊤ ≤ (genericMap v ≫ Q) ⁻¹ᵁ U) (s : Γ(X, U))
    (hc : Q (IsLocalRing.closedPoint (DVR v)) ∈ U) :
    finiteFactor v Q h s < 1 ↔ Q (IsLocalRing.closedPoint (DVR v)) ∉ X.basicOpen s := by
  have ht : ⊤ ≤ Q ⁻¹ᵁ U := (Scheme.preimage_eq_top_of_closedPoint_mem Q hc).ge
  rw [finite_eq]
  erw [value_map (algebraMap (DVR v) L) Q ht s h,
    ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_lt_one,
    WithZeroMulInt.toNNReal_lt_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  change v.maximalIdeal.valuation L (value Q ht s : DVR v) < 1 ↔ _
  rw [← Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  have he := Scheme.basicOpen_appLE Q ⊤ U ht s
  rw [basicOpen_eq_of_affine', inf_of_le_right le_top] at he
  change _ ↔ IsLocalRing.closedPoint (DVR v) ∉ Q ⁻¹ᵁ X.basicOpen s
  erw [← he]
  change ¬IsUnit (value Q ht s) ↔ ¬(value Q ht s ∉ IsLocalRing.maximalIdeal (DVR v))
  rw [not_not, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

private lemma extend_point {K : Type} [Field K] [NumberField K] (i : 𝓞 K →+* 𝓞 L)
    (π : X ⟶ Spec (.of (𝓞 K))) [hp : IsProper π] (P : Spec (.of L) ⟶ X)
    (hP : P ≫ π = Spec.map (CommRingCat.ofHom ((algebraMap (𝓞 L) L).comp i)))
    (v : FinitePlace L) :
    ∃ Q : Spec (.of (DVR v)) ⟶ X, genericMap v ≫ Q = P ∧ Q ≫ π = baseMap i v := by
  have hc : P ≫ π = genericMap v ≫ baseMap i v := by
    rw [hP, genericMap, baseMap, ← Spec.map_comp]
    rfl
  have hv : ValuativeCriterion π := by
    rw [IsProper.eq_valuativeCriterion] at hp
    exact hp.1.1.1
  obtain ⟨⟨Q, e, b⟩⟩ := (hv.existence { R := DVR v, K := L, i₁ := P, i₂ := baseMap i v, commSq := ⟨hc⟩ }).exists_lift
  exact ⟨Q, e, b⟩

end HorizontalProof

theorem OMA.solution : type_of% @OMA.S_mo_255320.main := by
  intro K L _ _ _ _ i X π _ P hP
  choose Q e b using HorizontalProof.extend_point i π P hP
  refine ⟨Q, b, e, ?_⟩
  intro U h s hs F
  have hf : F = fun v : FinitePlace L => v (value P h s) := by
    funext v
    dsimp only [F]
    rw [HorizontalProof.finite_eq]
    exact congrArg v (by generalize_proofs; simp only [e v])
  refine ⟨hf.symm ▸ FinitePlace.hasFiniteMulSupport hs, fun v =>
    HorizontalProof.detects_zero v (Q v) _ s, ?_⟩
  have hi (w : InfinitePlace L) : infinityFactor P h s w = w (value P h s) ^ w.mult := by
    unfold infinityFactor complexPoint
    erw [HorizontalProof.value_map w.embedding P h s, InfinitePlace.norm_embedding_eq]
  simp_rw [hi, hf]
  exact prod_abs_eq_one hs
