import OMAStatements.S_mo_286954

/-!
# Ringed-space morphisms on the closed points of algebraic schemes

For finite-type schemes over an algebraically closed field `k`, the stalk at every
closed point has residue field `k` via Zariski's lemma. Any `k`-linear ringed-space
morphism between the closed-point subspaces must therefore induce local
homomorphisms on all stalks.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.P_mo_286954

lemma spec_preimage_eq {A B : CommRingCat.{u}} (f : Spec A ⟶ Spec B) :
    Spec.preimage f =
      (Scheme.ΓSpecIso B).inv ≫ f.appTop ≫ (Scheme.ΓSpecIso A).hom := by
  have h : Spec.preimage f ≫ (Scheme.ΓSpecIso A).inv =
      (Scheme.ΓSpecIso B).inv ≫ (Spec.map (Spec.preimage f)).appTop :=
    Scheme.SpecΓIdentity.inv.naturality (Spec.preimage f)
  rw [Spec.map_preimage] at h
  rw [← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

lemma preimage_fromSpecStalk_comp_eq {k : Type u} [Field k] {S : Scheme.{u}}
    (base : S ⟶ Spec (CommRingCat.of k)) (U : S.Opens) (s : S) (hs : s ∈ U)
    (hU_le : U ≤ base ⁻¹ᵁ ⊤) :
    Spec.preimage (S.fromSpecStalk s ≫ base) =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        base.appLE ⊤ U hU_le ≫ S.presheaf.germ U s hs := by
  rw [spec_preimage_eq]
  have hs_top : s ∈ base ⁻¹ᵁ ⊤ := hU_le hs
  have h1 := Scheme.fromSpecStalk_app (X := S) (U := base ⁻¹ᵁ ⊤) hs_top
  have happTop : (S.fromSpecStalk s ≫ base).appTop =
      base.app ⊤ ≫ (S.fromSpecStalk s).app (base ⁻¹ᵁ ⊤) ≫
        (Spec (S.presheaf.stalk s)).presheaf.map
          (eqToHom (Scheme.Hom.preimage_top (S.fromSpecStalk s ≫ base)).symm).op := rfl
  rw [happTop, h1]
  have heq_pre : (S.fromSpecStalk s ≫ base) ⁻¹ᵁ ⊤ = ⊤ := Scheme.Hom.preimage_top _
  have htail : ∀ {W : (Spec (S.presheaf.stalk s)).Opens} (hW : W = ⊤) (hle : W ≤ ⊤),
      (Spec (S.presheaf.stalk s)).presheaf.map (homOfLE hle).op ≫
        (Spec (S.presheaf.stalk s)).presheaf.map (eqToHom hW.symm).op = 𝟙 _ := by
    intro W hW hle
    subst hW
    simp
  have hg : base.app ⊤ ≫ S.presheaf.germ (base ⁻¹ᵁ ⊤) s hs_top =
      base.appLE ⊤ U hU_le ≫ S.presheaf.germ U s hs := by
    change base.app ⊤ ≫ S.presheaf.germ (base ⁻¹ᵁ ⊤) s hs_top =
      (base.app ⊤ ≫ S.presheaf.map (homOfLE hU_le).op) ≫ S.presheaf.germ U s hs
    rw [Category.assoc, TopCat.Presheaf.germ_res]
  calc
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (base.app ⊤ ≫
          (S.presheaf.germ (base ⁻¹ᵁ ⊤) s hs_top ≫
            (Scheme.ΓSpecIso (S.presheaf.stalk s)).inv ≫
              (Spec (S.presheaf.stalk s)).presheaf.map (homOfLE _).op) ≫
          (Spec (S.presheaf.stalk s)).presheaf.map (eqToHom heq_pre.symm).op) ≫
        (Scheme.ΓSpecIso (S.presheaf.stalk s)).hom
        = (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
            (base.app ⊤ ≫ S.presheaf.germ (base ⁻¹ᵁ ⊤) s hs_top) ≫
            ((Scheme.ΓSpecIso (S.presheaf.stalk s)).inv ≫
              ((Spec (S.presheaf.stalk s)).presheaf.map (homOfLE _).op ≫
                (Spec (S.presheaf.stalk s)).presheaf.map (eqToHom heq_pre.symm).op) ≫
              (Scheme.ΓSpecIso (S.presheaf.stalk s)).hom) := by
          simp only [Category.assoc]
    _ = (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
          (base.appLE ⊤ U hU_le ≫ S.presheaf.germ U s hs) ≫
          ((Scheme.ΓSpecIso (S.presheaf.stalk s)).inv ≫
            𝟙 _ ≫ (Scheme.ΓSpecIso (S.presheaf.stalk s)).hom) := by
          rw [hg, htail heq_pre le_top]
    _ = (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
          base.appLE ⊤ U hU_le ≫ S.presheaf.germ U s hs := by
          simp only [Category.id_comp, Iso.inv_hom_id, Category.comp_id]

lemma germ_loc_surjective {R : Type u} [CommRing R] (P : Ideal R) [P.IsMaximal] :
    Function.Surjective
      ((IsLocalRing.residue (Localization.AtPrime P)).comp
        (algebraMap R (Localization.AtPrime P))) := by
  let _ : Field (R ⧸ P) := Ideal.Quotient.field P
  intro z
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨⟨r, s⟩, hxs⟩ := IsLocalization.mk'_surjective P.primeCompl x
  subst hxs
  have hs0 : Ideal.Quotient.mk P (s : R) ≠ 0 :=
    fun h => s.prop (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk P (s : R))⁻¹
  refine ⟨r * w, ?_⟩
  simp only [RingHom.comp_apply]
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  have htw : (1 : R) - (s : R) * w ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hw, mul_inv_cancel₀ hs0, sub_self]
  have hprod : algebraMap R (Localization.AtPrime P) (s : R) *
      (algebraMap R (Localization.AtPrime P) (r * w) - IsLocalization.mk' (Localization.AtPrime P) r s) =
      algebraMap R (Localization.AtPrime P) (-(r * (1 - (s : R) * w))) := by
    rw [mul_sub, IsLocalization.mk'_spec', ← map_mul, ← map_sub]
    congr 1; ring
  obtain ⟨u_loc, hu_loc_eq⟩ := IsLocalization.map_units (Localization.AtPrime P) s
  have hmem : algebraMap R (Localization.AtPrime P) (-(r * (1 - (s : R) * w))) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨v, hv⟩
    have hv_mul : algebraMap R (Localization.AtPrime P) (-(r * (1 - (s : R) * w))) *
        (↑v⁻¹ : Localization.AtPrime P) = 1 := by
      rw [← hv]; simp
    obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.mk'_surjective P.primeCompl (↑v⁻¹ : Localization.AtPrime P)
    dsimp only at hat
    have hmul1 : algebraMap R (Localization.AtPrime P) (-(r * (1 - (s : R) * w)) * a) =
        algebraMap R (Localization.AtPrime P) (t : R) := by
      rw [map_mul]
      calc
        algebraMap R (Localization.AtPrime P) (-(r * (1 - (s : R) * w))) *
            algebraMap R (Localization.AtPrime P) a
            = algebraMap R (Localization.AtPrime P) (-(r * (1 - (s : R) * w))) *
                (algebraMap R (Localization.AtPrime P) (t : R) * IsLocalization.mk' (Localization.AtPrime P) a t) := by
              rw [IsLocalization.mk'_spec']
        _ = (algebraMap R (Localization.AtPrime P) (-(r * (1 - (s : R) * w))) *
              (↑v⁻¹ : Localization.AtPrime P)) * algebraMap R (Localization.AtPrime P) (t : R) := by
              rw [hat]; ring
        _ = algebraMap R (Localization.AtPrime P) (t : R) := by rw [hv_mul, one_mul]
    rw [IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)] at hmul1
    obtain ⟨c, hc⟩ := hmul1
    have hct : (c : R) * (t : R) ∈ P := by
      rw [← hc]
      exact Ideal.mul_mem_left P _ (Ideal.mul_mem_right a P (neg_mem (Ideal.mul_mem_left P r htw)))
    rcases (inferInstance : P.IsPrime).mem_or_mem hct with hcP | htP
    · exact c.prop hcP
    · exact t.prop htP
  have hmul_sub : algebraMap R (Localization.AtPrime P) (r * w) -
      IsLocalization.mk' (Localization.AtPrime P) r s =
      (↑u_loc⁻¹ : Localization.AtPrime P) *
        algebraMap R (Localization.AtPrime P) (-(r * (1 - (s : R) * w))) := by
    rw [← hprod, ← hu_loc_eq]
    simp [← mul_assoc]
  rw [hmul_sub]
  exact Ideal.mul_mem_left _ _ hmem

noncomputable def specStalkIso (R : CommRingCat.{u}) (p : PrimeSpectrum ↑R) :
    Localization.AtPrime p.asIdeal ≃+* ↑((Spec R).presheaf.stalk p) :=
  letI : Algebra ↑R ↑((structurePresheafInCommRingCat ↑R).stalk p) :=
    StructureSheaf.stalkAlgebra ↑R p
  (StructureSheaf.stalkIso ↑R p).toRingEquiv

lemma germ_spec_eq_algebraMap (R : CommRingCat.{u}) (p : PrimeSpectrum ↑R) (r : ↑R) :
    ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ p trivial) r =
    specStalkIso R p (algebraMap ↑R (Localization.AtPrime p.asIdeal) r) := by
  let _ : Algebra ↑R ↑((structurePresheafInCommRingCat ↑R).stalk p) :=
    StructureSheaf.stalkAlgebra ↑R p
  have h1 : specStalkIso R p (algebraMap ↑R (Localization.AtPrime p.asIdeal) r) =
      (StructureSheaf.toStalk ↑R p) r := by
    dsimp only [specStalkIso]
    exact (StructureSheaf.stalkIso ↑R p).commutes' r
  have h2 : ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ p trivial) r =
      (StructureSheaf.toStalk ↑R p) r :=
    RingHom.congr_fun rfl r
  exact h2.trans h1.symm

noncomputable def ringEquivOfCatIso {A B : CommRingCat.{u}} (e : A ≅ B) : A ≃+* B where
  toFun := e.hom.hom
  invFun := e.inv.hom
  left_inv x := congrArg (fun f : A ⟶ A => f x) e.hom_inv_id
  right_inv y := congrArg (fun f : B ⟶ B => f y) e.inv_hom_id
  map_mul' := e.hom.hom.map_mul
  map_add' := e.hom.hom.map_add

lemma residue_surjective_of_finiteType_closedPoint
    {k : Type u} [Field k] [IsAlgClosed k]
    {S : Scheme.{u}} (base : S ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType base]
    (s : S) (hs : IsClosed ({s} : Set S)) :
    Function.Surjective
      ((IsLocalRing.residue (S.presheaf.stalk s)).comp
        (Spec.preimage (S.fromSpecStalk s ≫ base)).hom) := by
  obtain ⟨i, hs_range⟩ : ∃ i, s ∈ (S.affineCover.f i).opensRange :=
    ⟨S.affineCover.idx s, S.affineCover.covers s⟩
  let U := (S.affineCover.f i).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange (S.affineCover.f i)
  have hsU : s ∈ U := hs_range
  have hp : s ∈ Set.range hU.fromSpec.base := by
    rw [← Scheme.Hom.coe_opensRange, hU.opensRange_fromSpec]
    exact hsU
  obtain ⟨p, rfl⟩ := hp
  have hmax : (p : PrimeSpectrum ↑Γ(S, U)).asIdeal.IsMaximal := by
    let p' : PrimeSpectrum ↑Γ(S, U) := p
    rw [← @PrimeSpectrum.isClosed_singleton_iff_isMaximal ↑Γ(S, U) _ p']
    have hpre : hU.fromSpec.base ⁻¹' ({hU.fromSpec.base p} : Set S) = {p} := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hq => hU.fromSpec.isOpenEmbedding.injective hq,
        fun hq => hq ▸ rfl⟩
    change IsClosed ({p} : Set ↥(Spec Γ(S, U)))
    rw [← hpre]
    exact hs.preimage hU.fromSpec.continuous
  have hU_le : U ≤ base ⁻¹ᵁ ⊤ := by simp
  let φ_cat : CommRingCat.of k ⟶ Γ(S, U) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ base.appLE ⊤ U hU_le
  have hbase_ft : (base.appLE ⊤ U hU_le).hom.FiniteType :=
    base.finiteType_appLE (isAffineOpen_top _) hU hU_le
  have hiso_ft : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv).hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (ringEquivOfCatIso (Scheme.ΓSpecIso (CommRingCat.of k)).symm).surjective
  have hφ_ft : φ_cat.hom.FiniteType := hbase_ft.comp hiso_ft
  have h_germ_eq : S.presheaf.germ U (hU.fromSpec.base p) hsU ≫ hU.fromSpec.stalkMap p =
      (Scheme.ΓSpecIso Γ(S, U)).inv ≫
        (Spec Γ(S, U)).presheaf.germ ⊤ p trivial := by
    have hg := hU.fromSpec.germ_stalkMap U p hsU
    rw [hU.fromSpec_app_self] at hg
    have hpre_U : hU.fromSpec ⁻¹ᵁ U = ⊤ := by
      ext q
      simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
      change hU.fromSpec.base q ∈ U
      have hmem : hU.fromSpec.base q ∈ (hU.fromSpec).opensRange := ⟨q, rfl⟩
      rwa [hU.opensRange_fromSpec] at hmem
    have hg_tail : ∀ {W : (Spec Γ(S, U)).Opens} (hW : W = ⊤),
        (Spec Γ(S, U)).presheaf.map (eqToHom hW).op ≫
          (Spec Γ(S, U)).presheaf.germ W p (hW ▸ trivial) =
          (Spec Γ(S, U)).presheaf.germ ⊤ p trivial := by
      intro W hW
      subst hW
      simp
    rw [Category.assoc] at hg
    rw [hg, hg_tail hpre_U]
  have hgerm_surj : Function.Surjective
      ((IsLocalRing.residue (S.presheaf.stalk (hU.fromSpec.base p))).comp
        (S.presheaf.germ U (hU.fromSpec.base p) hsU).hom) := by
    let p' : PrimeSpectrum ↑Γ(S, U) := p
    let e₁ : S.presheaf.stalk (hU.fromSpec.base p) ≃+* (Spec Γ(S, U)).presheaf.stalk p' :=
      ringEquivOfCatIso (asIso (hU.fromSpec.stalkMap p))
    let e₂ : (Spec Γ(S, U)).presheaf.stalk p' ≃+* Localization.AtPrime p'.asIdeal :=
      (specStalkIso Γ(S, U) p').symm
    let e := e₁.trans e₂
    intro z
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨r, hr⟩ := germ_loc_surjective p'.asIdeal (IsLocalRing.residue _ (e a))
    refine ⟨r, ?_⟩
    simp only [RingHom.comp_apply] at hr ⊢
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    have hsub_loc : algebraMap ↑Γ(S, U) _ r - e a ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime p'.asIdeal) := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hr, sub_self]
    have he_img : e ((S.presheaf.germ U (hU.fromSpec.base p) hsU).hom r) =
        algebraMap ↑Γ(S, U) _ r := by
      have h_cat := congrArg (fun f : Γ(S, U) ⟶ (Spec Γ(S, U)).presheaf.stalk p' => f r) h_germ_eq
      change (specStalkIso Γ(S, U) p').symm
          ((hU.fromSpec.stalkMap p) ((S.presheaf.germ U (hU.fromSpec.base p) hsU).hom r)) = _
      change (hU.fromSpec.stalkMap p) ((S.presheaf.germ U (hU.fromSpec.base p) hsU).hom r) = _ at h_cat
      rw [h_cat, germ_spec_eq_algebraMap Γ(S, U) p' r]
      exact (specStalkIso Γ(S, U) p').symm_apply_apply _
    have he_sub : e ((S.presheaf.germ U (hU.fromSpec.base p) hsU).hom r - a) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime p'.asIdeal) := by
      rw [map_sub, he_img]
      exact hsub_loc
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at he_sub ⊢
    intro hu
    exact he_sub (hu.map e.toRingHom)
  let ψ := (IsLocalRing.residue (S.presheaf.stalk (hU.fromSpec.base p))).comp
    (Spec.preimage (S.fromSpecStalk (hU.fromSpec.base p) ≫ base)).hom
  have hψ_eq : ψ = ((IsLocalRing.residue (S.presheaf.stalk (hU.fromSpec.base p))).comp
      (S.presheaf.germ U (hU.fromSpec.base p) hsU).hom).comp φ_cat.hom := by
    ext c
    simp [ψ, preimage_fromSpecStalk_comp_eq base U (hU.fromSpec.base p) hsU hU_le, φ_cat]
  have hψ_ft : ψ.FiniteType := by
    rw [hψ_eq]
    exact (RingHom.FiniteType.of_surjective _ hgerm_surj).comp hφ_ft
  let _ : Algebra k (IsLocalRing.ResidueField (S.presheaf.stalk (hU.fromSpec.base p))) :=
    ψ.toAlgebra
  have _ : Algebra.FiniteType k
      (IsLocalRing.ResidueField (S.presheaf.stalk (hU.fromSpec.base p))) := hψ_ft
  have _ : Module.Finite k
      (IsLocalRing.ResidueField (S.presheaf.stalk (hU.fromSpec.base p))) :=
    finite_of_finite_type_of_isJacobsonRing k _
  have _ : Algebra.IsAlgebraic k
      (IsLocalRing.ResidueField (S.presheaf.stalk (hU.fromSpec.base p))) :=
    Algebra.IsAlgebraic.of_finite k _
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := IsLocalRing.ResidueField (S.presheaf.stalk (hU.fromSpec.base p)))).surjective

end OMA.P_mo_286954

theorem OMA.solution : type_of% @OMA.S_mo_286954.main := by
  intro k _ _ X Y MX MY f overK x
  constructor
  intro b hb
  by_contra hb_nonunit
  have hb_max : b ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk (f.hom.base x)) :=
    (IsLocalRing.mem_maximalIdeal _).mpr hb_nonunit
  have hs_closed : IsClosed ({MX.inclusion.base x} : Set MX.ambient) := by
    rw [← mem_closedPoints_iff, ← MX.image]
    exact Set.mem_range_self x
  have _ : LocallyOfFiniteType MX.base := MX.locallyFiniteType
  have _ : IsIso (MX.inclusion.stalkMap x) := MX.stalkIso x
  have hsurj := OMA.P_mo_286954.residue_surjective_of_finiteType_closedPoint
    MX.base (MX.inclusion.base x) hs_closed
  let eX := OMA.P_mo_286954.ringEquivOfCatIso (asIso (MX.inclusion.stalkMap x))
  let φ := (f.hom.stalkMap x).hom
  let αX := (MX.scalars x).hom
  let αY := (MY.scalars (f.hom.base x)).hom
  have hover : ∀ c : k, φ (αY c) = αX c :=
    fun c => congrArg (fun g : CommRingCat.of k ⟶ X.presheaf.stalk x => g c) (overK x)
  have h_eX_spec : ∀ c : k, αX c =
      eX ((Spec.preimage (MX.ambient.fromSpecStalk (MX.inclusion.base x) ≫ MX.base)).hom c) := by
    intro c
    simp [αX, OMA.S_mo_286954.ClosedModel.scalars, eX, OMA.P_mo_286954.ringEquivOfCatIso]
  obtain ⟨c, hc⟩ := hsurj (IsLocalRing.residue _ (eX.symm (φ b)))
  have hdiff_amb : eX.symm (φ b) -
      (Spec.preimage (MX.ambient.fromSpecStalk (MX.inclusion.base x) ≫ MX.base)).hom c ∈
      IsLocalRing.maximalIdeal (MX.ambient.presheaf.stalk (MX.inclusion.base x)) := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub]
    change _ - ((IsLocalRing.residue _).comp
      (Spec.preimage (MX.ambient.fromSpecStalk (MX.inclusion.base x) ≫ MX.base)).hom) c = 0
    rw [hc, sub_self]
  have hdiff_X : φ b - αX c ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    have hmap : eX (eX.symm (φ b) -
        (Spec.preimage (MX.ambient.fromSpecStalk (MX.inclusion.base x) ≫ MX.base)).hom c) =
        φ b - αX c := by
      rw [map_sub, eX.apply_symm_apply, h_eX_spec]
    rw [← hmap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hdiff_amb
    intro hu
    exact hdiff_amb (by
      have := hu.map eX.symm.toRingHom
      simpa using this)
  by_cases hc0 : c = 0
  · subst hc0
    simp only [map_zero, sub_zero] at hdiff_X
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hdiff_X
    exact hdiff_X hb
  · have huY : IsUnit (αY c) := (Ne.isUnit hc0).map αY
    have hbu : IsUnit (b - αY c) := by
      by_contra hbu_nonunit
      have hbu_max : b - αY c ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk (f.hom.base x)) :=
        (IsLocalRing.mem_maximalIdeal _).mpr hbu_nonunit
      have hu_max : αY c ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk (f.hom.base x)) := by
        have hsub : b - (b - αY c) = αY c := by ring
        rw [← hsub]
        exact Submodule.sub_mem _ hb_max hbu_max
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hu_max
      exact hu_max huY
    have hφbu : IsUnit (φ (b - αY c)) := hbu.map φ
    rw [map_sub, hover c] at hφbu
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hdiff_X
    exact hdiff_X hφbu
