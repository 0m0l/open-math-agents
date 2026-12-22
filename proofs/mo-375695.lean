import OMAStatements.S_mo_375695

open OMA.S_mo_375695 AlgebraicGeometry CategoryTheory

namespace OMA.P_mo_375695

universe u

lemma isUnit_of_residue_ne_zero {R : Type u} [CommRing R] [IsLocalRing R]
    {a : R} (ha : IsLocalRing.residue R a ≠ 0) : IsUnit a := by
  by_contra h
  exact ha ((IsLocalRing.residue_eq_zero_iff a).mpr h)

lemma inv_mem_of_isUnit_val {K : Type u} [Field K] {V : ValuationSubring K}
    {a : K} (ha : a ∈ V) (hu : IsUnit (⟨a, ha⟩ : V)) : a⁻¹ ∈ V := by
  obtain ⟨u, hu⟩ := hu
  have h1 : (u⁻¹ : Vˣ).1.1 * a = 1 := by
    have hmul : ((u⁻¹ : Vˣ) : V).1 * ((u : Vˣ) : V).1 = 1 :=
      congr_arg Subtype.val u.inv_mul
    simpa [hu] using hmul
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have heq : a⁻¹ = (u⁻¹ : Vˣ).1.1 := by
    calc a⁻¹ = 1 * a⁻¹ := (one_mul _).symm
      _ = ((u⁻¹ : Vˣ).1.1 * a) * a⁻¹ := by rw [h1]
      _ = (u⁻¹ : Vˣ).1.1 := by rw [mul_assoc, mul_inv_cancel₀ ha0, mul_one]
  rw [heq]
  exact (u⁻¹ : Vˣ).1.2

lemma residue_inv_eq {K : Type u} [Field K] {V : ValuationSubring K}
    {a : K} (ha : a ∈ V) (ha_inv : a⁻¹ ∈ V) (ha0 : a ≠ 0) :
    IsLocalRing.residue V ⟨a⁻¹, ha_inv⟩ = (IsLocalRing.residue V ⟨a, ha⟩)⁻¹ := by
  have hmul : IsLocalRing.residue V ⟨a, ha⟩ * IsLocalRing.residue V ⟨a⁻¹, ha_inv⟩ = 1 := by
    rw [← map_mul]
    have h1 : (⟨a, ha⟩ : V) * ⟨a⁻¹, ha_inv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ ha0)
    rw [h1, map_one]
  have hr0 : IsLocalRing.residue V ⟨a, ha⟩ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  exact eq_inv_of_mul_eq_one_right hmul

noncomputable def pullbackValuationSubring {K : Type u} [Field K]
    (V : ValuationSubring K) (Tbar : ValuationSubring (IsLocalRing.ResidueField V)) :
    ValuationSubring K where
  carrier := { a : K | ∃ ha : a ∈ V, IsLocalRing.residue V ⟨a, ha⟩ ∈ Tbar }
  mul_mem' := by
    rintro a b ⟨ha, haT⟩ ⟨hb, hbT⟩
    refine ⟨mul_mem ha hb, ?_⟩
    have : (⟨a * b, mul_mem ha hb⟩ : V) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [this, map_mul]
    exact mul_mem haT hbT
  one_mem' := by
    refine ⟨V.one_mem, ?_⟩
    have : (⟨1, V.one_mem⟩ : V) = 1 := rfl
    rw [this, map_one]
    exact Tbar.one_mem
  add_mem' := by
    rintro a b ⟨ha, haT⟩ ⟨hb, hbT⟩
    refine ⟨add_mem ha hb, ?_⟩
    have : (⟨a + b, add_mem ha hb⟩ : V) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [this, map_add]
    exact add_mem haT hbT
  zero_mem' := by
    refine ⟨V.zero_mem, ?_⟩
    have : (⟨0, V.zero_mem⟩ : V) = 0 := rfl
    rw [this, map_zero]
    exact Tbar.zero_mem
  neg_mem' := by
    rintro a ⟨ha, haT⟩
    refine ⟨neg_mem ha, ?_⟩
    have : (⟨-a, neg_mem ha⟩ : V) = -⟨a, ha⟩ := rfl
    rw [this, map_neg]
    exact neg_mem haT
  mem_or_inv_mem' := by
    intro a
    by_cases ha : a ∈ V
    · rcases Tbar.mem_or_inv_mem (IsLocalRing.residue V ⟨a, ha⟩) with h | h
      · exact Or.inl ⟨ha, h⟩
      · by_cases h0 : IsLocalRing.residue V ⟨a, ha⟩ = 0
        · exact Or.inl ⟨ha, h0 ▸ Tbar.zero_mem⟩
        · have hu : IsUnit (⟨a, ha⟩ : V) := isUnit_of_residue_ne_zero h0
          have ha_inv : a⁻¹ ∈ V := inv_mem_of_isUnit_val ha hu
          have ha0 : a ≠ 0 := by
            intro hzero
            apply h0
            have : (⟨a, ha⟩ : V) = 0 := Subtype.ext hzero
            rw [this, map_zero]
          refine Or.inr ⟨ha_inv, ?_⟩
          rw [residue_inv_eq ha ha_inv ha0]
          exact h
    · have ha_inv : a⁻¹ ∈ V := (V.mem_or_inv_mem a).resolve_left ha
      have hnu : ¬ IsUnit (⟨a⁻¹, ha_inv⟩ : V) := by
        intro hu
        have hmem := inv_mem_of_isUnit_val ha_inv hu
        rw [inv_inv] at hmem
        exact ha hmem
      refine Or.inr ⟨ha_inv, ?_⟩
      rw [(IsLocalRing.residue_eq_zero_iff (⟨a⁻¹, ha_inv⟩ : V)).mpr hnu]
      exact Tbar.zero_mem

lemma isUnit_pullbackValuationSubring_iff {K : Type u} [Field K]
    (V : ValuationSubring K) (Tbar : ValuationSubring (IsLocalRing.ResidueField V))
    (a : pullbackValuationSubring V Tbar) :
    IsUnit a ↔ IsUnit (⟨IsLocalRing.residue V ⟨a.1, a.2.1⟩, a.2.2⟩ : Tbar) := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
    refine isUnit_iff_exists_inv.mpr ⟨⟨IsLocalRing.residue V ⟨b.1, b.2.1⟩, b.2.2⟩, ?_⟩
    apply Subtype.ext
    change IsLocalRing.residue V ⟨a.1, a.2.1⟩ * IsLocalRing.residue V ⟨b.1, b.2.1⟩ = 1
    rw [← map_mul]
    have hab1 : a.1 * b.1 = 1 := congr_arg Subtype.val hb
    have hab : (⟨a.1, a.2.1⟩ : V) * ⟨b.1, b.2.1⟩ = 1 := Subtype.ext hab1
    rw [hab, map_one]
  · intro h
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp h
    have hr0 : IsLocalRing.residue V ⟨a.1, a.2.1⟩ ≠ 0 := by
      intro h0
      have hmul : IsLocalRing.residue V ⟨a.1, a.2.1⟩ * u.1 = 1 := congr_arg Subtype.val hu
      rw [h0, zero_mul] at hmul
      exact zero_ne_one hmul
    have huV : IsUnit (⟨a.1, a.2.1⟩ : V) := isUnit_of_residue_ne_zero hr0
    have ha_inv : a.1⁻¹ ∈ V := inv_mem_of_isUnit_val a.2.1 huV
    have ha0 : a.1 ≠ 0 := by
      intro hzero
      apply hr0
      have : (⟨a.1, a.2.1⟩ : V) = 0 := Subtype.ext hzero
      rw [this, map_zero]
    have hinv_Tbar : IsLocalRing.residue V ⟨a.1⁻¹, ha_inv⟩ ∈ Tbar := by
      rw [residue_inv_eq a.2.1 ha_inv ha0]
      have hmul : IsLocalRing.residue V ⟨a.1, a.2.1⟩ * u.1 = 1 := congr_arg Subtype.val hu
      have heq : (IsLocalRing.residue V ⟨a.1, a.2.1⟩)⁻¹ = u.1 :=
        (eq_inv_of_mul_eq_one_right hmul).symm
      rw [heq]
      exact u.2
    refine isUnit_iff_exists_inv.mpr ⟨⟨a.1⁻¹, ⟨ha_inv, hinv_Tbar⟩⟩, ?_⟩
    apply Subtype.ext
    exact mul_inv_cancel₀ ha0

lemma exists_specializes_isCenter (X : Scheme.{u}) [IsIntegral X]
    (V : ValuationSubring X.functionField) (x : X)
    (h : ∀ a : X.presheaf.stalk x, stalkToFunctionField X x a ∈ V) :
    ∃ x' : X, x' ⤳ x ∧ IsCenter X V x' := by
  let φ : X.presheaf.stalk x ⟶ CommRingCat.of V :=
    CommRingCat.ofHom ((stalkToFunctionField X x).codRestrict V.toSubring h)
  let g : Spec (CommRingCat.of V) ⟶ X := Spec.map φ ≫ X.fromSpecStalk x
  let x' : X := g (IsLocalRing.closedPoint (CommRingCat.of V))
  refine ⟨x', ?_, ?_⟩
  · have hmem : x' ∈ Set.range (X.fromSpecStalk x) :=
      ⟨Spec.map φ (IsLocalRing.closedPoint (CommRingCat.of V)), rfl⟩
    rwa [Scheme.range_fromSpecStalk] at hmem
  · let ψ : X.presheaf.stalk x' ⟶ CommRingCat.of V := Scheme.stalkClosedPointTo g
    have hcomm : ψ ≫ CommRingCat.ofHom V.subtype =
        X.presheaf.stalkSpecializes (genericPoint_specializes x') := by
      apply Spec.map_injective
      rw [← cancel_mono (X.fromSpecStalk x')]
      rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
      dsimp only [g]
      rw [← Category.assoc, ← Spec.map_comp]
      have hφ : φ ≫ CommRingCat.ofHom V.subtype =
          X.presheaf.stalkSpecializes (genericPoint_specializes x) := by
        ext a
        rfl
      rw [hφ, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    have hmem' : ∀ a : X.presheaf.stalk x', stalkToFunctionField X x' a ∈ V := by
      intro a
      have ha : stalkToFunctionField X x' a = (ψ.hom a : X.functionField) := by
        have := congr_arg (fun f => f.hom a) hcomm
        exact this.symm
      rw [ha]
      exact (ψ.hom a).2
    refine ⟨hmem', ?_⟩
    have hcod : (stalkToFunctionField X x').codRestrict V.toSubring hmem' = ψ.hom := by
      ext a
      have := congr_arg (fun f => f.hom a) hcomm
      exact this.symm
    rw [hcod]
    exact Scheme.isLocalHom_stalkClosedPointTo g

end OMA.P_mo_375695

theorem OMA.solution : type_of% @OMA.S_mo_375695.main := by
  intro k _ X fX _ _ _ hX Z i _ _ R hR
  let ηZ : Z := genericPoint Z
  let y : X := i ηZ
  obtain ⟨V, hV_mem, hV_loc⟩ := IsLocalRing.exists_factor_valuationRing (stalkToFunctionField X y)
  have hV_center : IsCenter X V y := ⟨hV_mem, hV_loc⟩
  let φV : X.presheaf.stalk y →+* V := (stalkToFunctionField X y).codRestrict V.toSubring hV_mem
  have hsurj : Function.Surjective (i.stalkMap ηZ).hom := i.stalkMap_surjective ηZ
  have hker : RingHom.ker (i.stalkMap ηZ).hom ≤ RingHom.ker ((IsLocalRing.residue V).comp φV) := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    have hnu1 : ¬ IsUnit ((i.stalkMap ηZ).hom a) := by
      rw [ha]
      exact not_isUnit_zero
    have hnu2 : ¬ IsUnit a := fun hu => hnu1 (hu.map (i.stalkMap ηZ).hom)
    have hnu3 : ¬ IsUnit (φV a) := fun hu => hnu2 (hV_loc.map_nonunit a hu)
    exact (IsLocalRing.residue_eq_zero_iff (φV a)).mpr hnu3
  let ι : Z.functionField →+* IsLocalRing.ResidueField V :=
    (Ideal.Quotient.lift (RingHom.ker (i.stalkMap ηZ).hom) ((IsLocalRing.residue V).comp φV) hker).comp
      (RingHom.quotientKerEquivOfSurjective hsurj).symm.toRingHom
  have hι : ∀ a : X.presheaf.stalk y, ι ((i.stalkMap ηZ).hom a) = IsLocalRing.residue V (φV a) := by
    intro a
    change Ideal.Quotient.lift _ _ hker
      ((RingHom.quotientKerEquivOfSurjective hsurj).symm ((i.stalkMap ηZ).hom a)) = _
    have hsymm : (RingHom.quotientKerEquivOfSurjective hsurj).symm ((i.stalkMap ηZ).hom a) =
        Ideal.Quotient.mk (RingHom.ker (i.stalkMap ηZ).hom) a := by
      apply (RingHom.quotientKerEquivOfSurjective hsurj).injective
      simp
    rw [hsymm]
    rfl
  obtain ⟨Tbar, hTbar_mem, hTbar_loc⟩ :=
    IsLocalRing.exists_factor_valuationRing (ι.comp R.subtype)
  have hι_mem_Tbar : ∀ u : Z.functionField, ι u ∈ Tbar ↔ u ∈ R := by
    intro u
    constructor
    · intro huT
      by_contra huR
      have hu_inv : u⁻¹ ∈ R := (R.mem_or_inv_mem u).resolve_left huR
      have hu0 : u ≠ 0 := fun h0 => huR (h0 ▸ R.zero_mem)
      have hnuR : ¬ IsUnit (⟨u⁻¹, hu_inv⟩ : R) := by
        intro hu
        have hmem := OMA.P_mo_375695.inv_mem_of_isUnit_val hu_inv hu
        rw [inv_inv] at hmem
        exact huR hmem
      have huTbar : IsUnit (⟨ι u⁻¹, hTbar_mem ⟨u⁻¹, hu_inv⟩⟩ : Tbar) := by
        refine isUnit_iff_exists_inv.mpr ⟨⟨ι u, huT⟩, ?_⟩
        apply Subtype.ext
        change ι u⁻¹ * ι u = 1
        rw [← map_mul, inv_mul_cancel₀ hu0, map_one]
      exact hnuR (hTbar_loc.map_nonunit ⟨u⁻¹, hu_inv⟩ huTbar)
    · intro huR
      exact hTbar_mem ⟨u, huR⟩
  have hι_isUnit_Tbar : ∀ (u : R), IsUnit (⟨ι u.1, hTbar_mem u⟩ : Tbar) ↔ IsUnit u := by
    intro u
    constructor
    · exact hTbar_loc.map_nonunit u
    · exact fun hu => hu.map ((ι.comp R.subtype).codRestrict Tbar.toSubring hTbar_mem)
  let T : ValuationSubring X.functionField := OMA.P_mo_375695.pullbackValuationSubring V Tbar
  have hV_over : OverField X fX V := by
    intro c
    letI : Nonempty (⊤ : X.Opens) := ⟨⟨y, trivial⟩⟩
    let sX := (fX.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)
    let a : X.presheaf.stalk y := (X.presheaf.germ ⊤ y trivial).hom sX
    have heq : (X.germToFunctionField ⊤).hom sX = stalkToFunctionField X y a := by
      have h := TopCat.Presheaf.germ_stalkSpecializes X.presheaf (U := ⊤)
        trivial (genericPoint_specializes y)
      exact (congr_arg (fun f => f.hom sX) h).symm
    rw [heq]
    exact hV_mem a
  have hT_over : OverField X fX T := by
    intro c
    letI : Nonempty (⊤ : X.Opens) := ⟨⟨y, trivial⟩⟩
    let sX := (fX.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)
    let a : X.presheaf.stalk y := (X.presheaf.germ ⊤ y trivial).hom sX
    have heq : (X.germToFunctionField ⊤).hom sX = stalkToFunctionField X y a := by
      have h := TopCat.Presheaf.germ_stalkSpecializes X.presheaf (U := ⊤)
        trivial (genericPoint_specializes y)
      exact (congr_arg (fun f => f.hom sX) h).symm
    rw [heq]
    refine ⟨hV_mem a, ?_⟩
    change IsLocalRing.residue V (φV a) ∈ Tbar
    rw [← hι a, hι_mem_Tbar]
    letI : Nonempty (⊤ : Z.Opens) := ⟨⟨ηZ, trivial⟩⟩
    have hgerms : (i.stalkMap ηZ).hom a =
        (Z.germToFunctionField ⊤).hom (((i ≫ fX).app ⊤).hom
          ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) := by
      have hg := Scheme.Hom.germ_stalkMap i ⊤ ηZ trivial
      have h1 := congr_arg (fun f => f.hom sX) hg
      rw [Scheme.Hom.comp_app]
      exact h1
    rw [hgerms]
    exact hR c
  have hkey_mem_V : ∀ (z : Z) (a : X.presheaf.stalk (i z)), stalkToFunctionField X (i z) a ∈ V := by
    intro z a
    have hsp : y ⤳ i z := (genericPoint_specializes z).map i.continuous
    let ay : X.presheaf.stalk y := (X.presheaf.stalkSpecializes hsp).hom a
    have hcomp : stalkToFunctionField X (i z) a = stalkToFunctionField X y ay := by
      have h := TopCat.Presheaf.stalkSpecializes_comp X.presheaf (genericPoint_specializes y) hsp
      exact (congr_arg (fun f => f.hom a) h).symm
    rw [hcomp]
    exact hV_mem ay
  have hkey_res : ∀ (z : Z) (a : X.presheaf.stalk (i z)),
      IsLocalRing.residue V ⟨stalkToFunctionField X (i z) a, hkey_mem_V z a⟩ =
        ι (stalkToFunctionField Z z ((i.stalkMap z).hom a)) := by
    intro z a
    have hsp : y ⤳ i z := (genericPoint_specializes z).map i.continuous
    let ay : X.presheaf.stalk y := (X.presheaf.stalkSpecializes hsp).hom a
    have hcomp : (⟨stalkToFunctionField X (i z) a, hkey_mem_V z a⟩ : V) = φV ay := by
      apply Subtype.ext
      have h := TopCat.Presheaf.stalkSpecializes_comp X.presheaf (genericPoint_specializes y) hsp
      exact (congr_arg (fun f => f.hom a) h).symm
    rw [hcomp, ← hι ay]
    congr 1
    exact Scheme.Hom.stalkSpecializes_stalkMap_apply i ηZ z (genericPoint_specializes z) a
  have hcenter_iff : ∀ z : Z, IsCenter Z R z ↔ IsCenter X T (i z) := by
    intro z
    constructor
    · rintro ⟨hz_mem, hz_loc⟩
      have hx_mem : ∀ a : X.presheaf.stalk (i z), stalkToFunctionField X (i z) a ∈ T := by
        intro a
        refine ⟨hkey_mem_V z a, ?_⟩
        rw [hkey_res z a, hι_mem_Tbar]
        exact hz_mem ((i.stalkMap z).hom a)
      refine ⟨hx_mem, ⟨?_⟩⟩
      intro a hu
      have huTbar : IsUnit (⟨IsLocalRing.residue V ⟨stalkToFunctionField X (i z) a, hkey_mem_V z a⟩,
          (hx_mem a).2⟩ : Tbar) :=
        (OMA.P_mo_375695.isUnit_pullbackValuationSubring_iff V Tbar
          ⟨stalkToFunctionField X (i z) a, hx_mem a⟩).mp hu
      have huR : IsUnit (⟨stalkToFunctionField Z z ((i.stalkMap z).hom a),
          hz_mem ((i.stalkMap z).hom a)⟩ : R) := by
        apply (hι_isUnit_Tbar ⟨stalkToFunctionField Z z ((i.stalkMap z).hom a),
          hz_mem ((i.stalkMap z).hom a)⟩).mp
        convert huTbar using 1
        apply Subtype.ext
        exact (hkey_res z a).symm
      have huz : IsUnit ((i.stalkMap z).hom a) := hz_loc.map_nonunit ((i.stalkMap z).hom a) huR
      exact IsLocalHom.map_nonunit a huz
    · rintro ⟨hx_mem, hx_loc⟩
      have hz_mem : ∀ b : Z.presheaf.stalk z, stalkToFunctionField Z z b ∈ R := by
        intro b
        obtain ⟨a, rfl⟩ := i.stalkMap_surjective z b
        rw [← hι_mem_Tbar, ← hkey_res z a]
        exact (hx_mem a).2
      refine ⟨hz_mem, ⟨?_⟩⟩
      intro b hu
      obtain ⟨a, rfl⟩ := i.stalkMap_surjective z b
      have huTbar : IsUnit (⟨IsLocalRing.residue V ⟨stalkToFunctionField X (i z) a, hkey_mem_V z a⟩,
          (hx_mem a).2⟩ : Tbar) := by
        have h1 := (hι_isUnit_Tbar ⟨stalkToFunctionField Z z ((i.stalkMap z).hom a),
          hz_mem ((i.stalkMap z).hom a)⟩).mpr hu
        convert h1 using 1
        apply Subtype.ext
        exact hkey_res z a
      have huT : IsUnit (⟨stalkToFunctionField X (i z) a, hx_mem a⟩ : T) :=
        (OMA.P_mo_375695.isUnit_pullbackValuationSubring_iff V Tbar
          ⟨stalkToFunctionField X (i z) a, hx_mem a⟩).mpr huTbar
      have hua : IsUnit a := hx_loc.map_nonunit a huT
      exact hua.map (i.stalkMap z).hom
  obtain ⟨x, hx_center, hx_uniq⟩ := hX T hT_over
  obtain ⟨x', hx'_spec, hx'_center⟩ :=
    OMA.P_mo_375695.exists_specializes_isCenter X V x (fun a => (hx_center.1 a).1)
  obtain ⟨xV, _, hxV_uniq⟩ := hX V hV_over
  have hx'y : x' = y := (hxV_uniq x' hx'_center).trans (hxV_uniq y hV_center).symm
  have hyx : y ⤳ x := hx'y ▸ hx'_spec
  have hx_range : x ∈ Set.range i :=
    hyx.mem_closed i.isClosedEmbedding.isClosed_range ⟨ηZ, rfl⟩
  obtain ⟨z, rfl⟩ := hx_range
  refine ⟨z, (hcenter_iff z).mpr hx_center, ?_⟩
  intro z' hz'
  exact i.isClosedEmbedding.injective (hx_uniq (i z') ((hcenter_iff z').mp hz'))
