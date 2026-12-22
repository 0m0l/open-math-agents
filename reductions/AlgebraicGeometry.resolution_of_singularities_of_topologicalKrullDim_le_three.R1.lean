import FormalConjectures.Wikipedia.ResolutionOfSingularities

-- Reduction AlgebraicGeometry.resolution_of_singularities_of_topologicalKrullDim_le_three.R1 of Resolution of singularities
-- Credit: @dataventurex
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Spreading out + split by dimension. Every integral separated scheme of finite type over a
-- perfect field k is the base change of a model over a small (Type 0) perfect subfield k0, and a
-- resolution of the model base-changes to one of X. So the problem reduces to schemes in the
-- smallest universe, split by dimension: points (smooth), curves (normalization), surfaces
-- (Lipman 1978), threefolds (Cossart-Piltant).


universe w v u

section Part0

/-! Universe lifting, step 2: sheaves of commutative rings on a space. -/


open CategoryTheory Limits TopologicalSpace Opposite

namespace OMAULift

variable (X : TopCat.{u})

lemma map_map (F : TopCat.Presheaf CommRingCat.{u} X) {A B C : Opens X} (f : B ⟶ A) (g : C ⟶ B)
    (h : C ⟶ A) (x : F.obj (op A)) : F.map g.op (F.map f.op x) = F.map h.op x := by
  rw [← ConcreteCategory.comp_apply, ← F.map_comp]
  rfl

variable {X} (F : TopCat.Presheaf CommRingCat.{u} X)

lemma restrict_eq (A B : Opens X) (h₁ h₂ : B ⟶ A) (s : F.obj (op A)) :
    F.map h₁.op s = F.map h₂.op s := by
  rw [Subsingleton.elim h₁ h₂]

section SpecLift

open AlgebraicGeometry

variable (R : CommRingCat.{u})

lemma isUnit_ulift_iff {A : Type u} [Semiring A] (w : ULift.{v} A) : IsUnit w ↔ IsUnit w.down :=
  ⟨fun h => h.map (ULift.ringEquiv : ULift.{v} A ≃+* A),
    fun h => h.map (ULift.ringEquiv : ULift.{v} A ≃+* A).symm⟩

end SpecLift


section HomLift

open AlgebraicGeometry

variable {X Y : LocallyRingedSpace.{u}}

lemma isLocalHom_of_square {A B C D : CommRingCat.{w}} (g : A ⟶ B) (φY : A ⟶ C)
    (φX : B ⟶ D) (L : C ⟶ D) (h : (g ≫ φX) = φY ≫ L) (hY : Function.Bijective φY)
    [IsLocalHom L.hom] : IsLocalHom g.hom := by
  constructor
  intro a ha
  have h1 : IsUnit (φX (g a)) := ha.map φX.hom
  have h2 : (φX (g a)) = L (φY a) := by
    rw [← ConcreteCategory.comp_apply, h, ConcreteCategory.comp_apply]
  rw [h2] at h1
  have h3 : IsUnit (φY a) := IsLocalHom.map_nonunit (f := L.hom) _ h1
  let e := RingEquiv.ofBijective φY.hom hY
  have : a = e.symm (φY a) := (e.symm_apply_apply a).symm
  rw [this]
  exact h3.map e.symm

end HomLift


section OpenImm

open AlgebraicGeometry Topology

variable {X Y : LocallyRingedSpace.{u}}

lemma isIso_of_square {A B C D : CommRingCat.{w}} (g : A ⟶ B) (φY : A ⟶ C)
    (φX : B ⟶ D) (L : C ⟶ D) (h : (g ≫ φX) = φY ≫ L) (hY : Function.Bijective φY)
    (hX : Function.Bijective φX) (hL : Function.Bijective L) : IsIso g := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have hc0 : Function.Bijective (g ≫ φX) := by rw [h]; exact (hL.comp hY)
  have hc : Function.Bijective (φX ∘ g) := hc0
  constructor
  · exact hc.1.of_comp
  · intro b
    obtain ⟨a, ha⟩ := hc.2 (φX b)
    exact ⟨a, hX.1 ha⟩

end OpenImm


section SchemeLift

open AlgebraicGeometry Topology

lemma iso_inv_hom_base {A B : LocallyRingedSpace.{w}} (e : A ≅ B) (a : A) :
    e.inv.base (e.hom.base a) = a := by
  have := congrArg (fun f : A ⟶ A => f.base a) e.hom_inv_id
  simpa using this

end SchemeLift


section Functor

open AlgebraicGeometry

end Functor


section Properties

open AlgebraicGeometry

variable (X : Scheme.{u})

lemma homeo_isSpectralMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (h : A ≃ₜ B) :
    IsSpectralMap h :=
  ⟨h.continuous, fun _ _ hc => h.isCompact_preimage.mpr hc⟩

end Properties


section AffineOpens

open AlgebraicGeometry

variable {X : Scheme.{u}}

end AffineOpens


section RingHomProps

open AlgebraicGeometry

lemma appLE_congr_prop {X Y : Scheme.{u}} (f : X ⟶ Y) (Q : ∀ {A B : CommRingCat.{u}}, (A ⟶ B) → Prop)
    {U U' : Y.Opens} {V V' : X.Opens} (hU : U = U') (hV : V = V') (e : V ≤ f ⁻¹ᵁ U)
    (e' : V' ≤ f ⁻¹ᵁ U') (h : Q (f.appLE U V e)) : Q (f.appLE U' V' e') := by
  subst hU hV
  exact h

end RingHomProps

section Birational

open AlgebraicGeometry

/-- A universe-robust characterisation of `BirationalOver f (𝟙 X)`. -/
lemma birationalOver_id_iff {X Y : Scheme.{u}} (f : Y ⟶ X) :
    Scheme.BirationalOver f (𝟙 X) ↔ ∃ (W : Scheme.{u}) (g : W ⟶ Y),
      IsOpenImmersion g ∧ IsDominant g ∧ IsOpenImmersion (g ≫ f) ∧ IsDominant (g ≫ f) := by
  constructor
  · rintro ⟨φ, hφ⟩
    have h1 : (φ.source.ι ≫ f) = φ.iso.hom ≫ φ.target.ι := by
      have h := hφ
      simp only [Scheme.PartialIso.IsOver, Category.comp_id] at h
      exact h.symm
    refine ⟨φ.source.toScheme, φ.source.ι, inferInstance, ?_, ?_, ?_⟩
    · exact ⟨by simpa [DenseRange] using φ.dense_source⟩
    · rw [h1]; infer_instance
    · rw [h1]
      refine ⟨?_⟩
      have : DenseRange (φ.target.ι) := by simpa [DenseRange] using φ.dense_target
      have hs : Function.Surjective (φ.iso.hom) :=
        (Scheme.homeoOfIso φ.iso).surjective
      change DenseRange ((φ.target.ι : _ → _) ∘ (φ.iso.hom : _ → _))
      exact this.comp hs.denseRange (Scheme.Hom.continuous _)
  · rintro ⟨W, g, h1, h2, h3, h4⟩
    exact (g.birationalOver f (g ≫ f) rfl).symm.trans
      ((g ≫ f).birationalOver (𝟙 X) (g ≫ f) (Category.comp_id _))

end Birational

section QS

open AlgebraicGeometry

end QS

section Up

open AlgebraicGeometry

variable {X : Scheme.{u}}

lemma specializes_of_mem_range {Z : Scheme.{w}} {z : Z} {T : CommRingCat.{w}}
    (φ : Z.presheaf.stalk z ⟶ T) (p : Spec T) :
    (Spec.map φ ≫ Z.fromSpecStalk z) p ⤳ z := by
  have : (Spec.map φ ≫ Z.fromSpecStalk z) p ∈ Set.range (Z.fromSpecStalk z) :=
    ⟨(Spec.map φ) p, rfl⟩
  rw [Scheme.range_fromSpecStalk] at this
  exact this

lemma down_eq_specializes {Z : Scheme.{w}} {z y : Z} {T : CommRingCat.{w}} [IsLocalRing T]
    (A : Z.presheaf.stalk z ⟶ T) (B : Z.presheaf.stalk y ⟶ T) [IsLocalHom B.hom]
    (h : (Spec.map A ≫ Z.fromSpecStalk z) = Spec.map B ≫ Z.fromSpecStalk y) :
    ∃ hy : y ⤳ z, A = Z.presheaf.stalkSpecializes hy ≫ B := by
  have e := congrArg (fun g : Spec T ⟶ Z => g (IsLocalRing.closedPoint T)) h
  have e2 : (Spec.map B ≫ Z.fromSpecStalk y) (IsLocalRing.closedPoint T) = y := by
    show (Z.fromSpecStalk y) ((Spec.map B) (IsLocalRing.closedPoint T)) = y
    rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
  have hy : y ⤳ z := by
    have := specializes_of_mem_range A (IsLocalRing.closedPoint T)
    simp only at e
    rw [e, e2] at this
    exact this
  refine ⟨hy, ?_⟩
  rw [← Scheme.SpecMap_stalkSpecializes_fromSpecStalk hy, ← Category.assoc, ← Spec.map_comp] at h
  exact Spec.map_injective ((cancel_mono _).1 h)

end Up
section ValDescent

open Cardinal

lemma small_subfield_closure_range {K : Type (max u v)} [Field K] {W : Type u} (g : W → K) :
    Small.{u} (Subfield.closure (Set.range g)) := by
  have h1 := Subfield.cardinalMk_closure_le_max (Set.range g)
  have h2 : #(Set.range g) ≤ Cardinal.lift.{max u v} #W := by
    have := Cardinal.mk_range_le_lift (f := g)
    rwa [Cardinal.lift_id'] at this
  have h3 : #(Subfield.closure (Set.range g)) ≤ Cardinal.lift.{max u v} #(W ⊕ ULift.{u} ℕ) := by
    refine h1.trans (max_le ?_ ?_)
    · refine h2.trans ?_
      rw [Cardinal.mk_sum]
      simp
    · rw [Cardinal.mk_sum]
      simp
  have h4 : Cardinal.lift.{u} #(Subfield.closure (Set.range g)) ≤
      Cardinal.lift.{max u v} #(W ⊕ ULift.{u} ℕ) := by
    rw [Cardinal.lift_id']; exact h3
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.1 h4
  exact small_of_injective e.injective

variable {R K : Type (max u v)} [CommRing R] [IsDomain R] [ValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]

theorem exists_small_valuation (K0s : Subfield K) [Small.{u} K0s] :
    ∃ (R0 K0 : Type u) (_ : CommRing R0) (_ : IsDomain R0) (_ : ValuationRing R0) (_ : Field K0)
      (_ : Algebra R0 K0) (_ : IsFractionRing R0 K0) (ιR : R0 →+* R) (ιK : K0 →+* K),
      Function.Injective ιR ∧ Function.Injective ιK ∧ IsLocalHom ιR ∧
      ιK.comp (algebraMap R0 K0) = (algebraMap R K).comp ιR ∧
      Set.range ιK = K0s ∧
      (∀ r : R, algebraMap R K r ∈ K0s → r ∈ Set.range ιR) := by
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let R0s : Subring R := K0s.toSubring.comap (algebraMap R K)
  let algS : R0s →+* K0s :=
    ((algebraMap R K).comp R0s.subtype).codRestrict K0s.toSubring (fun r => r.2)
  have algS_inj : Function.Injective algS := by
    intro a b h
    apply Subtype.ext
    apply hinj
    exact congrArg Subtype.val h
  have : Small.{u} R0s := small_of_injective algS_inj
  let K0 : Type u := Shrink.{u} K0s
  let R0 : Type u := Shrink.{u} R0s
  letI iK : Field K0 := (equivShrink K0s).symm.field
  letI iR : CommRing R0 := (equivShrink R0s).symm.commRing
  let eK : K0 ≃+* K0s := (equivShrink K0s).symm.ringEquiv
  let eR : R0 ≃+* R0s := (equivShrink R0s).symm.ringEquiv
  let ιK : K0 →+* K := K0s.subtype.comp eK.toRingHom
  let ιR : R0 →+* R := R0s.subtype.comp eR.toRingHom
  let alg0 : R0 →+* K0 := eK.symm.toRingHom.comp (algS.comp eR.toRingHom)
  have ιK_inj : Function.Injective ιK := Subtype.val_injective.comp eK.injective
  have ιR_inj : Function.Injective ιR := Subtype.val_injective.comp eR.injective
  have hcomm : ιK.comp alg0 = (algebraMap R K).comp ιR := by
    ext a
    simp [ιK, alg0, ιR]
    rfl
  have hcomm' : ∀ a, ιK (alg0 a) = algebraMap R K (ιR a) := fun a => congrArg (· a) hcomm
  have hrangeK : Set.range ιK = K0s := by
    ext k
    constructor
    · rintro ⟨a, rfl⟩; exact (eK a).2
    · intro hk; exact ⟨eK.symm ⟨k, hk⟩, by simp [ιK]⟩
  have hrangeR : ∀ r : R, algebraMap R K r ∈ K0s → r ∈ Set.range ιR := by
    intro r hr
    exact ⟨eR.symm ⟨r, hr⟩, by simp [ιR]⟩
  have hmemK : ∀ a : R0, algebraMap R K (ιR a) ∈ K0s := fun a => (eR a).2
  letI : IsDomain R0 := ιR_inj.isDomain ιR
  letI : Algebra R0 K0 := alg0.toAlgebra
  have alg0_inj : Function.Injective alg0 := by
    intro a b h
    apply ιR_inj; apply hinj
    rw [← hcomm', ← hcomm', h]
  have hpre : PreValuationRing R0 := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨c, hc⟩ := PreValuationRing.cond (ιR a) (ιR b)
    rcases hc with hc | hc
    · by_cases ha : a = 0
      · refine ⟨0, Or.inl ?_⟩
        subst ha
        apply ιR_inj
        simpa using hc
      · have hc' : algebraMap R K c = algebraMap R K (ιR b) / algebraMap R K (ιR a) := by
          have hne : algebraMap R K (ιR a) ≠ 0 := by
            intro h0; apply ha; apply ιR_inj; apply hinj; simpa using h0
          rw [eq_div_iff hne, ← map_mul, mul_comm, hc]
        obtain ⟨c0, rfl⟩ := hrangeR c (by rw [hc']; exact div_mem (hmemK b) (hmemK a))
        exact ⟨c0, Or.inl (ιR_inj (by simpa using hc))⟩
    · by_cases hb : b = 0
      · refine ⟨0, Or.inr ?_⟩
        subst hb
        apply ιR_inj
        simpa using hc
      · have hc' : algebraMap R K c = algebraMap R K (ιR a) / algebraMap R K (ιR b) := by
          have hne : algebraMap R K (ιR b) ≠ 0 := by
            intro h0; apply hb; apply ιR_inj; apply hinj; simpa using h0
          rw [eq_div_iff hne, ← map_mul, mul_comm, hc]
        obtain ⟨c0, rfl⟩ := hrangeR c (by rw [hc']; exact div_mem (hmemK a) (hmemK b))
        exact ⟨c0, Or.inr (ιR_inj (by simpa using hc))⟩
  have hval : ValuationRing R0 := ValuationRing.mk
  have hfrac : IsFractionRing R0 K0 := by
    have : FaithfulSMul R0 K0 := (faithfulSMul_iff_algebraMap_injective R0 K0).2 alg0_inj
    refine IsFractionRing.of_field R0 K0 fun z => ?_
    have hz : ιK z ∈ K0s := by
      show ιK z ∈ (K0s : Set K)
      rw [← hrangeK]; exact ⟨z, rfl⟩
    rcases ValuationRing.isInteger_or_isInteger R (ιK z) with ⟨r, hr⟩ | ⟨r, hr⟩
    · obtain ⟨r0, rfl⟩ := hrangeR r (by rw [hr]; exact hz)
      refine ⟨r0, 1, ιK_inj ?_⟩
      change ιK z = ιK (alg0 r0 / alg0 1)
      rw [map_one, div_one, hcomm', hr]
    · obtain ⟨r0, rfl⟩ := hrangeR r (by rw [hr]; exact inv_mem hz)
      refine ⟨1, r0, ιK_inj ?_⟩
      change ιK z = ιK (alg0 1 / alg0 r0)
      rw [map_one, one_div, map_inv₀, hcomm', hr, inv_inv]
  have hloc : IsLocalHom ιR := by
    refine ⟨fun a ha => ?_⟩
    obtain ⟨u', hu⟩ := ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hu
    have hinvK : algebraMap R K (↑u'⁻¹ : R) ∈ K0s := by
      have : algebraMap R K (↑u'⁻¹ : R) = (algebraMap R K (ιR a))⁻¹ := by
        rw [← hu]
        exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
      rw [this]; exact inv_mem (hmemK a)
    obtain ⟨b, hb⟩ := hrangeR _ hinvK
    refine IsUnit.of_mul_eq_one b (ιR_inj ?_)
    rw [map_mul, hb, ← hu, Units.mul_inv, map_one]
  exact ⟨R0, K0, iR, inferInstance, hval, iK, inferInstance, hfrac, ιR, ιK, ιR_inj, ιK_inj, hloc,
    hcomm, hrangeK, hrangeR⟩

end ValDescent
section Existence

open AlgebraicGeometry

lemma exists_factor {A B C : Type*} [Ring A] [Ring B] [Ring C] (ι : B →+* C)
    (hι : Function.Injective ι) (f : A →+* C) (h : ∀ a, f a ∈ Set.range ι) :
    ∃ g : A →+* B, ∀ a, ι (g a) = f a := by
  let e : B ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b hab => hι (congrArg Subtype.val hab), fun ⟨c, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
  refine ⟨e.symm.toRingHom.comp (f.codRestrict ι.range (fun a => h a)), fun a => ?_⟩
  have := congrArg Subtype.val (e.apply_symm_apply ((f.codRestrict ι.range (fun a => h a)) a))
  exact this

end Existence

section ExistenceMain

open AlgebraicGeometry

lemma isLocalHom_ringEquiv_toRingHom {A B : Type*} [Semiring A] [Semiring B] (e : A ≃+* B) :
    IsLocalHom e.toRingHom :=
  ⟨fun a h => by simpa using h.map e.symm.toRingHom⟩

lemma isLocalHom_of_factor {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (θ0 : A →+* B) (ι : B →+* C) (θ : D →+* C) (e : A ≃+* D) [IsLocalHom θ]
    (h : ∀ a, ι (θ0 a) = θ (e a)) : IsLocalHom θ0 := by
  have : IsLocalHom e.toRingHom := isLocalHom_ringEquiv_toRingHom e
  have : IsLocalHom (ι.comp θ0) := by
    have e1 : ι.comp θ0 = θ.comp e.toRingHom := RingHom.ext h
    rw [e1]
    exact RingHom.isLocalHom_comp _ _
  exact isLocalHom_of_comp θ0 ι

end ExistenceMain

section UniquenessMain

open AlgebraicGeometry

end UniquenessMain

section Proper

open AlgebraicGeometry

end Proper

section Resolution

open AlgebraicGeometry


end Resolution


section SpecNat

open AlgebraicGeometry

end SpecNat


section Reflect

open AlgebraicGeometry CategoryTheory Topology

end Reflect

section ReflectQS

open AlgebraicGeometry CategoryTheory

end ReflectQS

section ULiftVal

variable (R : Type u) [CommRing R] [IsDomain R] (K : Type u) [Field K] [Algebra R K]

end ULiftVal

section ReflectUniq

open AlgebraicGeometry CategoryTheory

end ReflectUniq

section ReflectMore

open AlgebraicGeometry CategoryTheory

end ReflectMore

end OMAULift

namespace OMAULift

open CategoryTheory AlgebraicGeometry Opposite

end OMAULift

end Part0

section Part1

/-! fpqc descent of separatedness, finite type and open immersions (Mathlib only). -/


open CategoryTheory Limits AlgebraicGeometry

namespace OMAFpqc

theorem isSeparated_of_pullback_snd {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [Surjective g] [Flat g] [QuasiCompact g] [IsSeparated (pullback.snd f g)] : IsSeparated f := by
  haveI : MorphismProperty.IsStableUnderBaseChange
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) :=
    @MorphismProperty.IsStableUnderBaseChange.inf _ _ _ _
      (@MorphismProperty.IsStableUnderBaseChange.inf _ _ _ _ inferInstance inferInstance) inferInstance
  haveI : MorphismProperty.RespectsIso (@UniversallyClosed : MorphismProperty Scheme.{u}) :=
    universallyClosed_respectsIso
  haveI : (MorphismProperty.diagonal @UniversallyClosed).DescendsAlong
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) :=
    MorphismProperty.instDescendsAlongDiagonalOfRespectsIsoOfIsStableUnderBaseChange _ _
  have hd : MorphismProperty.diagonal @UniversallyClosed f := by
    apply MorphismProperty.of_pullback_snd_of_descendsAlong
      (P := MorphismProperty.diagonal @UniversallyClosed)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (f := f) (g := g)
    · exact ⟨⟨‹_›, ‹_›⟩, ‹_›⟩
    · show UniversallyClosed (pullback.diagonal (pullback.snd f g))
      infer_instance
  have : UniversallyClosed (pullback.diagonal f) := hd
  exact ⟨IsClosedImmersion.of_isPreimmersion _
    ((pullback.diagonal f).isClosedMap.isClosed_range)⟩

theorem locallyOfFiniteType_of_pullback_snd {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [Surjective g] [Flat g] [QuasiCompact g] [LocallyOfFiniteType (pullback.snd f g)] :
    LocallyOfFiniteType f :=
  MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @LocallyOfFiniteType) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    ⟨⟨‹_›, ‹_›⟩, ‹_›⟩ ‹_›

theorem isOpenImmersion_of_isPullback {A X Y Z : Scheme.{u}} {fst : A ⟶ X} {snd : A ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g)
    [Surjective g] [Flat g] [QuasiCompact g] [IsOpenImmersion snd] : IsOpenImmersion f :=
  MorphismProperty.of_isPullback_of_descendsAlong
    (P := @IsOpenImmersion) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) h.flip
    ⟨⟨‹_›, ‹_›⟩, ‹_›⟩ ‹_›

end OMAFpqc


end Part1

section Part2

/-! Descent, step 2 piece: dimension does not go up along a surjective generalizing map. -/

open Topology TopologicalSpace Order

namespace OMADescent

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

lemma exists_closure_singleton_eq [QuasiSober Y] (Z : IrreducibleCloseds Y) :
    ∃ y : Y, closure ({y} : Set Y) = (Z : Set Y) := by
  refine ⟨Z.2.genericPoint, ?_⟩
  have := Z.2.isGenericPoint_genericPoint_closure
  rw [Z.3.closure_eq] at this
  exact this

theorem topologicalKrullDim_le_of_generalizingMap [QuasiSober Y] {f : X → Y}
    (hc : Continuous f) (hg : GeneralizingMap f) (hs : Function.Surjective f) :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by
  let ptClosure : X → IrreducibleCloseds X := fun x =>
    ⟨closure ({x} : Set X), isIrreducible_singleton.closure, isClosed_closure⟩
  have key : ∀ p : LTSeries (IrreducibleCloseds Y), ∃ q : LTSeries (IrreducibleCloseds X),
      q.length = p.length ∧ ∃ x : X, (q.last : Set X) = closure {x} ∧
        (p.last : Set Y) = closure {f x} := by
    intro p
    induction p using RelSeries.inductionOn' with
    | singleton Z =>
      obtain ⟨y, hy⟩ := exists_closure_singleton_eq Z
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨RelSeries.singleton _ (ptClosure x), rfl, x, rfl, hy.symm⟩
    | snoc p Z hZ ih =>
      obtain ⟨q, hlen, x, hqx, hpx⟩ := ih
      have hZ' : p.last < Z := hZ
      obtain ⟨η, hη⟩ := exists_closure_singleton_eq Z
      have h1 : η ⤳ f x := by
        rw [specializes_iff_mem_closure, hη]
        have : f x ∈ (p.last : Set Y) := by rw [hpx]; exact subset_closure rfl
        exact (show (p.last : Set Y) ⊆ Z from hZ'.le) this
      obtain ⟨x', hx', hfx'⟩ := hg h1
      have hlt : q.last < ptClosure x' := by
        refine lt_of_le_of_ne ?_ ?_
        · show (q.last : Set X) ⊆ closure {x'}
          rw [hqx]; exact (specializes_iff_closure_subset.1 hx')
        · intro h
          have h2 : closure ({x} : Set X) = closure {x'} := by
            rw [← hqx]; exact congrArg (fun W : IrreducibleCloseds X => (W : Set X)) h
          have h3 : x ⤳ x' := specializes_iff_closure_subset.2 h2.ge
          have h4 : f x ⤳ η := hfx' ▸ h3.map hc
          apply hZ'.ne
          apply IrreducibleCloseds.ext
          rw [hpx, ← hη]
          exact subset_antisymm (specializes_iff_closure_subset.1 h1)
            (specializes_iff_closure_subset.1 h4)
      refine ⟨q.snoc (ptClosure x') hlt, by simp [hlen], x', by simp [ptClosure], ?_⟩
      simp only [RelSeries.last_snoc]
      rw [hfx', hη]
  show (⨆ p : LTSeries (IrreducibleCloseds Y), (p.length : WithBot ℕ∞)) ≤ _
  refine iSup_le fun p => ?_
  obtain ⟨q, hlen, -⟩ := key p
  rw [← hlen]
  exact q.length_le_krullDim

open AlgebraicGeometry CategoryTheory Limits


lemma generalizingMap_Spec_map {R S : CommRingCat} (φ : R ⟶ S) (h : φ.hom.Flat) :
    GeneralizingMap (Spec.map φ) :=
  RingHom.Flat.generalizingMap_comap h

lemma generalizingMap_of_flat {X Y : Scheme} (f : X ⟶ Y) [Flat f] :
    topologically GeneralizingMap f := by
  apply IsZariskiLocalAtTarget.of_openCover Y.affineCover
  intro i
  apply IsZariskiLocalAtSource.of_openCover (pullback f (Y.affineCover.f i)).affineCover
  intro j
  let g := (pullback f (Y.affineCover.f i)).affineCover.f j ≫ Y.affineCover.pullbackHom f i
  have : Flat (Y.affineCover.pullbackHom f i) :=
    inferInstanceAs (Flat (pullback.snd f (Y.affineCover.f i)))
  have : Flat g := MorphismProperty.comp_mem (W := @Flat) _ _ inferInstance this
  obtain ⟨φ, hφ⟩ := Spec.map_surjective g
  have hflat : φ.hom.Flat := by
    rw [← HasRingHomProperty.Spec_iff (P := @Flat), hφ]; exact this
  have := generalizingMap_Spec_map φ hflat
  rw [hφ] at this
  exact this

lemma topologicalKrullDim_le_of_flat_surjective {X Y : Scheme} (f : X ⟶ Y) [Flat f]
    [Surjective f] : topologicalKrullDim Y ≤ topologicalKrullDim X :=
  topologicalKrullDim_le_of_generalizingMap f.continuous (generalizingMap_of_flat f)
    (Surjective.surj (f := f))


/-- Stalk maps of a flat morphism are injective (faithful flatness of local homs). -/
lemma stalkMap_injective_of_flat {X Y : Scheme} (f : X ⟶ Y) [Flat f] (x : X) :
    Function.Injective (f.stalkMap x) := by
  algebraize [(f.stalkMap x).hom]
  have : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap f x) (f.toLRSHom.prop x)
  exact ‹RingHom.FaithfullyFlat _›.injective

/-- The target of a flat surjective morphism from an integral scheme is integral. -/
theorem isIntegral_of_flat_surjective {X Y : Scheme} (f : X ⟶ Y) [Flat f] [Surjective f]
    [IsIntegral X] : IsIntegral Y := by
  haveI : IrreducibleSpace Y :=
    (Surjective.surj (f := f)).irreducibleSpace f.continuous
  haveI : IsReduced Y := by
    refine @isReduced_of_isReduced_stalk _ fun y => ?_
    obtain ⟨x, rfl⟩ := Surjective.surj (f := f) y
    exact isReduced_of_injective _ (stalkMap_injective_of_flat f x)
  exact isIntegral_of_irreducibleSpace_of_isReduced Y


section Birational

open Scheme

/-- A universe-robust characterisation of `BirationalOver f (𝟙 X)`. -/
lemma birationalOver_id_iff {X Y : Scheme.{u}} (f : Y ⟶ X) :
    Scheme.BirationalOver f (𝟙 X) ↔ ∃ (W : Scheme.{u}) (g : W ⟶ Y),
      IsOpenImmersion g ∧ IsDominant g ∧ IsOpenImmersion (g ≫ f) ∧ IsDominant (g ≫ f) := by
  constructor
  · rintro ⟨φ, hφ⟩
    have h1 : (φ.source.ι ≫ f) = φ.iso.hom ≫ φ.target.ι := by
      have h := hφ
      simp only [Scheme.PartialIso.IsOver, Category.comp_id] at h
      exact h.symm
    refine ⟨φ.source.toScheme, φ.source.ι, inferInstance, ?_, ?_, ?_⟩
    · exact ⟨by simpa [DenseRange] using φ.dense_source⟩
    · rw [h1]; infer_instance
    · rw [h1]
      refine ⟨?_⟩
      have : DenseRange (φ.target.ι) := by simpa [DenseRange] using φ.dense_target
      have hs : Function.Surjective (φ.iso.hom) :=
        (Scheme.homeoOfIso φ.iso).surjective
      change DenseRange ((φ.target.ι : _ → _) ∘ (φ.iso.hom : _ → _))
      exact this.comp hs.denseRange (Scheme.Hom.continuous _)
  · rintro ⟨W, g, h1, h2, h3, h4⟩
    exact (g.birationalOver f (g ≫ f) rfl).symm.trans
      ((g ≫ f).birationalOver (𝟙 X) (g ≫ f) (Category.comp_id _))


lemma dense_preimage_of_generalizingMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [QuasiSober B] [IrreducibleSpace B] {h : A → B} (hg : GeneralizingMap h) {U : Set B}
    (hU : IsOpen U) (hne : U.Nonempty) : Dense (h ⁻¹' U) := by
  intro x
  have hη : genericPoint B ∈ U := (genericPoint_spec B).mem_open_set_iff hU |>.2 (by
    simpa [Set.inter_comm] using hne)
  have h1 : genericPoint B ⤳ h x := (genericPoint_spec B).specializes (Set.mem_univ _)
  obtain ⟨x', hx', hfx'⟩ := hg h1
  have : x' ∈ h ⁻¹' U := by simpa [Set.mem_preimage, hfx'] using hη
  exact specializes_iff_mem_closure.1 hx' |> fun hm =>
    closure_mono (Set.singleton_subset_iff.2 this) hm

theorem birationalOver_pullback_snd {X0 Y0 X : Scheme} (f0 : Y0 ⟶ X0) (g : X ⟶ X0) [Flat g]
    [IrreducibleSpace X0] [IrreducibleSpace Y0] (hf : BirationalOver f0 (𝟙 X0)) :
    BirationalOver (pullback.snd f0 g) (𝟙 X) := by
  obtain ⟨W0, j, h1, h2, h3, h4⟩ := (birationalOver_id_iff f0).1 hf
  rw [birationalOver_id_iff]
  let g' := pullback.snd j (pullback.fst f0 g)
  have hgen : GeneralizingMap (pullback.fst f0 g) := generalizingMap_of_flat _
  have hgen' : GeneralizingMap g := generalizingMap_of_flat _
  have hcomp : (g' ≫ pullback.snd f0 g) =
      (pullbackRightPullbackFstIso f0 g j).hom ≫ pullback.snd (j ≫ f0) g :=
    (pullbackRightPullbackFstIso_hom_snd f0 g j).symm
  refine ⟨_, g', inferInstance, ⟨?_⟩, ?_, ⟨?_⟩⟩
  · rcases isEmpty_or_nonempty Y0 with hY | hY
    · intro p
      exact (hY.false ((pullback.fst f0 g) p)).elim
    · obtain ⟨w⟩ := (h2.denseRange (f := j)).nonempty
      have hd := dense_preimage_of_generalizingMap hgen j.isOpenEmbedding.isOpen_range ⟨j w, w, rfl⟩
      show Dense (Set.range g')
      rw [IsOpenImmersion.range_pullbackSnd]
      exact hd
  · rw [hcomp]; infer_instance
  · rcases isEmpty_or_nonempty X0 with hX | hX
    · intro p
      exact (hX.false (g p)).elim
    · obtain ⟨w⟩ := (h4.denseRange (f := j ≫ f0)).nonempty
      have hd := dense_preimage_of_generalizingMap hgen' (j ≫ f0).isOpenEmbedding.isOpen_range
        ⟨(j ≫ f0) w, w, rfl⟩
      have hr : Set.range ⇑(g' ≫ pullback.snd f0 g) = Set.range ⇑(pullback.snd (j ≫ f0) g) := by
        rw [hcomp]
        ext y
        constructor
        · rintro ⟨a, rfl⟩; exact ⟨_, (Scheme.Hom.comp_apply _ _ a).symm⟩
        · rintro ⟨b, rfl⟩
          refine ⟨(pullbackRightPullbackFstIso f0 g j).inv b, ?_⟩
          rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply (pullbackRightPullbackFstIso f0 g j).inv,
            Iso.inv_hom_id]
          rfl
      show Dense (Set.range _)
      rw [hr, IsOpenImmersion.range_pullbackSnd]
      exact hd

end Birational

end OMADescent

/-! Gap 2: a smooth algebra over a field is reduced.
Proof: base change to `K[X]` and use that smooth base change commutes with
integral closure (`TensorProduct.toIntegralClosure_bijective_of_smooth`):
a nilpotent `a` gives the integral element `a ⊗ X⁻¹`, which must come from
`K[X] ⊗ A`, forcing `a ∈ X • (K[X] ⊗ A)`, hence `a = 0` after `X ↦ 0`. -/

open Polynomial TensorProduct

namespace OMAGap2

variable (K A : Type*) [Field K] [CommRing A] [Algebra K A]

theorem isReduced_of_smooth [Algebra.Smooth K A] : IsReduced A := by
  refine ⟨fun a ha => ?_⟩
  let R := K[X]
  let S := R ⊗[K] A
  let B := FractionRing R
  have hsm : Algebra.Smooth R S := inferInstance
  -- the integral closure of `R` in `B` is trivial
  have hbot : integralClosure R B = ⊥ := IsIntegrallyClosed.integralClosure_eq_bot R B
  let τ : B := algebraMap R B X
  have hτ : τ ≠ 0 := by
    simp only [τ, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R B)]
    exact X_ne_zero
  let x : S ⊗[R] B := ((1 : R) ⊗ₜ[K] a : S) ⊗ₜ[R] τ⁻¹
  have hx : IsIntegral S x := by
    obtain ⟨n, hn⟩ := ha
    have hxn : x ^ n = 0 := by
      show (((1 : R) ⊗ₜ[K] a : S) ⊗ₜ[R] τ⁻¹) ^ n = 0
      rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, hn, tmul_zero,
        zero_tmul]
    exact ⟨X ^ n, monic_X_pow n, by simp [eval₂_X_pow, hxn]⟩
  obtain ⟨y, hy⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := S)
    (B := B)).2 ⟨x, hx⟩
  -- every element of `S ⊗ integralClosure` is of the form `s ⊗ 1`
  have hform : ∀ z : S ⊗[R] integralClosure R B, ∃ s : S, z = s ⊗ₜ 1 := by
    intro z
    induction z with
    | zero => exact ⟨0, by simp⟩
    | add z w hz hw =>
      obtain ⟨s, rfl⟩ := hz
      obtain ⟨t, rfl⟩ := hw
      exact ⟨s + t, by rw [add_tmul]⟩
    | tmul s b =>
      have hb : (b : B) ∈ (⊥ : Subalgebra R B) := hbot ▸ b.2
      obtain ⟨r, hr⟩ := Algebra.mem_bot.1 hb
      refine ⟨r • s, ?_⟩
      have : b = r • (1 : integralClosure R B) := by
        apply Subtype.ext
        simp [← hr, Algebra.smul_def]
      rw [this, tmul_smul, smul_tmul']
  obtain ⟨s, rfl⟩ := hform y
  have hxs : x = s ⊗ₜ[R] (1 : B) := by
    have := congrArg Subtype.val hy
    simpa [TensorProduct.toIntegralClosure] using this.symm
  -- multiply by `1 ⊗ τ`
  have key : ((1 : R) ⊗ₜ[K] a : S) ⊗ₜ[R] (1 : B) = ((X : R) • s) ⊗ₜ[R] (1 : B) := by
    have h1 : x * ((1 : S) ⊗ₜ[R] τ) = ((1 : R) ⊗ₜ[K] a : S) ⊗ₜ[R] (1 : B) := by
      simp only [x, Algebra.TensorProduct.tmul_mul_tmul, mul_one, inv_mul_cancel₀ hτ]
    have h2 : (s ⊗ₜ[R] (1 : B)) * ((1 : S) ⊗ₜ[R] τ) = ((X : R) • s) ⊗ₜ[R] (1 : B) := by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, τ]
      rw [Algebra.algebraMap_eq_smul_one]
      exact (smul_tmul _ _ _).symm
    rw [← h1, ← h2, hxs]
  -- injectivity of `S → S ⊗[R] B`
  have hinj : Function.Injective (fun s : S => s ⊗ₜ[R] (1 : B)) := by
    have hf : Function.Injective (Algebra.linearMap R B) := IsFractionRing.injective R B
    have := Module.Flat.lTensor_preserves_injective_linearMap (M := S) _ hf
    intro u v huv
    apply (TensorProduct.rid R S).symm.injective
    apply this
    simpa [Algebra.linearMap_apply] using huv
  have key2 : ((1 : R) ⊗ₜ[K] a : S) = (X : R) • s := hinj key
  -- evaluate at `X = 0`
  let φ : S →ₐ[K] A := Algebra.TensorProduct.lift (Polynomial.aeval (0 : A)) (AlgHom.id K A)
    (fun _ _ => Commute.all _ _)
  have hXs : (X : R) • s = ((X : R) ⊗ₜ[K] (1 : A)) * s := by
    exact (Algebra.smul_def (A := S) (X : R) s).trans rfl
  have := congrArg φ key2
  rw [hXs, map_mul] at this
  have e1 : φ ((1 : R) ⊗ₜ[K] a) = a := by
    erw [Algebra.TensorProduct.lift_tmul]; simp
  have e2 : φ ((X : R) ⊗ₜ[K] (1 : A)) = 0 := by
    erw [Algebra.TensorProduct.lift_tmul]; simp only [map_one, mul_one]; exact aeval_X (0 : A)
  rw [e1, e2, zero_mul] at this
  exact this

open AlgebraicGeometry CategoryTheory in
lemma isReduced_Spec_of_smooth {K : Type*} [Field K] (R : CommRingCat) (g : Spec R ⟶ Spec (.of K))
    [Smooth g] : IsReduced (Spec R) := by
  let φ := Spec.preimage g
  have hφ : Spec.map φ = g := Spec.map_preimage g
  have hs : φ.hom.Smooth := by
    rw [← HasRingHomProperty.Spec_iff (P := @Smooth), hφ]; infer_instance
  letI := φ.hom.toAlgebra
  have : Algebra.Smooth K R := hs
  have : _root_.IsReduced R := isReduced_of_smooth K R
  infer_instance

open AlgebraicGeometry CategoryTheory in
/-- **A scheme smooth over a field is reduced.** -/
theorem isReduced_of_smooth_field {K : Type*} [Field K] {X : Scheme} (f : X ⟶ Spec (.of K))
    [Smooth f] : IsReduced X := by
  suffices h : ∀ i, IsReduced (X.affineCover.X i) from
    AlgebraicGeometry.IsReduced.of_openCover (X := X) X.affineCover
  intro i
  have : Smooth (X.affineCover.f i ≫ f) := MorphismProperty.comp_mem (W := @Smooth) _ _
    inferInstance ‹_›
  exact @isReduced_Spec_of_smooth K _ _ (X.affineCover.f i ≫ f) this

end OMAGap2



namespace OMADescent

open AlgebraicGeometry CategoryTheory Limits


lemma irreducibleSpace_of_birationalOver {X Y : Scheme} (f : Y ⟶ X) [IrreducibleSpace X]
    (hf : Scheme.BirationalOver f (𝟙 X)) : IrreducibleSpace Y := by
  obtain ⟨W, g, h1, h2, h3, h4⟩ := (birationalOver_id_iff f).1 hf
  obtain ⟨w⟩ := (h4.denseRange (f := g ≫ f)).nonempty
  have : Nonempty W := ⟨w⟩
  have : IrreducibleSpace W := (g ≫ f).isOpenEmbedding.irreducibleSpace
  have hirr : IsIrreducible (Set.range g) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ W).image _ g.continuous.continuousOn
  have hcl := hirr.closure
  rw [h2.denseRange.closure_range] at hcl
  exact (irreducibleSpace_def Y).2 hcl

/-- **Base change of a resolution along `Spec K → S0` (flat, `K` a field).** -/
theorem hasRes_pullback {S0 X0 : Scheme} {K : Type*} [Field K] (sX0 : X0 ⟶ S0)
    (t : Spec (.of K) ⟶ S0) [Flat t] [IrreducibleSpace X0] [IrreducibleSpace ↥(pullback sX0 t)]
    (h : AlgebraicGeometry.Scheme.HasResolution sX0) : AlgebraicGeometry.Scheme.HasResolution (pullback.snd sX0 t) := by
  obtain ⟨Y0, f0, hY0, hp, hs, hb⟩ := h
  let f := pullback.snd f0 (pullback.fst sX0 t)
  have hcomp : (f ≫ pullback.snd sX0 t) =
      (pullbackRightPullbackFstIso sX0 t f0).hom ≫ pullback.snd (f0 ≫ sX0) t :=
    (pullbackRightPullbackFstIso_hom_snd sX0 t f0).symm
  have hsm : Smooth (f ≫ pullback.snd sX0 t) := by
    rw [hcomp]
    haveI : Smooth (f0 ≫ sX0) := hs
    infer_instance
  have hbir : Scheme.BirationalOver f (𝟙 _) := birationalOver_pullback_snd f0 (pullback.fst sX0 t) hb
  have hirr : IrreducibleSpace ↥(pullback f0 (pullback.fst sX0 t)) :=
    irreducibleSpace_of_birationalOver f hbir
  have hred : IsReduced (pullback f0 (pullback.fst sX0 t)) :=
    OMAGap2.isReduced_of_smooth_field (f ≫ pullback.snd sX0 t)
  exact ⟨_, f, isIntegral_of_irreducibleSpace_of_isReduced _,
    (by haveI := hp; infer_instance), hsm, hbir⟩

end OMADescent


end Part2

section Part3

/-! Spreading out, C1: a small perfect subfield containing a small set. -/


open Cardinal

namespace OMASpread

theorem exists_small_perfect_subfield {k : Type u} [Field k] [PerfectField k] (s : Set k)
    [Small.{0} s] : ∃ k0 : Subfield k, s ⊆ k0 ∧ Small.{0} k0 ∧ PerfectField k0 := by
  let F := Subfield.closure s
  let P := perfectClosure F k
  refine ⟨P.toSubfield, fun x hx => ?_, ?_, ?_⟩
  · have hF : x ∈ F := Subfield.subset_closure hx
    exact (IntermediateField.algebraMap_mem P ⟨x, hF⟩ : _)
  · -- `#F ≤ max #s ℵ₀` and `#P ≤ max #F ℵ₀`
    have h1 : #F ≤ max #s ℵ₀ := Subfield.cardinalMk_closure_le_max s
    have h2 : #P ≤ max #F ℵ₀ := Algebra.IsAlgebraic.cardinalMk_le_max F P
    have hs : Cardinal.lift.{u} #(Shrink.{0} s) = Cardinal.lift.{0} #s :=
      Cardinal.lift_mk_eq'.2 ⟨(equivShrink s).symm⟩
    have h3 : Cardinal.lift.{0} #P ≤ Cardinal.lift.{u} #(Shrink.{0} s ⊕ ℕ) := by
      have h4 : #P ≤ #s + ℵ₀ :=
        h2.trans (max_le (h1.trans (max_le le_self_add le_add_self)) le_add_self)
      have h5 := Cardinal.lift_le.{0}.2 h4
      rw [Cardinal.lift_add, Cardinal.lift_aleph0] at h5
      refine h5.trans (le_of_eq ?_)
      rw [Cardinal.mk_sum, Cardinal.lift_add, Cardinal.lift_lift, Cardinal.lift_lift,
        Cardinal.mk_nat]
      simp only [Cardinal.lift_aleph0]
      rw [hs]
    obtain ⟨e⟩ := Cardinal.lift_mk_le'.1 h3
    exact small_of_injective e.injective
  · exact perfectClosure.perfectField F k

end OMASpread


/-! Spreading out, C2: models of finitely generated algebras over a subfield. -/

open TensorProduct MvPolynomial

namespace OMASpread

variable {k0 k A : Type*} [Field k0] [Field k] [Algebra k0 k] [CommRing A] [Algebra k A]
  [Algebra k0 A] [IsScalarTower k0 k A] {σ : Type*} (g : σ → A)

/-! ### M1: a compatible system of models over a poset -/

section System

variable {k0 k : Type*} [Field k0] [Field k] [Algebra k0 k]
variable {N : Type} [Preorder N]
variable (A : N → Type*) [∀ S, CommRing (A S)] [∀ S, Algebra k (A S)] [∀ S, Algebra k0 (A S)]
  [∀ S, IsScalarTower k0 k (A S)]
variable (res : ∀ {S T : N}, S ≤ T → A T →ₐ[k] A S)
variable (m : N → Type) (gg : ∀ S, m S → A S)

variable {A res m gg}
variable (res_comp : ∀ {S T V : N} (h1 : S ≤ T) (h2 : T ≤ V) (x : A V),
  res h1 (res h2 x) = res (h1.trans h2) x)

end System

end OMASpread


/-! Spreading out, L1: recognising the colimit of a locally directed diagram. -/


open CategoryTheory Limits AlgebraicGeometry

namespace OMASpread

variable {J : Type w} [Category.{v} J] (F : J ⥤ Scheme.{u})
  [∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f)] [(F ⋙ Scheme.forget).IsLocallyDirected]
  [Quiver.IsThin J] [Small.{u} J]

/-- **Recognition of a locally directed colimit.** A cocone with open-immersion legs that is
jointly surjective and whose legs only identify points identified by the diagram is a colimit. -/
theorem isIso_colimit_desc (c : Cocone F) [∀ i, IsOpenImmersion (c.ι.app i)]
    (hsurj : ∀ x : c.pt, ∃ i xi, c.ι.app i xi = x)
    (hinj : ∀ i j (xi : F.obj i) (xj : F.obj j), c.ι.app i xi = c.ι.app j xj →
      ∃ (k : J) (fi : k ⟶ i) (fj : k ⟶ j) (x : F.obj k), F.map fi x = xi ∧ F.map fj x = xj) :
    IsIso (colimit.desc F c) := by
  have hfac : ∀ i, (colimit.ι F i ≫ colimit.desc F c) = c.ι.app i := fun i => colimit.ι_desc _ _
  have hinj' : Function.Injective (colimit.desc F c) := by
    intro x y hxy
    obtain ⟨i, xi, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F x
    obtain ⟨j, xj, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F y
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hfac, hfac] at hxy
    exact (Scheme.IsLocallyDirected.ι_eq_ι_iff F).2 (hinj i j xi xj hxy)
  have hoi : IsOpenImmersion (colimit.desc F c) := by
    refine IsOpenImmersion.of_openCover_source _ (Scheme.IsLocallyDirected.openCover F) hinj' ?_
    intro (i : J)
    change IsOpenImmersion (colimit.ι F i ≫ colimit.desc F c)
    rw [hfac]
    infer_instance
  have : Epi (colimit.desc F c).base := by
    rw [TopCat.epi_iff_surjective]
    intro x
    obtain ⟨i, xi, rfl⟩ := hsurj x
    refine ⟨colimit.ι F i xi, ?_⟩
    change (colimit.ι F i ≫ colimit.desc F c) xi = _
    rw [hfac]
    try rfl
  exact IsOpenImmersion.isIso _


/-! ### L2: the diagram of finite intersections of an open cover -/

variable {X : Scheme.{u}} {ι : Type} [DecidableEq ι] (U : ι → X.Opens)

end OMASpread



namespace OMASpread

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct

section XSide

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [DecidableEq ι]
  (U : ι → X.Opens)

end XSide

end OMASpread

namespace OMASpread

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial

section XAlg

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [DecidableEq ι]
  (U : ι → X.Opens)


variable [IsSeparated sX] [LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i))

end XAlg

end OMASpread

namespace OMASpread

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial

section XModels

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [DecidableEq ι]
  [Fintype ι] (U : ι → X.Opens) [IsSeparated sX] [LocallyOfFiniteType sX]
  (hU : ∀ i, IsAffineOpen (U i))

variable [PerfectField k]

end XModels

end OMASpread

namespace OMASpread

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial

section XRings

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type}
  [DecidableEq ι] [Fintype ι] (U : ι → X.Opens) [IsSeparated sX] [LocallyOfFiniteType sX]
  (hU : ∀ i, IsAffineOpen (U i))

end XRings

end OMASpread

end Part3

namespace OMASpread

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial

section XSpec

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type}
  [DecidableEq ι] [Fintype ι] (U : ι → X.Opens) [IsSeparated sX] [LocallyOfFiniteType sX]
  (hU : ∀ i, IsAffineOpen (U i))

end XSpec

end OMASpread


namespace OMASpread

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift

section XZero

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type}
  [DecidableEq ι] [Fintype ι] (U : ι → X.Opens) [IsSeparated sX] [LocallyOfFiniteType sX]
  (hU : ∀ i, IsAffineOpen (U i))

/-! Lifting to universe `u`. -/

end XZero

end OMASpread

namespace OMASpread

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift

section XLiftSq

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type}
  [DecidableEq ι] [Fintype ι] (U : ι → X.Opens) [IsSeparated sX] [LocallyOfFiniteType sX]
  (hU : ∀ i, IsAffineOpen (U i))

end XLiftSq

end OMASpread

namespace OMASpread

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift

lemma exists_of_isPullback {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : IsPullback fst snd f g) (x : X) (y : Y) (hxy : f x = g y) :
    ∃ z, fst z = x ∧ snd z = y := by
  obtain ⟨z, h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  refine ⟨h.isoPullback.inv z, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst, h1]
  · rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_snd, h2]

section XDirected

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type}
  [DecidableEq ι] [Fintype ι] (U : ι → X.Opens) [IsSeparated sX] [LocallyOfFiniteType sX]
  (hU : ∀ i, IsAffineOpen (U i))

end XDirected

end OMASpread

namespace OMASpread

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift

section XGlue

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type}
  [DecidableEq ι] [Fintype ι] (U : ι → X.Opens) [IsSeparated sX] [LocallyOfFiniteType sX]
  (hU : ∀ i, IsAffineOpen (U i))

end XGlue

end OMASpread

namespace OMASpread

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift OMAFpqc

section XIso

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type}
  [DecidableEq ι] [Fintype ι] (U : ι → X.Opens) [IsSeparated sX] [LocallyOfFiniteType sX]
  (hU : ∀ i, IsAffineOpen (U i)) (hcov : ∀ x : X, ∃ i, x ∈ U i)

include hcov

end XIso

end OMASpread

namespace OMASpread

open CategoryTheory Limits AlgebraicGeometry Opposite OMAULift

section XAssembly

/-- Resolutions transport along an isomorphism of the source. -/
theorem hasRes_iso_comp {S X P : Scheme.{u}} (e : X ≅ P) (g : P ⟶ S) (h : AlgebraicGeometry.Scheme.HasResolution g) :
    AlgebraicGeometry.Scheme.HasResolution (e.hom ≫ g) := by
  obtain ⟨Y, f, hY, hp, hs, hb⟩ := h
  refine ⟨Y, f ≫ e.inv, hY, inferInstance, by simpa using hs, ?_⟩
  have h1 : (Scheme.PartialIso.ofIso e.symm).IsOver (𝟙 P) e.hom := by
    change (((⊤ : P.Opens).ι ≫ e.inv ≫ X.topIso.inv) ≫ (⊤ : X.Opens).ι ≫ e.hom) = (⊤ : P.Opens).ι
    rw [Category.assoc, Category.assoc, ← Category.assoc X.topIso.inv, Scheme.toIso_inv_ι,
      Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  have h2 := hb.partialIso_isOver.trans h1
  refine ⟨hb.partialIso.trans (Scheme.PartialIso.ofIso e.symm), ?_⟩
  change (_ ≫ _ ≫ 𝟙 X) = _ ≫ f ≫ e.inv
  rw [Category.comp_id, ← Category.assoc _ f, ← h2]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A quasi-compact scheme has a finite affine open cover indexed by some `Fin n`. -/
theorem exists_fin_affine_cover (X : Scheme.{u}) [CompactSpace X] :
    ∃ (n : ℕ) (U : Fin n → X.Opens), (∀ i, IsAffineOpen (U i)) ∧ ∀ x : X, ∃ i, x ∈ U i := by
  obtain ⟨s, hs, he⟩ := isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.1
    ⟨isCompact_univ (X := X), isOpen_univ⟩
  let t := hs.toFinset
  refine ⟨t.card, fun i => ((t.equivFin.symm i : X.affineOpens) : X.Opens),
    fun i => (t.equivFin.symm i : X.affineOpens).2, fun x => ?_⟩
  have hx : x ∈ ⋃ i ∈ s, ((i : X.Opens) : Set X) := he ▸ Set.mem_univ x
  simp only [Set.mem_iUnion] at hx
  obtain ⟨a, ha, hxa⟩ := hx
  refine ⟨t.equivFin ⟨a, hs.mem_toFinset.2 ha⟩, ?_⟩
  simpa using hxa

end XAssembly

end OMASpread

namespace OMABlock

open AlgebraicGeometry CategoryTheory

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem blockA : ∃ (L : Scheme.{0} ⥤ Scheme.{u}) (θ : ∀ X : Scheme.{0}, X ≃ₜ L.obj X) (LS : ∀ R : CommRingCat.{0}, L.obj (Spec R) ≅ Spec (CommRingCat.of (ULift.{u} R))),
    (∀ {R R' : CommRingCat.{0}} (φ : R ⟶ R'), CategoryTheory.CategoryStruct.comp (L.map (Spec.map φ)) (LS R).hom = CategoryTheory.CategoryStruct.comp (LS R').hom (Spec.map (CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp (φ.hom.comp ULift.ringEquiv.toRingHom))))) ∧
    (∀ (X : Scheme.{0}) [IsIntegral X], IsIntegral (L.obj X)) ∧
    (∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f], IsOpenImmersion (L.map f)) ∧
    (∀ {S X : Scheme.{0}} (sX : X ⟶ S), AlgebraicGeometry.Scheme.HasResolution sX → AlgebraicGeometry.Scheme.HasResolution (L.map sX)) ∧
    (∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion (L.map f)], IsOpenImmersion f) ∧
    (∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [IsSeparated (L.map f)], IsSeparated f) ∧
    (∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [LocallyOfFiniteType (L.map f)], LocallyOfFiniteType f) ∧
    (∀ (X : Scheme.{0}) [IsIntegral (L.obj X)], IsIntegral X) ∧
    (∀ {X Y : Scheme.{0}} (f : X ⟶ Y) (x : X), L.map f (θ X x) = θ Y (f x)) := by
  open CategoryTheory Limits TopologicalSpace Opposite OMAULift in
  let ringLift : CommRingCat.{0} ⥤ CommRingCat.{max 0 u} :=
    {
      obj R := CommRingCat.of (ULift.{u} R)
      map f := CommRingCat.ofHom
        (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom)) }

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift in
  let spaceLift : ∀ (X : TopCat.{0}), TopCat.{max 0 u} :=
    fun (X : TopCat.{0}) => TopCat.uliftFunctor.{u}.obj X

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift in
  let opensEquiv : ∀ (X : TopCat.{0}), Opens (spaceLift X) ≃o Opens X :=
    fun (X : TopCat.{0}) => 
      (TopCat.uliftFunctorObjHomeo.{u} X).symm.opensCongr

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift in
  let presheafLift : ∀ (X : TopCat.{0}) (F : TopCat.Presheaf CommRingCat.{0} X), TopCat.Presheaf CommRingCat.{max 0 u} (spaceLift X) :=
    fun (X : TopCat.{0}) (F : TopCat.Presheaf CommRingCat.{0} X) => 
      (opensEquiv X).monotone.functor.op ⋙ F ⋙ ringLift

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift in
  have opensEquiv_iSup : ∀ (X : TopCat.{0}) {ι : Type u} (U : ι → Opens (spaceLift X)), opensEquiv X (iSup U) = ⨆ i, opensEquiv X (U i) := by
    intro X ι U
    exact
      (opensEquiv X).map_iSup U

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift in
  have isSheaf_presheafLift : ∀ (X : TopCat.{0}) {F : TopCat.Presheaf CommRingCat.{0} X} (hF : F.IsSheaf), (presheafLift X F).IsSheaf := by
    intro X F hF
    rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
    intro ι U sf hsf
    let e := opensEquiv X
    let V : ι → Opens X := fun i => e (U i)
    let tf : ∀ i, F.obj (op (V i)) := fun i => ULift.down (sf i)
    have htf : TopCat.Presheaf.IsCompatible F V tf := by
      intro i j
      have := congrArg ULift.down (hsf i j)
      exact this
    obtain ⟨t, ht, hu⟩ := hF.isSheafUniqueGluing V tf htf
    have hsup : e (iSup U) = iSup V := opensEquiv_iSup X U
    let t' : F.obj (op (e (iSup U))) := F.map (homOfLE hsup.le).op t
    refine ⟨(ULift.up t' : ULift.{u} (F.obj (op (e (iSup U))))), ?_, ?_⟩
    · intro i
      apply ULift.ext
      change F.map (homOfLE (e.monotone (le_iSup U i))).op t' = tf i
      rw [map_map X F _ _ (Opens.leSupr V i)]
      exact ht i
    · intro s hs
      let s0 : F.obj (op (e (iSup U))) := ULift.down (s : ULift.{u} (F.obj (op (e (iSup U)))))
      have hs0 : ∀ i, F.map (homOfLE (e.monotone (le_iSup U i))).op s0 = tf i :=
        fun i => congrArg ULift.down (hs i)
      apply ULift.ext
      change s0 = t'
      have : F.map (homOfLE hsup.ge).op s0 = t := by
        apply hu
        intro i
        rw [map_map X F _ _ (homOfLE (e.monotone (le_iSup U i)))]
        exact hs0 i
      change s0 = F.map (homOfLE hsup.le).op t
      rw [← this]
      rw [map_map X F _ _ (𝟙 _), CategoryTheory.op_id, F.map_id]
      rfl

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift in
  let dn : ∀ (X : TopCat.{0}) (x : spaceLift X), X :=
    fun (X : TopCat.{0}) (x : spaceLift X) => (TopCat.uliftFunctorObjHomeo.{u} X).symm x

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift in
  have mem_opensEquiv : ∀ (X : TopCat.{0}) {U : Opens (spaceLift X)} {x : spaceLift X}, dn X x ∈ opensEquiv X U ↔ x ∈ U := by
    intro X U x
    rfl

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift in
  let stalkCocone : ∀ {X : TopCat.{0}} (F : TopCat.Presheaf CommRingCat.{0} X) (x : spaceLift X), Cocone ((OpenNhds.inclusion x).op ⋙ presheafLift X F) :=
    fun {X : TopCat.{0}} (F : TopCat.Presheaf CommRingCat.{0} X) (x : spaceLift X) => {
      pt := ringLift.obj (F.stalk (dn X x))
      ι := {
        app := fun U => ringLift.map (F.germ (opensEquiv X U.unop.1) (dn X x)
          ((mem_opensEquiv X).2 U.unop.2))
        naturality := by
          intro U V i
          ext s
          apply ULift.ext
          change F.germ _ (dn X x) _ (F.map _ s.down) = F.germ _ (dn X x) _ s.down
          exact TopCat.Presheaf.germ_res_apply' F _ _ _ _ } }

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift in
  let stalkLiftHom : ∀ {X : TopCat.{0}} (F : TopCat.Presheaf CommRingCat.{0} X) (x : spaceLift X), (presheafLift X F).stalk x ⟶ ringLift.obj (F.stalk (dn X x)) :=
    fun {X : TopCat.{0}} (F : TopCat.Presheaf CommRingCat.{0} X) (x : spaceLift X) => 
      colimit.desc _ (stalkCocone F x)

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift in
  have stalkLiftHom_germ : ∀ {X : TopCat.{0}} (F : TopCat.Presheaf CommRingCat.{0} X) (x : spaceLift X) (U : Opens (spaceLift X)) (hx : x ∈ U) (s : (presheafLift X F).obj (op U)), (stalkLiftHom F x ((presheafLift X F).germ U x hx s)).down =
        F.germ (opensEquiv X U) (dn X x) ((mem_opensEquiv X).2 hx)
          (s : ULift.{u} (F.obj (op (opensEquiv X U)))).down := by
    intro X F x U hx s
    have h : ((presheafLift X F).germ U x hx ≫ stalkLiftHom F x) =
        (stalkCocone F x).ι.app (op ⟨U, hx⟩) := colimit.ι_desc _ _
    rw [← ConcreteCategory.comp_apply, h]
    rfl

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift in
  have stalkLiftHom_bijective : ∀ {X : TopCat.{0}} (F : TopCat.Presheaf CommRingCat.{0} X) (x : spaceLift X), Function.Bijective (stalkLiftHom F x) := by
    intro X F x
    let e := opensEquiv X
    constructor
    · intro a b hab
      obtain ⟨U, hU, s, rfl⟩ := (presheafLift X F).exists_germ_eq a
      obtain ⟨V, hV, t, rfl⟩ := (presheafLift X F).exists_germ_eq b
      have h := congrArg ULift.down hab
      rw [stalkLiftHom_germ, stalkLiftHom_germ] at h
      obtain ⟨W, hW, iU, iV, hst⟩ := F.germ_eq (dn X x) _ _ _ _ h
      let W' : Opens (spaceLift X) := e.symm W
      have e1 : e W' = W := by simp [W']
      have hW' : x ∈ W' := by
        rw [← mem_opensEquiv X, e1]; exact hW
      have hWU : W' ≤ U := by
        rw [← e.le_iff_le, e1]; exact iU.le
      have hWV : W' ≤ V := by
        rw [← e.le_iff_le, e1]; exact iV.le
      rw [← (presheafLift X F).germ_res_apply (homOfLE hWU) x hW' s,
        ← (presheafLift X F).germ_res_apply (homOfLE hWV) x hW' t]
      congr 1
      apply ULift.ext
      change F.map (homOfLE (e.monotone hWU)).op (s : ULift.{u} (F.obj (op (e U)))).down =
        F.map (homOfLE (e.monotone hWV)).op (t : ULift.{u} (F.obj (op (e V)))).down
      have := congrArg (F.map (homOfLE e1.le).op) hst
      exact (map_map X F _ _ (homOfLE (e.monotone hWU)) _).symm.trans
        (this.trans (map_map X F _ _ (homOfLE (e.monotone hWV)) _))
    · intro y
      obtain ⟨U, hU, s, hs⟩ := F.exists_germ_eq y.down
      let U' : Opens (spaceLift X) := e.symm U
      have e1 : e U' = U := by simp [U']
      have hU' : x ∈ U' := by
        rw [← mem_opensEquiv X, e1]; exact hU
      refine ⟨(presheafLift X F).germ U' x hU'
        (show (presheafLift X F).obj (op U') from ULift.up (F.map (homOfLE e1.le).op s)), ?_⟩
      apply ULift.ext
      refine (stalkLiftHom_germ F x U' hU' _).trans ?_
      change F.germ _ (dn X x) _ (F.map _ s) = _
      exact (TopCat.Presheaf.germ_res_apply F _ _ _ _).trans hs

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift in
  haveI isLocalRing_stalkLift : ∀ {X : TopCat.{0}} (F : TopCat.Presheaf CommRingCat.{0} X) [inst_1 : ∀ y, IsLocalRing (F.stalk y)] (x : spaceLift X), IsLocalRing ((presheafLift X F).stalk x) := by
    intro X F inst_1 x
    let φ := RingEquiv.ofBijective (stalkLiftHom F x).hom (stalkLiftHom_bijective F x)
    let ψ : F.stalk (dn X x) ≃+* ULift.{u} (F.stalk (dn X x)) := ULift.ringEquiv.symm
    have : Nontrivial (ringLift.obj (F.stalk (dn X x))) := ψ.toEquiv.symm.nontrivial
    have : Nontrivial ((presheafLift X F).stalk x) := φ.toEquiv.nontrivial
    have : IsLocalRing (ringLift.obj (F.stalk (dn X x))) :=
      IsLocalRing.of_surjective' ψ.toRingHom ψ.surjective
    exact IsLocalRing.of_surjective' φ.symm.toRingHom φ.symm.surjective

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift in
  let lrsLift : ∀ (Y : AlgebraicGeometry.LocallyRingedSpace.{0}), AlgebraicGeometry.LocallyRingedSpace.{max 0 u} :=
    fun (Y : AlgebraicGeometry.LocallyRingedSpace.{0}) => {
      carrier := spaceLift Y.carrier
      presheaf := presheafLift Y.carrier Y.presheaf
      IsSheaf := isSheaf_presheafLift Y.carrier Y.IsSheaf
      isLocalRing x := @isLocalRing_stalkLift _ Y.presheaf Y.isLocalRing x }

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift in
  let gammaLift : ∀ (Y : AlgebraicGeometry.LocallyRingedSpace.{0}), (lrsLift Y).presheaf.obj (op ⊤) ≅ ringLift.obj (Y.presheaf.obj (op ⊤)) :=
    fun (Y : AlgebraicGeometry.LocallyRingedSpace.{0}) => 
      ringLift.mapIso (Y.presheaf.mapIso (eqToIso (by
        change ⊤ = opensEquiv Y.carrier ⊤
        exact (map_top _).symm)).op)

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  let specLift : ∀ (R : CommRingCat.{0}), LocallyRingedSpace.{max 0 u} :=
    fun (R : CommRingCat.{0}) => 
      lrsLift (Spec.locallyRingedSpaceObj R)

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have opensEquiv_top : ∀ (Z : TopCat.{0}), opensEquiv Z ⊤ = ⊤ := by
    intro Z
    exact map_top _

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  let gammaSpecLift : ∀ (R : CommRingCat.{0}), (specLift R).presheaf.obj (op ⊤) ≃+* R :=
    fun (R : CommRingCat.{0}) => 
      (ULift.ringEquiv : ULift.{u} ((Spec.structureSheaf R).presheaf.obj
          (op (opensEquiv (Spec.topObj R) ⊤))) ≃+* _).trans
        (((Spec.structureSheaf R).presheaf.mapIso
          (eqToIso (opensEquiv_top (Spec.topObj R))).op).commRingCatIsoToRingEquiv.trans
          (StructureSheaf.globalSectionsIso R).symm.commRingCatIsoToRingEquiv)

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have algebraMap_gammaSpecLift : ∀ (R : CommRingCat.{0}) (a : (specLift R).presheaf.obj (op ⊤)), (StructureSheaf.globalSectionsIso R).hom (gammaSpecLift R a) =
        (Spec.structureSheaf R).presheaf.map
          (eqToHom (opensEquiv_top (Spec.topObj R))).op
          (a : ULift.{u} ((Spec.structureSheaf R).presheaf.obj
            (op (opensEquiv (Spec.topObj R) ⊤)))).down := by
    intro R a
    change (StructureSheaf.globalSectionsIso R).hom ((StructureSheaf.globalSectionsIso R).inv _) = _
    exact Iso.inv_hom_id_apply (StructureSheaf.globalSectionsIso R) _

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have stalkLift_Γgerm : ∀ (R : CommRingCat.{0}) (y : specLift R) (a : (specLift R).presheaf.obj (op ⊤)), (stalkLiftHom (Spec.structureSheaf R).presheaf y
        ((specLift R).presheaf.Γgerm y a)).down =
        StructureSheaf.toStalk R (dn (Spec.topObj R) y) (gammaSpecLift R a) := by
    intro R y a
    refine (stalkLiftHom_germ (Spec.structureSheaf R).presheaf y ⊤ trivial a).trans ?_
    change _ = (Spec.structureSheaf R).presheaf.germ ⊤ (dn (Spec.topObj R) y) trivial
      ((StructureSheaf.globalSectionsIso R).hom (gammaSpecLift R a))
    rw [algebraMap_gammaSpecLift]
    exact (TopCat.Presheaf.germ_res_apply' _ _ _ _ _).symm

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have isUnit_stalkLiftHom_iff : ∀ {X : TopCat.{0}} (F : TopCat.Presheaf CommRingCat.{0} X) (x : spaceLift X) (z : (presheafLift X F).stalk x), IsUnit z ↔ IsUnit (stalkLiftHom F x z).down := by
    intro X F x z
    let φ := RingEquiv.ofBijective (stalkLiftHom F x).hom (stalkLiftHom_bijective F x)
    let ψ : ULift.{u} (F.stalk (dn X x)) ≃+* F.stalk (dn X x) := ULift.ringEquiv
    have key : ∀ {A B : Type (max 0 u)} [Semiring A] [Semiring B] (f : A ≃+* B) (w : A),
        IsUnit w ↔ IsUnit (f w) :=
      fun f w => ⟨fun h => h.map f, fun h => by simpa using h.map f.symm⟩
    exact (key φ z).trans (isUnit_ulift_iff _)

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have toΓSpecFun_specLift : ∀ (R : CommRingCat.{0}) (y : specLift R), (specLift R).toΓSpecFun y =
        PrimeSpectrum.comap ((gammaSpecLift R).toRingHom :
          LocallyRingedSpace.Γ.obj (op (specLift R)) →+* R) (dn (Spec.topObj R) y) := by
    intro R y
    ext a
    change a ∈ ((specLift R).toΓSpecFun y).asIdeal ↔
      gammaSpecLift R a ∈ (dn (Spec.topObj R) y).asIdeal
    rw [← not_iff_not,
      LocallyRingedSpace.notMem_prime_iff_unit_in_stalk]
    have h1 := isUnit_stalkLiftHom_iff (Spec.structureSheaf R).presheaf y
      ((specLift R).presheaf.Γgerm y a)
    erw [stalkLift_Γgerm] at h1
    refine h1.trans ?_
    let p : PrimeSpectrum R := dn (Spec.topObj R) y
    exact IsLocalization.AtPrime.isUnit_to_map_iff
      ((Spec.structureSheaf R).presheaf.stalk p) p.asIdeal (gammaSpecLift R a)

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  let baseHomeo : ∀ (R : CommRingCat.{0}), spaceLift (Spec.topObj R) ≃ₜ PrimeSpectrum (LocallyRingedSpace.Γ.obj (op (specLift R))) :=
    fun (R : CommRingCat.{0}) => 
      (TopCat.uliftFunctorObjHomeo.{u} (Spec.topObj R)).symm.trans
        (PrimeSpectrum.homeomorphOfRingEquiv (gammaSpecLift R).symm)

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have toΓSpec_base_eq : ∀ (R : CommRingCat.{0}), ⇑(specLift R).toΓSpec.base = ⇑(baseHomeo R) := by
    intro R
    funext y
    exact toΓSpecFun_specLift R y

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have toΓSpec_isOpenEmbedding : ∀ (R : CommRingCat.{0}), Topology.IsOpenEmbedding (specLift R).toΓSpec.base := by
    intro R
    have h := (baseHomeo R).isOpenEmbedding
    rw [← toΓSpec_base_eq] at h
    exact h

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  haveI toΓSpec_epi : ∀ (R : CommRingCat.{0}), Epi (specLift R).toΓSpec.base := by
    intro R
    rw [TopCat.epi_iff_surjective, toΓSpec_base_eq]
    exact (baseHomeo R).surjective

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have primeCompl_map : ∀ (R : CommRingCat.{0}) (p : PrimeSpectrum R), (PrimeSpectrum.comap ((gammaSpecLift R).toRingHom :
        LocallyRingedSpace.Γ.obj (op (specLift R)) →+* R) p).asIdeal.primeCompl.map
          (gammaSpecLift R).toMonoidHom = p.asIdeal.primeCompl := by
    intro R p
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      refine ⟨(gammaSpecLift R).symm x, ?_, ?_⟩
      · change (gammaSpecLift R) ((gammaSpecLift R).symm x) ∉ p.asIdeal
        simpa using hx
      · simp

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  haveI toΓSpec_stalk_iso : ∀ (R : CommRingCat.{0}) (y : specLift R), IsIso ((specLift R).toΓSpec.stalkMap y) := by
    intro R y
    let A := LocallyRingedSpace.Γ.obj (op (specLift R))
    let q : PrimeSpectrum A := (specLift R).toΓSpecFun y
    let p : PrimeSpectrum R := dn (Spec.topObj R) y
    have hq : q = PrimeSpectrum.comap ((gammaSpecLift R).toRingHom : A →+* R) p :=
      toΓSpecFun_specLift R y
    let γ : A ≃+* R := gammaSpecLift R
    let g := (specLift R).toΓSpec.stalkMap y
    let L1 := (Spec.structureSheaf A).presheaf.stalk q
    let L2 := (Spec.structureSheaf R).presheaf.stalk p
    let ψ : ULift.{u} L2 ≃+* L2 := ULift.ringEquiv
    let Θ : L1 →+* L2 := ψ.toRingHom.comp ((stalkLiftHom (Spec.structureSheaf R).presheaf y).hom.comp g.hom)
    have hΘ : Θ.comp (algebraMap A L1) = (algebraMap R L2).comp γ.toRingHom := by
      ext a
      have h1 := congrArg (fun φ => φ a)
        (congrArg CommRingCat.Hom.hom ((specLift R).toStalk_stalkMap_toΓSpec y))
      change ψ (stalkLiftHom (Spec.structureSheaf R).presheaf y (g (StructureSheaf.toStalk A q a))) = _
      have h1' : g (StructureSheaf.toStalk A q a) = (specLift R).presheaf.Γgerm y a := h1
      rw [h1']
      exact stalkLift_Γgerm R y a
    have H : q.asIdeal.primeCompl.map γ.toMonoidHom = p.asIdeal.primeCompl := by
      rw [hq]; exact primeCompl_map R p
    let E : L1 ≃+* L2 := IsLocalization.ringEquivOfRingEquiv L1 L2 γ H
    have hE : Θ = E.toRingHom := by
      apply IsLocalization.ringHom_ext q.asIdeal.primeCompl
      rw [hΘ]
      ext a
      simp [E]
    have hΘb : Function.Bijective Θ := by rw [hE]; exact E.bijective
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · intro a b hab
      apply hΘb.1
      change ψ (stalkLiftHom _ y (g a)) = ψ (stalkLiftHom _ y (g b))
      rw [show g a = g b from hab]
    · intro z
      obtain ⟨w, hw⟩ := hΘb.2 (ψ (stalkLiftHom (Spec.structureSheaf R).presheaf y z))
      refine ⟨w, ?_⟩
      have hinj : Function.Injective (fun t => ψ (stalkLiftHom (Spec.structureSheaf R).presheaf y t)) :=
        ψ.injective.comp (stalkLiftHom_bijective _ y).1
      exact hinj hw

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  haveI toΓSpec_isOpenImmersion : ∀ (R : CommRingCat.{0}), LocallyRingedSpace.IsOpenImmersion (specLift R).toΓSpec := by
    intro R
    exact
      LocallyRingedSpace.IsOpenImmersion.of_stalk_iso _ (toΓSpec_isOpenEmbedding R)

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  haveI toΓSpec_isIso : ∀ (R : CommRingCat.{0}), IsIso (specLift R).toΓSpec := by
    intro R
    exact
      LocallyRingedSpace.IsOpenImmersion.to_iso _

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  let specLiftIso : ∀ (R : CommRingCat.{0}), specLift R ≅ Spec.locallyRingedSpaceObj (LocallyRingedSpace.Γ.obj (op (specLift R))) :=
    fun (R : CommRingCat.{0}) => 
      asIso (specLift R).toΓSpec

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  let pshHomLift : ∀ {X : LocallyRingedSpace.{0}} {Y : LocallyRingedSpace.{0}} (f : X.toPresheafedSpace ⟶ Y.toPresheafedSpace), (lrsLift X).toPresheafedSpace ⟶ (lrsLift Y).toPresheafedSpace :=
    fun {X : LocallyRingedSpace.{0}} {Y : LocallyRingedSpace.{0}} (f : X.toPresheafedSpace ⟶ Y.toPresheafedSpace) => {
      base := TopCat.uliftFunctor.{u}.map f.base
      c := {
        app := fun U => ringLift.map (f.c.app (op (opensEquiv Y.carrier U.unop)))
        naturality := by
          intro U V i
          have := f.c.naturality ((opensEquiv Y.carrier).monotone.functor.op.map i)
          exact (ringLift.map_comp _ _).symm.trans
            ((congrArg ringLift.map this).trans (ringLift.map_comp _ _)) } }

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have germ_stalkLiftHom : ∀ {Z : TopCat.{0}} (F : TopCat.Presheaf CommRingCat.{0} Z) (x : spaceLift Z) (U : Opens (spaceLift Z)) (hx : x ∈ U), ((presheafLift Z F).germ U x hx ≫ stalkLiftHom F x) =
        ringLift.map (F.germ (opensEquiv Z U) (dn Z x) ((mem_opensEquiv Z).2 hx)) := by
    intro Z F x U hx
    exact
      colimit.ι_desc _ _

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have stalkMap_pshHomLift : ∀ {X : LocallyRingedSpace.{0}} {Y : LocallyRingedSpace.{0}} (f : X.toPresheafedSpace ⟶ Y.toPresheafedSpace) (x : lrsLift X), ((pshHomLift f).stalkMap x ≫ stalkLiftHom X.presheaf x) =
        stalkLiftHom Y.presheaf ((pshHomLift f).base x) ≫
          ringLift.map (f.stalkMap (dn X.carrier x)) := by
    intro X Y f x
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hU
    have h1 := PresheafedSpace.stalkMap_germ (pshHomLift f) U x hU
    have h2 := germ_stalkLiftHom X.presheaf x ((Opens.map (pshHomLift f).base).obj U) hU
    have h3 := germ_stalkLiftHom Y.presheaf ((pshHomLift f).base x) U hU
    have h4 := PresheafedSpace.stalkMap_germ f (opensEquiv Y.carrier U) (dn X.carrier x)
      ((mem_opensEquiv Y.carrier).2 hU)
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (CategoryTheory.CategoryStruct.comp · (stalkLiftHom X.presheaf x)) h1).trans <|
      (Category.assoc _ _ _).trans <| (congrArg (CategoryTheory.CategoryStruct.comp (_) ·) h2).trans <|
      (ringLift.map_comp _ _).symm.trans <| (congrArg ringLift.map h4.symm).trans <|
      (ringLift.map_comp _ _).trans <| (congrArg (CategoryTheory.CategoryStruct.comp · (_)) h3.symm).trans
      (Category.assoc _ _ _)

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have isLocalHom_ringLift_map : ∀ {A : CommRingCat.{0}} {B : CommRingCat.{0}} (g : A ⟶ B) [inst_2 : IsLocalHom g.hom], IsLocalHom (ringLift.map g).hom := by
    intro A B g inst_2
    constructor
    intro b hb
    have hb' : IsUnit (g b.down) := (isUnit_ulift_iff (ULift.up.{u} (g b.down))).1 hb
    exact (isUnit_ulift_iff b).2 (IsLocalHom.map_nonunit (f := g.hom) b.down hb')

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  let lrsHomLift : ∀ {X : LocallyRingedSpace.{0}} {Y : LocallyRingedSpace.{0}} (f : X ⟶ Y), lrsLift X ⟶ lrsLift Y :=
    fun {X : LocallyRingedSpace.{0}} {Y : LocallyRingedSpace.{0}} (f : X ⟶ Y) => {
      toHom := pshHomLift f.toHom
      prop x := by
        have hL : IsLocalHom (ringLift.map (f.toHom.stalkMap (dn X.carrier x))).hom :=
          isLocalHom_ringLift_map _
        exact @isLocalHom_of_square _ _ _ _ _ _ _ _ (stalkMap_pshHomLift f.toHom x)
          (stalkLiftHom_bijective _ _) hL }

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry Topology in
  have lrsHomLift_base_apply : ∀ {X : LocallyRingedSpace.{0}} {Y : LocallyRingedSpace.{0}} (f : X ⟶ Y) (x : lrsLift X), dn Y.carrier ((lrsHomLift f).base x) = f.base (dn X.carrier x) := by
    intro X Y f x
    exact rfl

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry Topology in
  have lrsHomLift_isOpenEmbedding : ∀ {X : LocallyRingedSpace.{0}} {Y : LocallyRingedSpace.{0}} (f : X ⟶ Y) (hf : IsOpenEmbedding f.base), IsOpenEmbedding (lrsHomLift f).base := by
    intro X Y f hf
    have h : ⇑(lrsHomLift f).base = (TopCat.uliftFunctorObjHomeo.{u} Y.carrier) ∘
        f.base ∘ (TopCat.uliftFunctorObjHomeo.{u} X.carrier).symm := rfl
    rw [h]
    exact (TopCat.uliftFunctorObjHomeo.{u} Y.carrier).isOpenEmbedding.comp
      (hf.comp (TopCat.uliftFunctorObjHomeo.{u} X.carrier).symm.isOpenEmbedding)

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry Topology in
  haveI lrsHomLift_isOpenImmersion : ∀ {X : LocallyRingedSpace.{0}} {Y : LocallyRingedSpace.{0}} (f : X ⟶ Y) [inst_3 : LocallyRingedSpace.IsOpenImmersion f], LocallyRingedSpace.IsOpenImmersion (lrsHomLift f) := by
    intro X Y f inst_3
    refine LocallyRingedSpace.IsOpenImmersion.of_stalk_iso _
      (lrsHomLift_isOpenEmbedding f ‹LocallyRingedSpace.IsOpenImmersion f›.base_open) (stalk_iso := ?_)
    intro x
    have hsm : IsIso (f.stalkMap (dn X.carrier x)) := inferInstance
    have hb : Function.Bijective (ringLift.map (f.toHom.stalkMap (dn X.carrier x))) := by
      have := (ConcreteCategory.isIso_iff_bijective _).1 hsm
      constructor
      · intro a b hab
        exact ULift.ext _ _ (this.1 (congrArg ULift.down hab))
      · intro b
        obtain ⟨a, ha⟩ := this.2 b.down
        exact ⟨ULift.up a, ULift.ext _ _ ha⟩
    exact isIso_of_square _ _ _ _ (stalkMap_pshHomLift f.toHom x)
      (stalkLiftHom_bijective _ _) (stalkLiftHom_bijective _ _) hb

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry Topology in
  let schemeLift : ∀ (X : Scheme.{0}), Scheme.{max 0 u} :=
    fun (X : Scheme.{0}) => 
      LocallyRingedSpace.IsOpenImmersion.scheme (lrsLift X.toLocallyRingedSpace) (fun x' => by
        obtain ⟨U, R, ⟨e⟩⟩ := X.local_affine (dn X.carrier x')
        let j : Spec.toLocallyRingedSpace.obj (op R) ⟶ X.toLocallyRingedSpace :=
          e.inv ≫ X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding
        have hj : LocallyRingedSpace.IsOpenImmersion j := inferInstance
        have h1 : LocallyRingedSpace.IsOpenImmersion (specLiftIso R).inv := inferInstance
        have h2 : LocallyRingedSpace.IsOpenImmersion (lrsHomLift j) := inferInstance
        refine ⟨LocallyRingedSpace.Γ.obj (op (specLift R)),
          (specLiftIso R).inv ≫ lrsHomLift j, ?_,
          @LocallyRingedSpace.IsOpenImmersion.comp _ _ _ (specLiftIso R).inv h1 _ h2⟩
        let z0 : (X.toLocallyRingedSpace.restrict U.isOpenEmbedding) := ⟨dn X.carrier x', U.2⟩
        let s : Spec.toLocallyRingedSpace.obj (op R) := e.hom.base z0
        have hs : j.base s = dn X.carrier x' := by
          change (X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding).base (e.inv.base (e.hom.base z0)) = _
          rw [iso_inv_hom_base]
          rfl
        let s' : specLift R := (TopCat.uliftFunctorObjHomeo.{u} _) s
        refine ⟨(specLiftIso R).hom.base s', ?_⟩
        change (lrsHomLift j).base ((specLiftIso R).inv.base ((specLiftIso R).hom.base s')) = x'
        rw [iso_inv_hom_base]
        apply (TopCat.uliftFunctorObjHomeo.{u} X.carrier).symm.injective
        exact hs)

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have lrsHomLift_id : ∀ (X : LocallyRingedSpace.{0}), lrsHomLift (𝟙 X) = 𝟙 (lrsLift X) := by
    intro X
    apply LocallyRingedSpace.Hom.ext'
    apply PresheafedSpace.ext
    · ext U : 1
      rw [NatTrans.comp_app, Functor.whiskerRight_app, eqToHom_app, eqToHom_map]
      erw [eqToHom_refl, Category.comp_id]
      exact ringLift.map_id _
    · rfl

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have lrsHomLift_comp : ∀ {X : LocallyRingedSpace.{0}} {Y : LocallyRingedSpace.{0}} {Z : LocallyRingedSpace.{0}} (f : X ⟶ Y) (g : Y ⟶ Z), lrsHomLift (f ≫ g) = lrsHomLift f ≫ lrsHomLift g := by
    intro X Y Z f g
    apply LocallyRingedSpace.Hom.ext'
    apply PresheafedSpace.ext
    · ext U : 1
      rw [NatTrans.comp_app, Functor.whiskerRight_app, eqToHom_app, eqToHom_map]
      erw [eqToHom_refl, Category.comp_id]
      exact ringLift.map_comp _ _
    · rfl

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  let schemeHomLift : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y), schemeLift X ⟶ schemeLift Y :=
    fun {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y) => 
      ⟨lrsHomLift f.toLRSHom⟩

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  let schemeLiftFunctor : Scheme.{0} ⥤ Scheme.{max 0 u} :=
    {
      obj := schemeLift
      map := schemeHomLift
      map_id X := Scheme.Hom.ext' (lrsHomLift_id X.toLocallyRingedSpace)
      map_comp f g := Scheme.Hom.ext' (lrsHomLift_comp f.toLRSHom g.toLRSHom) }

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  let pointsHomeo : ∀ (X : Scheme.{0}), X ≃ₜ schemeLift X :=
    fun (X : Scheme.{0}) => TopCat.uliftFunctorObjHomeo.{u} X.carrier

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have topologicalKrullDim_schemeLift : ∀ (X : Scheme.{0}), topologicalKrullDim (schemeLift X) = topologicalKrullDim X := by
    intro X
    exact
      ((pointsHomeo X).isHomeomorph.topologicalKrullDim_eq).symm

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  haveI isIntegral_schemeLift : ∀ (X : Scheme.{0}) [inst_4 : IsIntegral X], IsIntegral (schemeLift X) := by
    intro X inst_4
    exact {
      nonempty := ⟨pointsHomeo X (Classical.arbitrary X)⟩
      component_integral U hU := by
        have : Nonempty (opensEquiv X.carrier U) := by
          obtain ⟨⟨x, hx⟩⟩ := hU
          exact ⟨⟨dn X.carrier x, (mem_opensEquiv X.carrier).2 hx⟩⟩
        have hd : IsDomain Γ(X, opensEquiv X.carrier U) := inferInstance
        let e : Γ(schemeLift X, U) ≃+* Γ(X, opensEquiv X.carrier U) := ULift.ringEquiv
        have : Nontrivial Γ(schemeLift X, U) := e.toEquiv.nontrivial
        exact e.toMulEquiv.isDomain_iff.mpr hd }

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  let schemeLiftSpecIso : ∀ (R : CommRingCat.{0}), schemeLift (Spec R) ≅ Spec (LocallyRingedSpace.Γ.obj (op (specLift R))) :=
    fun (R : CommRingCat.{0}) => 
      Scheme.fullyFaithfulForgetToLocallyRingedSpace.preimageIso (specLiftIso R)

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  haveI isAffine_schemeLift : ∀ (X : Scheme.{0}) [inst_5 : IsAffine X], IsAffine (schemeLift X) := by
    intro X inst_5
    let e : schemeLift X ≅ schemeLift (Spec Γ(X, ⊤)) :=
      schemeLiftFunctor.mapIso X.isoSpec
    have : IsAffine (schemeLift (Spec Γ(X, ⊤))) :=
      IsAffine.of_isIso (schemeLiftSpecIso Γ(X, ⊤)).hom
    exact IsAffine.of_isIso e.hom

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have schemeHomLift_base : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y), ⇑(schemeHomLift f) = (pointsHomeo Y) ∘ f ∘ (pointsHomeo X).symm := by
    intro X Y f
    exact rfl

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have quasiCompact_schemeHomLift_iff : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y), QuasiCompact (schemeHomLift f) ↔ QuasiCompact f := by
    intro X Y f
    rw [quasiCompact_iff_isSpectralMap, quasiCompact_iff_isSpectralMap, schemeHomLift_base]
    constructor
    · intro h
      have h1 := ((homeo_isSpectralMap (pointsHomeo Y).symm).comp h).comp
        (homeo_isSpectralMap (pointsHomeo X))
      convert h1 using 1
      funext x
      simp
    · intro h
      exact ((homeo_isSpectralMap (pointsHomeo Y)).comp h).comp
        (homeo_isSpectralMap (pointsHomeo X).symm)

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  haveI schemeHomLift_isOpenImmersion : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y) [inst_6 : IsOpenImmersion f], IsOpenImmersion (schemeHomLift f) := by
    intro X Y f inst_6
    exact
      lrsHomLift_isOpenImmersion f.toLRSHom

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  let liftOpens : ∀ {X : Scheme.{0}} (V : X.Opens), (schemeLift X).Opens :=
    fun {X : Scheme.{0}} (V : X.Opens) => (opensEquiv X.carrier).symm V

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have opensEquiv_liftOpens : ∀ {X : Scheme.{0}} (V : X.Opens), opensEquiv X.carrier (liftOpens V) = V := by
    intro X V
    exact
      (opensEquiv X.carrier).apply_symm_apply V

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have mem_liftOpens : ∀ {X : Scheme.{0}} {V : X.Opens} {x : schemeLift X}, x ∈ liftOpens V ↔ dn X.carrier x ∈ V := by
    intro X V x
    have h := mem_opensEquiv X.carrier (U := liftOpens V) (x := x)
    rw [opensEquiv_liftOpens] at h
    exact h.symm

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have isAffineOpen_liftOpens : ∀ {X : Scheme.{0}} {V : X.Opens} (hV : IsAffineOpen V), IsAffineOpen (liftOpens V) := by
    intro X V hV
    have : IsAffine V.toScheme := hV
    have h := isAffineOpen_opensRange (schemeHomLift V.ι)
    convert h using 1
    ext x
    refine (mem_liftOpens (V := V) (x := x)).trans ?_
    constructor
    · intro hx
      refine ⟨pointsHomeo V.toScheme ⟨dn X.carrier x, ?_⟩, ?_⟩
      · exact hx
      · apply (pointsHomeo X).symm.injective
        rfl
    · rintro ⟨y, rfl⟩
      change V.ι ((pointsHomeo V.toScheme).symm y) ∈ V
      exact ((pointsHomeo V.toScheme).symm y).2

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have appLE_schemeHomLift : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y) (U : (schemeLift Y).Opens) (V : (schemeLift X).Opens) (e : V ≤ (schemeHomLift f) ⁻¹ᵁ U), (schemeHomLift f).appLE U V e = ringLift.map (f.appLE (opensEquiv Y.carrier U)
        (opensEquiv X.carrier V) (fun x hx => e hx)) := by
    intro X Y f U V e
    exact (ringLift.map_comp _ _).symm

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have ringLift_map_hom_eq : ∀ {A : CommRingCat.{0}} {B : CommRingCat.{0}} (φ : A ⟶ B), (ringLift.map φ).hom = (ULift.ringEquiv : ULift.{u} B ≃+* B).symm.toRingHom.comp
        (φ.hom.comp (ULift.ringEquiv : ULift.{u} A ≃+* A).toRingHom) := by
    intro A B φ
    exact rfl

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have finiteType_ringLift_map_iff : ∀ {A : CommRingCat.{0}} {B : CommRingCat.{0}} (φ : A ⟶ B), (ringLift.map φ).hom.FiniteType ↔ φ.hom.FiniteType := by
    intro A B φ
    rw [ringLift_map_hom_eq]
    constructor
    · intro h
      have e1 : φ.hom = (ULift.ringEquiv : ULift.{u} B ≃+* B).toRingHom.comp
          (((ULift.ringEquiv : ULift.{u} B ≃+* B).symm.toRingHom.comp
            (φ.hom.comp (ULift.ringEquiv : ULift.{u} A ≃+* A).toRingHom)).comp
              (ULift.ringEquiv : ULift.{u} A ≃+* A).symm.toRingHom) := by
        ext a; rfl
      rw [e1]
      exact (RingHom.FiniteType.of_surjective _ (ULift.ringEquiv : ULift.{u} B ≃+* B).surjective).comp
        (h.comp (RingHom.FiniteType.of_surjective _ (ULift.ringEquiv : ULift.{u} A ≃+* A).symm.surjective))
    · intro h
      exact (RingHom.FiniteType.of_surjective _ (ULift.ringEquiv : ULift.{u} B ≃+* B).symm.surjective).comp
        (h.comp (RingHom.FiniteType.of_surjective _ (ULift.ringEquiv : ULift.{u} A ≃+* A).surjective))

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have locallyOfFiniteType_schemeHomLift : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y) [hf : LocallyOfFiniteType f], LocallyOfFiniteType (schemeHomLift f) := by
    intro X Y f hf
    rw [HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFiniteType)
      (RingHom.finiteType_stableUnderComposition.stableUnderCompositionWithLocalizationAway
        RingHom.finiteType_holdsForLocalizationAway).left] at hf ⊢
    intro x
    obtain ⟨U, V, hx, e, hq⟩ := hf (dn X.carrier x)
    have e' : liftOpens V.1 ≤ (schemeHomLift f) ⁻¹ᵁ (liftOpens U.1) := by
      intro y hy
      have hy' : dn X.carrier y ∈ V.1 := (mem_liftOpens (V := V.1)).1 hy
      exact (mem_liftOpens (V := U.1)).2 (e hy')
    refine ⟨⟨liftOpens U.1, isAffineOpen_liftOpens U.2⟩,
      ⟨liftOpens V.1, isAffineOpen_liftOpens V.2⟩, mem_liftOpens.2 hx, e', ?_⟩
    change (Scheme.Hom.appLE (schemeHomLift f) (liftOpens U.1) (liftOpens V.1) e').hom.FiniteType
    rw [appLE_schemeHomLift]
    refine (finiteType_ringLift_map_iff _).2 ?_
    exact appLE_congr_prop f (fun φ => φ.hom.FiniteType) (opensEquiv_liftOpens U.1).symm
      (opensEquiv_liftOpens V.1).symm e _ hq

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have smooth_ringLift_map_iff : ∀ {A : CommRingCat.{0}} {B : CommRingCat.{0}} (φ : A ⟶ B), (ringLift.map φ).hom.Smooth ↔ φ.hom.Smooth := by
    intro A B φ
    rw [ringLift_map_hom_eq]
    constructor
    · intro h
      have e1 : φ.hom = (ULift.ringEquiv : ULift.{u} B ≃+* B).toRingHom.comp
          (((ULift.ringEquiv : ULift.{u} B ≃+* B).symm.toRingHom.comp
            (φ.hom.comp (ULift.ringEquiv : ULift.{u} A ≃+* A).toRingHom)).comp
              (ULift.ringEquiv : ULift.{u} A ≃+* A).symm.toRingHom) := by
        ext a; rfl
      rw [e1]
      exact ((RingHom.Smooth.of_bijective (f := (ULift.ringEquiv : ULift.{u} A ≃+* A).symm.toRingHom)
        (ULift.ringEquiv : ULift.{u} A ≃+* A).symm.bijective).comp h).comp
        (RingHom.Smooth.of_bijective (f := (ULift.ringEquiv : ULift.{u} B ≃+* B).toRingHom)
          (ULift.ringEquiv : ULift.{u} B ≃+* B).bijective)
    · intro h
      exact ((RingHom.Smooth.of_bijective (f := (ULift.ringEquiv : ULift.{u} A ≃+* A).toRingHom)
        (ULift.ringEquiv : ULift.{u} A ≃+* A).bijective).comp h).comp
        (RingHom.Smooth.of_bijective (f := (ULift.ringEquiv : ULift.{u} B ≃+* B).symm.toRingHom)
          (ULift.ringEquiv : ULift.{u} B ≃+* B).symm.bijective)

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have smooth_schemeHomLift : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y) [hf : Smooth f], Smooth (schemeHomLift f) := by
    intro X Y f hf
    rw [HasRingHomProperty.iff_exists_appLE (P := @Smooth)
      (RingHom.Smooth.stableUnderComposition.stableUnderCompositionWithLocalizationAway
        RingHom.Smooth.holdsForLocalizationAway).left] at hf ⊢
    intro x
    obtain ⟨U, V, hx, e, hq⟩ := hf (dn X.carrier x)
    have e' : liftOpens V.1 ≤ (schemeHomLift f) ⁻¹ᵁ (liftOpens U.1) := by
      intro y hy
      have hy' : dn X.carrier y ∈ V.1 := (mem_liftOpens (V := V.1)).1 hy
      exact (mem_liftOpens (V := U.1)).2 (e hy')
    refine ⟨⟨liftOpens U.1, isAffineOpen_liftOpens U.2⟩,
      ⟨liftOpens V.1, isAffineOpen_liftOpens V.2⟩, mem_liftOpens.2 hx, e', ?_⟩
    change (Scheme.Hom.appLE (schemeHomLift f) (liftOpens U.1) (liftOpens V.1) e').hom.Smooth
    rw [appLE_schemeHomLift]
    refine (smooth_ringLift_map_iff _).2 ?_
    exact appLE_congr_prop f (fun φ => φ.hom.Smooth) (opensEquiv_liftOpens U.1).symm
      (opensEquiv_liftOpens V.1).symm e _ hq

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have isDominant_schemeHomLift : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y) [inst_7 : IsDominant f], IsDominant (schemeHomLift f) := by
    intro X Y f inst_7
    refine ⟨?_⟩
    have h : DenseRange (f : X → Y) := f.denseRange
    change DenseRange ⇑(schemeHomLift f)
    rw [schemeHomLift_base]
    exact ((pointsHomeo Y).surjective.denseRange.comp h (pointsHomeo Y).continuous).comp
      (pointsHomeo X).symm.surjective.denseRange
        ((pointsHomeo Y).continuous.comp (Scheme.Hom.continuous f))

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have birationalOver_schemeHomLift : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : Y ⟶ X) (hf : Scheme.BirationalOver f (𝟙 X)), Scheme.BirationalOver (schemeHomLift f) (𝟙 (schemeLift X)) := by
    intro X Y f hf
    obtain ⟨W, g, h1, h2, h3, h4⟩ := (birationalOver_id_iff f).1 hf
    refine (birationalOver_id_iff _).2 ⟨schemeLift W, schemeHomLift g, inferInstance,
      isDominant_schemeHomLift g, ?_, ?_⟩
    · have : (schemeHomLift g ≫ schemeHomLift f) = schemeHomLift (g ≫ f) :=
        (schemeLiftFunctor.map_comp g f).symm
      rw [this]; infer_instance
    · have : (schemeHomLift g ≫ schemeHomLift f) = schemeHomLift (g ≫ f) :=
        (schemeLiftFunctor.map_comp g f).symm
      rw [this]; exact isDominant_schemeHomLift _

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have quasiSeparatedSpace_preimage_iff : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y) (V : Y.Opens), QuasiSeparatedSpace ((schemeHomLift f) ⁻¹ᵁ (liftOpens V)) ↔
        QuasiSeparatedSpace (f ⁻¹ᵁ V) := by
    intro X Y f V
    refine (quasiSeparatedSpace_congr ((pointsHomeo X).subtype ?_)).symm
    intro x
    exact (mem_liftOpens (V := V)).symm

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have quasiSeparated_schemeHomLift : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y) [inst_8 : QuasiSeparated f], QuasiSeparated (schemeHomLift f) := by
    intro X Y f inst_8
    let U : Y.affineOpens → (schemeLift Y).affineOpens :=
      fun i => ⟨liftOpens (i.1 : Y.Opens), isAffineOpen_liftOpens i.2⟩
    have hU : (⨆ i, (U i : (schemeLift Y).Opens)) = ⊤ := by
      refine top_le_iff.mp fun y _ => ?_
      obtain ⟨_, ⟨V, hV, rfl⟩, hy, -⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (dn Y.carrier y)) isOpen_univ
      exact Opens.mem_iSup.2 ⟨⟨V, hV⟩, mem_liftOpens.2 hy⟩
    rw [@HasAffineProperty.iff_of_iSup_eq_top _ _ AlgebraicGeometry.instHasAffinePropertyQuasiSeparatedQuasiSeparatedSpaceCarrierCarrierCommRingCat _ _ _ _ U hU]
    intro i
    have hA' : IsAffine (i.1 : Y.Opens).toScheme := i.2
    have h0 : QuasiSeparatedSpace (f ⁻¹ᵁ (i.1 : Y.Opens)) :=
      (@HasAffineProperty.iff_of_isAffine _ _ AlgebraicGeometry.instHasAffinePropertyQuasiSeparatedQuasiSeparatedSpaceCarrierCarrierCommRingCat _ _ (f ∣_ i.1) _).1 inferInstance
    exact (quasiSeparatedSpace_preimage_iff f i.1).2 h0

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  let sL : ∀ {X : Scheme.{0}} (x : schemeLift X), (schemeLift X).presheaf.stalk x ⟶ ringLift.obj (X.presheaf.stalk (dn X.carrier x)) :=
    fun {X : Scheme.{0}} (x : schemeLift X) => 
      stalkLiftHom X.presheaf x

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  haveI isIso_sL : ∀ {X : Scheme.{0}} (x : schemeLift X), IsIso (sL x) := by
    intro X x
    rw [ConcreteCategory.isIso_iff_bijective]
    exact stalkLiftHom_bijective X.presheaf x

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  let up : ∀ {X : Scheme.{0}} (x : schemeLift X) {T : CommRingCat.{max 0 u}} (θ : ringLift.obj (X.presheaf.stalk (dn X.carrier x)) ⟶ T), Spec T ⟶ schemeLift X :=
    fun {X : Scheme.{0}} (x : schemeLift X) {T : CommRingCat.{max 0 u}} (θ : ringLift.obj (X.presheaf.stalk (dn X.carrier x)) ⟶ T) => 
      Spec.map (sL x ≫ θ) ≫ (schemeLift X).fromSpecStalk x

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have up_comp : ∀ {X : Scheme.{0}} (x : schemeLift X) {T : CommRingCat.{max 0 u}} {T' : CommRingCat.{max 0 u}} (θ : ringLift.obj (X.presheaf.stalk (dn X.carrier x)) ⟶ T) (φ : T ⟶ T'), (Spec.map φ ≫ up x θ) = up x (θ ≫ φ) := by
    intro X x T T' θ φ
    simp only [up, ← Category.assoc, ← Spec.map_comp]

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have up_injective : ∀ {X : Scheme.{0}} (x : schemeLift X) {T : CommRingCat.{max 0 u}} {θ : ringLift.obj (X.presheaf.stalk (dn X.carrier x)) ⟶ T} {θ' : ringLift.obj (X.presheaf.stalk (dn X.carrier x)) ⟶ T} (h : up x θ = up x θ'), θ = θ' := by
    intro X x T θ θ' h
    have h1 := (cancel_mono ((schemeLift X).fromSpecStalk x)).1 h
    have h2 := Spec.map_injective h1
    exact (cancel_epi (sL x)).1 h2

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have sL_stalkMap : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y) (x : schemeLift X), ((schemeHomLift f).stalkMap x ≫ sL x) =
        sL ((schemeHomLift f) x) ≫ ringLift.map (f.stalkMap (dn X.carrier x)) := by
    intro X Y f x
    exact
      stalkMap_pshHomLift f.toLRSHom.toHom x

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have up_schemeHomLift : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y) (x : schemeLift X) {T : CommRingCat.{max 0 u}} (θ : ringLift.obj (X.presheaf.stalk (dn X.carrier x)) ⟶ T), (up x θ ≫ schemeHomLift f) =
        up ((schemeHomLift f) x) (ringLift.map (f.stalkMap (dn X.carrier x)) ≫ θ) := by
    intro X Y f x T θ
    unfold up
    rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, ← Spec.map_comp,
      ← Category.assoc, sL_stalkMap, Category.assoc]

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have sL_specializes : ∀ {X : Scheme.{0}} {x : schemeLift X} {y : schemeLift X} (h : x ⤳ y), ((schemeLift X).presheaf.stalkSpecializes h ≫ sL x) =
        sL y ≫ ringLift.map (X.presheaf.stalkSpecializes
          (h.map (pointsHomeo X).symm.continuous)) := by
    intro X x y h
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hU
    rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes]
    have h2 := germ_stalkLiftHom X.presheaf x U (h.mem_open U.2 hU)
    have h3 := germ_stalkLiftHom X.presheaf y U hU
    have h4 := TopCat.Presheaf.germ_stalkSpecializes X.presheaf
      ((mem_opensEquiv X.carrier).2 hU) (h.map (pointsHomeo X).symm.continuous)
    exact h2.trans <| (congrArg ringLift.map h4.symm).trans <|
      (ringLift.map_comp _ _).trans <| (congrArg (CategoryTheory.CategoryStruct.comp · (_)) h3.symm).trans (Category.assoc _ _ _)

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have up_specializes : ∀ {X : Scheme.{0}} {x : schemeLift X} {y : schemeLift X} (h : x ⤳ y) {T : CommRingCat.{max 0 u}} (θ : ringLift.obj (X.presheaf.stalk (dn X.carrier x)) ⟶ T), up x θ = up y (ringLift.map (X.presheaf.stalkSpecializes
          (h.map (pointsHomeo X).symm.continuous)) ≫ θ) := by
    intro X x y h T θ
    unfold up
    rw [← Scheme.SpecMap_stalkSpecializes_fromSpecStalk h, ← Category.assoc, ← Spec.map_comp,
      ← Category.assoc, sL_specializes, Category.assoc]

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have up_closedPoint : ∀ {X : Scheme.{0}} (x : schemeLift X) {T : CommRingCat.{max 0 u}} [inst_9 : IsLocalRing T] (θ : ringLift.obj (X.presheaf.stalk (dn X.carrier x)) ⟶ T) [inst_10 : IsLocalHom θ.hom], up x θ (IsLocalRing.closedPoint T) = x := by
    intro X x T inst_9 θ inst_10
    have : IsLocalHom (sL x ≫ θ).hom := by
      have : IsLocalHom (sL x).hom := isLocalHom_of_isIso _
      exact RingHom.isLocalHom_comp _ _
    show ((schemeLift X).fromSpecStalk x) ((Spec.map (sL x ≫ θ)) (IsLocalRing.closedPoint T)) = x
    rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have eq_up : ∀ {X : Scheme.{0}} {T : CommRingCat.{max 0 u}} [inst_11 : IsLocalRing T] (i : Spec T ⟶ schemeLift X), i = up (i (IsLocalRing.closedPoint T))
        (inv (sL (i (IsLocalRing.closedPoint T))) ≫ Scheme.stalkClosedPointTo i) := by
    intro X T inst_11 i
    unfold up
    rw [IsIso.hom_inv_id_assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  haveI isLocalHom_eq_up : ∀ {X : Scheme.{0}} {T : CommRingCat.{max 0 u}} [inst_12 : IsLocalRing T] (i : Spec T ⟶ schemeLift X), IsLocalHom (inv (sL (i (IsLocalRing.closedPoint T))) ≫ Scheme.stalkClosedPointTo i).hom := by
    intro X T inst_12 i
    have h1 : IsLocalHom (inv (sL (i (IsLocalRing.closedPoint T)))).hom := isLocalHom_of_isIso _
    have h2 : IsLocalHom (Scheme.stalkClosedPointTo i).hom := Scheme.isLocalHom_stalkClosedPointTo i
    exact RingHom.isLocalHom_comp _ _

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have up_transfer : ∀ {X : Scheme.{0}} {T0 : CommRingCat.{0}} [inst_13 : IsLocalRing T0] {x : schemeLift X} {y : schemeLift X} (A : X.presheaf.stalk (dn X.carrier x) ⟶ T0) (B : X.presheaf.stalk (dn X.carrier y) ⟶ T0) [inst_14 : IsLocalHom B.hom] (h : (Spec.map A ≫ X.fromSpecStalk (dn X.carrier x)) = Spec.map B ≫ X.fromSpecStalk (dn X.carrier y)) {T : CommRingCat.{max 0 u}} (ι : ringLift.obj T0 ⟶ T), up x (ringLift.map A ≫ ι) = up y (ringLift.map B ≫ ι) := by
    intro X T0 inst_13 x y A B inst_14 h T ι
    obtain ⟨hy, hAB⟩ := down_eq_specializes A B h
    have hy' : y ⤳ x := hy.map (pointsHomeo X).continuous
    rw [up_specializes hy' (ringLift.map B ≫ ι), hAB, ringLift.map_comp, Category.assoc]

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have up_reflect : ∀ {X : Scheme.{0}} {T0 : CommRingCat.{0}} {x : schemeLift X} {y : schemeLift X} (A : X.presheaf.stalk (dn X.carrier x) ⟶ T0) (B : X.presheaf.stalk (dn X.carrier y) ⟶ T0) {T : CommRingCat.{max 0 u}} [inst_15 : IsLocalRing T] (ι : ringLift.obj T0 ⟶ T) [hB : IsLocalHom (ringLift.map B ≫ ι).hom] (hι : Function.Injective ι) (h : up x (ringLift.map A ≫ ι) = up y (ringLift.map B ≫ ι)), (Spec.map A ≫ X.fromSpecStalk (dn X.carrier x)) = Spec.map B ≫ X.fromSpecStalk (dn X.carrier y) := by
    intro X T0 x y A B T inst_15 ι hB hι h
    have e := congrArg (fun g : Spec T ⟶ schemeLift X => g (IsLocalRing.closedPoint T)) h
    simp only at e
    rw [up_closedPoint y (ringLift.map B ≫ ι)] at e
    have hyx : y ⤳ x := by
      have := specializes_of_mem_range (sL x ≫ ringLift.map A ≫ ι) (IsLocalRing.closedPoint T)
      have e' : up x (ringLift.map A ≫ ι) (IsLocalRing.closedPoint T) = y := e
      unfold up at e'
      rw [e'] at this
      exact this
    rw [up_specializes hyx (ringLift.map B ≫ ι)] at h
    have h2 := up_injective x h
    have hy0 : dn X.carrier y ⤳ dn X.carrier x := hyx.map (pointsHomeo X).symm.continuous
    have hAB : A = X.presheaf.stalkSpecializes hy0 ≫ B := by
      ext a
      have := congrArg (fun g => g.hom (ULift.up a)) h2
      exact congrArg ULift.down (hι this)
    rw [hAB, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  let liftHom : ∀ {A : Type 0} [inst_16 : CommRing A] {T : CommRingCat.{max 0 u}} (ι : A →+* T), ringLift.obj (CommRingCat.of A) ⟶ T :=
    fun {A : Type 0} [inst_16 : CommRing A] {T : CommRingCat.{max 0 u}} (ι : A →+* T) => 
      CommRingCat.ofHom (ι.comp (ULift.ringEquiv : ULift.{u} A ≃+* A).toRingHom)

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have ringLift_map_liftHom : ∀ {B : CommRingCat.{0}} {A : Type 0} [inst_17 : CommRing A] {T : CommRingCat.{max 0 u}} (θ : B →+* A) (ι : A →+* T), (ringLift.map (CommRingCat.ofHom θ) ≫ liftHom ι) =
        CommRingCat.ofHom ((ι.comp θ).comp (ULift.ringEquiv : ULift.{u} B ≃+* B).toRingHom) := by
    intro B A inst_17 T θ ι
    exact rfl

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have existence_schemeHomLift : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y) (hf : ValuativeCriterion.Existence f), ValuativeCriterion.Existence (schemeHomLift f) := by
    intro X Y f hf
    intro S
    let TK : CommRingCat.{max 0 u} := CommRingCat.of S.K
    let TR : CommRingCat.{max 0 u} := CommRingCat.of S.R
    let x := S.i₁ (IsLocalRing.closedPoint TK)
    let y := S.i₂ (IsLocalRing.closedPoint TR)
    let θK := inv (sL x) ≫ Scheme.stalkClosedPointTo S.i₁
    let θR := inv (sL y) ≫ Scheme.stalkClosedPointTo S.i₂
    have hi₁ : S.i₁ = up x θK := eq_up S.i₁
    have hi₂ : S.i₂ = up y θR := eq_up S.i₂
    have hθK : IsLocalHom θK.hom := isLocalHom_eq_up S.i₁
    have hθR : IsLocalHom θR.hom := isLocalHom_eq_up S.i₂
    -- the small subfield
    let OX := X.presheaf.stalk (dn X.carrier x)
    let OY := Y.presheaf.stalk (dn Y.carrier y)
    let g : OX ⊕ OY → S.K := Sum.elim (fun a => θK.hom (ULift.up a))
      (fun b => algebraMap S.R S.K (θR.hom (ULift.up b)))
    haveI : Small.{0} (Subfield.closure (Set.range g)) := small_subfield_closure_range g
    obtain ⟨R0, K0, _, _, _, _, _, _, ιR, ιK, ιR_inj, ιK_inj, ιR_loc, hcomm, hrangeK, hrangeR⟩ :=
      exists_small_valuation (R := S.R) (K := S.K) (Subfield.closure (Set.range g))
    obtain ⟨θK0, hθK0⟩ := exists_factor ιK ιK_inj
      (θK.hom.comp (ULift.ringEquiv : ULift.{u} OX ≃+* OX).symm.toRingHom) (fun a => by
        rw [hrangeK]; exact Subfield.subset_closure ⟨Sum.inl a, rfl⟩)
    obtain ⟨θR0, hθR0⟩ := exists_factor ιR ιR_inj
      (θR.hom.comp (ULift.ringEquiv : ULift.{u} OY ≃+* OY).symm.toRingHom) (fun b =>
        hrangeR _ (Subfield.subset_closure ⟨Sum.inr b, rfl⟩))
    let A0K : OX ⟶ CommRingCat.of K0 := CommRingCat.ofHom θK0
    let A0R : OY ⟶ CommRingCat.of R0 := CommRingCat.ofHom θR0
    let ιK' : ringLift.obj (CommRingCat.of K0) ⟶ TK := liftHom ιK
    let ιR' : ringLift.obj (CommRingCat.of R0) ⟶ TR := liftHom ιR
    have eK : θK = ringLift.map A0K ≫ ιK' := by
      ext ⟨a⟩
      exact (hθK0 a).symm
    have eR : θR = ringLift.map A0R ≫ ιR' := by
      ext ⟨a⟩
      exact (hθR0 a).symm
    have eAlg : (ιR' ≫ CommRingCat.ofHom (algebraMap S.R S.K)) =
        ringLift.map (CommRingCat.ofHom (algebraMap R0 K0)) ≫ ιK' := by
      ext ⟨a⟩
      exact (congrArg (· a) hcomm).symm
    have hA0K : IsLocalHom A0K.hom :=
      isLocalHom_of_factor θK0 ιK θK.hom (ULift.ringEquiv : ULift.{u} OX ≃+* OX).symm hθK0
    have hA0R : IsLocalHom A0R.hom :=
      isLocalHom_of_factor θR0 ιR θR.hom (ULift.ringEquiv : ULift.{u} OY ≃+* OY).symm hθR0
    have ιK'_inj : Function.Injective ιK'.hom := by
      intro a b h
      exact ULift.ext _ _ (ιK_inj h)
    let xF := (schemeHomLift f) x
    let i₁0 : Spec (CommRingCat.of K0) ⟶ X := Spec.map A0K ≫ X.fromSpecStalk (dn X.carrier x)
    let i₂0 : Spec (CommRingCat.of R0) ⟶ Y := Spec.map A0R ≫ Y.fromSpecStalk (dn Y.carrier y)
    have hw0 : (i₁0 ≫ f) = Spec.map (CommRingCat.ofHom (algebraMap R0 K0)) ≫ i₂0 := by
      have e1 : (ringLift.map (f.stalkMap (dn X.carrier x) ≫ A0K) ≫ ιK') =
          ringLift.map (f.stalkMap (dn X.carrier x)) ≫ θK := by
        rw [eK, ringLift.map_comp, Category.assoc]
      have hloc : IsLocalHom (ringLift.map (f.stalkMap (dn X.carrier x) ≫ A0K) ≫ ιK').hom := by
        rw [e1]
        have : IsLocalHom (ringLift.map (f.stalkMap (dn X.carrier x))).hom :=
          isLocalHom_ringLift_map _
        exact RingHom.isLocalHom_comp _ _
      have h1 : (S.i₁ ≫ schemeHomLift f) =
          up xF (ringLift.map (f.stalkMap (dn X.carrier x) ≫ A0K) ≫ ιK') := by
        rw [hi₁, up_schemeHomLift]
        exact congrArg (up xF) e1.symm
      have h2 : (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ S.i₂) =
          up y (ringLift.map (A0R ≫ CommRingCat.ofHom (algebraMap R0 K0)) ≫ ιK') := by
        rw [hi₂, up_comp, eR, Category.assoc, eAlg, ringLift.map_comp, Category.assoc]
      have key := up_reflect (X := Y) (x := y) (y := xF)
        (A0R ≫ CommRingCat.ofHom (algebraMap R0 K0)) (f.stalkMap (dn X.carrier x) ≫ A0K) ιK'
        (hB := hloc) ιK'_inj (h2.symm.trans (S.commSq.w.symm.trans h1))
      show ((Spec.map A0K ≫ X.fromSpecStalk (dn X.carrier x)) ≫ f) =
        Spec.map (CommRingCat.ofHom (algebraMap R0 K0)) ≫ Spec.map A0R ≫
          Y.fromSpecStalk (dn Y.carrier y)
      rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc,
        ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
      exact key.symm
    let S0 : ValuativeCommSq f :=
      { R := R0, K := K0, i₁ := i₁0, i₂ := i₂0, commSq := ⟨hw0⟩ }
    obtain ⟨⟨⟨l0, hl1, hl2⟩⟩⟩ := hf S0
    let x1 := l0 (IsLocalRing.closedPoint (CommRingCat.of R0))
    let θ1 := Scheme.stalkClosedPointTo l0
    have hl0 : l0 = Spec.map θ1 ≫ X.fromSpecStalk x1 :=
      (Scheme.Spec_stalkClosedPointTo_fromSpecStalk l0).symm
    let x1' : schemeLift X := pointsHomeo X x1
    let l : Spec TR ⟶ schemeLift X := up x1' (ringLift.map θ1 ≫ ιR')
    refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
    · have H : (Spec.map (θ1 ≫ CommRingCat.ofHom (algebraMap R0 K0)) ≫ X.fromSpecStalk (dn X.carrier x1')) =
          Spec.map A0K ≫ X.fromSpecStalk (dn X.carrier x) := by
        have := hl1
        rw [hl0] at this
        rw [Spec.map_comp]
        exact (Category.assoc _ _ _).trans this
      have T := up_transfer (X := X) (x := x1') (y := x) (θ1 ≫ CommRingCat.ofHom (algebraMap R0 K0))
        A0K H ιK'
      exact (up_comp x1' _ _).trans <| (congrArg (up x1') ((Category.assoc _ _ _).trans
        ((congrArg (CategoryTheory.CategoryStruct.comp (ringLift.map θ1) ·) eAlg).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (CategoryTheory.CategoryStruct.comp · (ιK')) (ringLift.map_comp θ1 _).symm))))).trans <|
        T.trans ((congrArg (up x) eK.symm).trans hi₁.symm)
    · have H : (Spec.map (f.stalkMap x1 ≫ θ1) ≫ Y.fromSpecStalk (dn Y.carrier ((schemeHomLift f) x1'))) =
          Spec.map A0R ≫ Y.fromSpecStalk (dn Y.carrier y) := by
        have := hl2
        rw [hl0] at this
        rw [Spec.map_comp]
        exact (Category.assoc _ _ _).trans ((congrArg (CategoryTheory.CategoryStruct.comp (Spec.map θ1) ·)
          (Scheme.SpecMap_stalkMap_fromSpecStalk f (x := x1))).trans
            ((Category.assoc _ _ _).symm.trans this))
      have T := up_transfer (X := Y) (x := (schemeHomLift f) x1') (y := y) (f.stalkMap x1 ≫ θ1)
        A0R H ιR'
      exact (up_schemeHomLift f x1' _).trans <| (congrArg (up ((schemeHomLift f) x1'))
        ((Category.assoc _ _ _).symm.trans (congrArg (CategoryTheory.CategoryStruct.comp · (ιR')) (ringLift.map_comp _ _).symm))).trans <|
        T.trans ((congrArg (up y) eR.symm).trans hi₂.symm)

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have uniqueness_schemeHomLift : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y) (hf : ValuativeCriterion.Uniqueness f), ValuativeCriterion.Uniqueness (schemeHomLift f) := by
    intro X Y f hf
    intro S
    refine ⟨fun L L' => ?_⟩
    let TK : CommRingCat.{max 0 u} := CommRingCat.of S.K
    let TR : CommRingCat.{max 0 u} := CommRingCat.of S.R
    let x := S.i₁ (IsLocalRing.closedPoint TK)
    let y := S.i₂ (IsLocalRing.closedPoint TR)
    let θK := inv (sL x) ≫ Scheme.stalkClosedPointTo S.i₁
    let θR := inv (sL y) ≫ Scheme.stalkClosedPointTo S.i₂
    have hi₁ : S.i₁ = up x θK := eq_up S.i₁
    have hi₂ : S.i₂ = up y θR := eq_up S.i₂
    have hθK : IsLocalHom θK.hom := isLocalHom_eq_up S.i₁
    have hθR : IsLocalHom θR.hom := isLocalHom_eq_up S.i₂
    let x1 := L.l (IsLocalRing.closedPoint TR)
    let x2 := L'.l (IsLocalRing.closedPoint TR)
    let θ1 := inv (sL x1) ≫ Scheme.stalkClosedPointTo L.l
    let θ2 := inv (sL x2) ≫ Scheme.stalkClosedPointTo L'.l
    have hθ1 : IsLocalHom θ1.hom := isLocalHom_eq_up L.l
    have hθ2 : IsLocalHom θ2.hom := isLocalHom_eq_up L'.l
    have hL1 : L.l = up x1 θ1 := eq_up L.l
    have hL2 : L'.l = up x2 θ2 := eq_up L'.l
    -- the small subfield
    let OX := X.presheaf.stalk (dn X.carrier x)
    let OY := Y.presheaf.stalk (dn Y.carrier y)
    let O1 := X.presheaf.stalk (dn X.carrier x1)
    let O2 := X.presheaf.stalk (dn X.carrier x2)
    let g : OX ⊕ OY ⊕ O1 ⊕ O2 → S.K := Sum.elim (fun a => θK.hom (ULift.up a))
      (Sum.elim (fun b => algebraMap S.R S.K (θR.hom (ULift.up b)))
        (Sum.elim (fun c => algebraMap S.R S.K (θ1.hom (ULift.up c)))
          (fun d => algebraMap S.R S.K (θ2.hom (ULift.up d)))))
    haveI : Small.{0} (Subfield.closure (Set.range g)) := small_subfield_closure_range g
    obtain ⟨R0, K0, _, _, _, _, _, _, ιR, ιK, ιR_inj, ιK_inj, ιR_loc, hcomm, hrangeK, hrangeR⟩ :=
      exists_small_valuation (R := S.R) (K := S.K) (Subfield.closure (Set.range g))
    obtain ⟨θK0, hθK0⟩ := exists_factor ιK ιK_inj
      (θK.hom.comp (ULift.ringEquiv : ULift.{u} OX ≃+* OX).symm.toRingHom) (fun a => by
        rw [hrangeK]; exact Subfield.subset_closure ⟨Sum.inl a, rfl⟩)
    obtain ⟨θR0, hθR0⟩ := exists_factor ιR ιR_inj
      (θR.hom.comp (ULift.ringEquiv : ULift.{u} OY ≃+* OY).symm.toRingHom) (fun b =>
        hrangeR _ (Subfield.subset_closure ⟨Sum.inr (Sum.inl b), rfl⟩))
    obtain ⟨θ10, hθ10⟩ := exists_factor ιR ιR_inj
      (θ1.hom.comp (ULift.ringEquiv : ULift.{u} O1 ≃+* O1).symm.toRingHom) (fun c =>
        hrangeR _ (Subfield.subset_closure ⟨Sum.inr (Sum.inr (Sum.inl c)), rfl⟩))
    obtain ⟨θ20, hθ20⟩ := exists_factor ιR ιR_inj
      (θ2.hom.comp (ULift.ringEquiv : ULift.{u} O2 ≃+* O2).symm.toRingHom) (fun d =>
        hrangeR _ (Subfield.subset_closure ⟨Sum.inr (Sum.inr (Sum.inr d)), rfl⟩))
    let A0K : OX ⟶ CommRingCat.of K0 := CommRingCat.ofHom θK0
    let A0R : OY ⟶ CommRingCat.of R0 := CommRingCat.ofHom θR0
    let ιK' : ringLift.obj (CommRingCat.of K0) ⟶ TK := liftHom ιK
    let ιR' : ringLift.obj (CommRingCat.of R0) ⟶ TR := liftHom ιR
    have eK : θK = ringLift.map A0K ≫ ιK' := by
      ext ⟨a⟩
      exact (hθK0 a).symm
    have eR : θR = ringLift.map A0R ≫ ιR' := by
      ext ⟨a⟩
      exact (hθR0 a).symm
    let B1 : O1 ⟶ CommRingCat.of R0 := CommRingCat.ofHom θ10
    let B2 : O2 ⟶ CommRingCat.of R0 := CommRingCat.ofHom θ20
    have e1' : θ1 = ringLift.map B1 ≫ ιR' := by
      ext ⟨a⟩
      exact (hθ10 a).symm
    have e2' : θ2 = ringLift.map B2 ≫ ιR' := by
      ext ⟨a⟩
      exact (hθ20 a).symm
    have eAlg : (ιR' ≫ CommRingCat.ofHom (algebraMap S.R S.K)) =
        ringLift.map (CommRingCat.ofHom (algebraMap R0 K0)) ≫ ιK' := by
      ext ⟨a⟩
      exact (congrArg (· a) hcomm).symm
    have hA0K : IsLocalHom A0K.hom :=
      isLocalHom_of_factor θK0 ιK θK.hom (ULift.ringEquiv : ULift.{u} OX ≃+* OX).symm hθK0
    have hA0R : IsLocalHom A0R.hom :=
      isLocalHom_of_factor θR0 ιR θR.hom (ULift.ringEquiv : ULift.{u} OY ≃+* OY).symm hθR0
    have ιK'_inj : Function.Injective ιK'.hom := by
      intro a b h
      exact ULift.ext _ _ (ιK_inj h)
    let xF := (schemeHomLift f) x
    let i₁0 : Spec (CommRingCat.of K0) ⟶ X := Spec.map A0K ≫ X.fromSpecStalk (dn X.carrier x)
    let i₂0 : Spec (CommRingCat.of R0) ⟶ Y := Spec.map A0R ≫ Y.fromSpecStalk (dn Y.carrier y)
    have hw0 : (i₁0 ≫ f) = Spec.map (CommRingCat.ofHom (algebraMap R0 K0)) ≫ i₂0 := by
      have e1 : (ringLift.map (f.stalkMap (dn X.carrier x) ≫ A0K) ≫ ιK') =
          ringLift.map (f.stalkMap (dn X.carrier x)) ≫ θK := by
        rw [eK, ringLift.map_comp, Category.assoc]
      have hloc : IsLocalHom (ringLift.map (f.stalkMap (dn X.carrier x) ≫ A0K) ≫ ιK').hom := by
        rw [e1]
        have : IsLocalHom (ringLift.map (f.stalkMap (dn X.carrier x))).hom :=
          isLocalHom_ringLift_map _
        exact RingHom.isLocalHom_comp _ _
      have h1 : (S.i₁ ≫ schemeHomLift f) =
          up xF (ringLift.map (f.stalkMap (dn X.carrier x) ≫ A0K) ≫ ιK') := by
        rw [hi₁, up_schemeHomLift]
        exact congrArg (up xF) e1.symm
      have h2 : (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ S.i₂) =
          up y (ringLift.map (A0R ≫ CommRingCat.ofHom (algebraMap R0 K0)) ≫ ιK') := by
        rw [hi₂, up_comp, eR, Category.assoc, eAlg, ringLift.map_comp, Category.assoc]
      have key := up_reflect (X := Y) (x := y) (y := xF)
        (A0R ≫ CommRingCat.ofHom (algebraMap R0 K0)) (f.stalkMap (dn X.carrier x) ≫ A0K) ιK'
        (hB := hloc) ιK'_inj (h2.symm.trans (S.commSq.w.symm.trans h1))
      show ((Spec.map A0K ≫ X.fromSpecStalk (dn X.carrier x)) ≫ f) =
        Spec.map (CommRingCat.ofHom (algebraMap R0 K0)) ≫ Spec.map A0R ≫
          Y.fromSpecStalk (dn Y.carrier y)
      rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc,
        ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
      exact key.symm
    let S0 : ValuativeCommSq f :=
      { R := R0, K := K0, i₁ := i₁0, i₂ := i₂0, commSq := ⟨hw0⟩ }
    have ιR'_inj : Function.Injective ιR'.hom := by
      intro a b h
      exact ULift.ext _ _ (ιR_inj h)
    -- the small lifts
    let small_lift : ∀ (z : schemeLift X) (B : X.presheaf.stalk (dn X.carrier z) ⟶ CommRingCat.of R0)
        (hz : (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ up z (ringLift.map B ≫ ιR')) = S.i₁)
        (hz' : (up z (ringLift.map B ≫ ιR') ≫ schemeHomLift f) = S.i₂),
        S0.commSq.LiftStruct := by
      intro z B hz hz'
      refine ⟨Spec.map B ≫ X.fromSpecStalk (dn X.carrier z), ?_, ?_⟩
      · have h := (congrArg (up z) ((Category.assoc _ _ _).trans
          ((congrArg (CategoryTheory.CategoryStruct.comp (ringLift.map B) ·) eAlg).trans ((Category.assoc _ _ _).symm.trans
            (congrArg (CategoryTheory.CategoryStruct.comp · (ιK')) (ringLift.map_comp B _).symm))))).symm.trans <|
          (up_comp z _ _).symm.trans (hz.trans ((hi₁.trans (congrArg (up x) eK))))
        have hloc : IsLocalHom (ringLift.map A0K ≫ ιK').hom := by rw [← eK]; exact hθK
        have := up_reflect (X := X) (x := z) (y := x) (B ≫ CommRingCat.ofHom (algebraMap R0 K0)) A0K ιK'
          (hB := hloc) ιK'_inj h
        show (Spec.map (CommRingCat.ofHom (algebraMap R0 K0)) ≫ Spec.map B ≫ X.fromSpecStalk (dn X.carrier z)) =
          Spec.map A0K ≫ X.fromSpecStalk (dn X.carrier x)
        rw [← Category.assoc, ← Spec.map_comp]
        exact this
      · have h := (congrArg (up ((schemeHomLift f) z))
          ((Category.assoc _ _ _).symm.trans (congrArg (CategoryTheory.CategoryStruct.comp · (ιR')) (ringLift.map_comp _ _).symm))).symm.trans <|
          (up_schemeHomLift f z _).symm.trans (hz'.trans ((hi₂.trans (congrArg (up y) eR))))
        have hloc : IsLocalHom (ringLift.map A0R ≫ ιR').hom := by rw [← eR]; exact hθR
        have := up_reflect (X := Y) (x := (schemeHomLift f) z) (y := y)
          (f.stalkMap (dn X.carrier z) ≫ B) A0R ιR' (hB := hloc) ιR'_inj h
        show ((Spec.map B ≫ X.fromSpecStalk (dn X.carrier z)) ≫ f) =
          Spec.map A0R ≫ Y.fromSpecStalk (dn Y.carrier y)
        rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, ← Spec.map_comp]
        exact this
    have hz1 : (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ up x1 (ringLift.map B1 ≫ ιR')) = S.i₁ := by
      rw [← e1', ← hL1]; exact L.fac_left
    have hz1' : (up x1 (ringLift.map B1 ≫ ιR') ≫ schemeHomLift f) = S.i₂ := by
      rw [← e1', ← hL1]; exact L.fac_right
    have hz2 : (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ up x2 (ringLift.map B2 ≫ ιR')) = S.i₁ := by
      rw [← e2', ← hL2]; exact L'.fac_left
    have hz2' : (up x2 (ringLift.map B2 ≫ ιR') ≫ schemeHomLift f) = S.i₂ := by
      rw [← e2', ← hL2]; exact L'.fac_right
    have heq : (Spec.map B1 ≫ X.fromSpecStalk (dn X.carrier x1)) =
        Spec.map B2 ≫ X.fromSpecStalk (dn X.carrier x2) := congrArg CategoryTheory.CommSq.LiftStruct.l
      (@Subsingleton.elim _ (hf S0) (small_lift x1 B1 hz1 hz1') (small_lift x2 B2 hz2 hz2'))
    have hB1 : IsLocalHom B1.hom :=
      isLocalHom_of_factor θ10 ιR θ1.hom (ULift.ringEquiv : ULift.{u} O1 ≃+* O1).symm hθ10
    have hB2 : IsLocalHom B2.hom :=
      isLocalHom_of_factor θ20 ιR θ2.hom (ULift.ringEquiv : ULift.{u} O2 ≃+* O2).symm hθ20
    have T := up_transfer (X := X) (x := x1) (y := x2) B1 B2 heq ιR'
    apply CategoryTheory.CommSq.LiftStruct.ext
    rw [hL1, hL2, e1', e2']
    exact T

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have isProper_schemeHomLift : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y) [inst_18 : IsProper f], IsProper (schemeHomLift f) := by
    intro X Y f inst_18
    have hE : (ValuativeCriterion.Existence ⊓ @QuasiCompact) f := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    have hU : ValuativeCriterion.Uniqueness f := IsSeparated.valuativeCriterion f
    haveI : QuasiCompact (schemeHomLift f) := (quasiCompact_schemeHomLift_iff f).2 inferInstance
    haveI : QuasiSeparated (schemeHomLift f) := quasiSeparated_schemeHomLift f
    haveI : LocallyOfFiniteType (schemeHomLift f) := locallyOfFiniteType_schemeHomLift f
    exact IsProper.of_valuativeCriterion _ (ValuativeCriterion.iff.2
      ⟨existence_schemeHomLift f hE.1, uniqueness_schemeHomLift f hU⟩)

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have isSeparated_schemeHomLift : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y) [inst_19 : IsSeparated f], IsSeparated (schemeHomLift f) := by
    intro X Y f inst_19
    haveI : QuasiSeparated (schemeHomLift f) := quasiSeparated_schemeHomLift f
    exact IsSeparated.of_valuativeCriterion _
      (uniqueness_schemeHomLift f (IsSeparated.valuativeCriterion f))

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have hasRes_schemeHomLift : ∀ {S : Scheme.{0}} {X : Scheme.{0}} (sX : X ⟶ S) (h : AlgebraicGeometry.Scheme.HasResolution sX), AlgebraicGeometry.Scheme.HasResolution (schemeHomLift sX) := by
    intro S X sX h
    obtain ⟨Y, f, h1, h2, h3, h4⟩ := h
    refine ⟨schemeLift Y, schemeHomLift f, inferInstance, isProper_schemeHomLift f, ?_,
      birationalOver_schemeHomLift f h4⟩
    have e : (schemeHomLift f ≫ schemeHomLift sX) = schemeHomLift (f ≫ sX) :=
      (schemeLiftFunctor.map_comp f sX).symm
    rw [e]
    exact smooth_schemeHomLift (f ≫ sX)

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  let gammaLiftIso : ∀ (Z : Scheme.{0}), Γ(schemeLift Z, ⊤) ≅ ringLift.obj Γ(Z, ⊤) :=
    fun (Z : Scheme.{0}) => 
      ringLift.mapIso (Z.presheaf.mapIso (eqToIso (opensEquiv_top Z.carrier)).op)

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  let liftIsoSpec : ∀ (Z : Scheme.{0}) [inst_20 : IsAffine Z], schemeLift Z ≅ Spec (ringLift.obj Γ(Z, ⊤)) :=
    fun (Z : Scheme.{0}) [inst_20 : IsAffine Z] => 
      (schemeLift Z).isoSpec ≪≫ Scheme.Spec.mapIso (gammaLiftIso Z).symm.op

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have appTop_schemeHomLift_gammaLiftIso : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y), ((schemeHomLift f).appTop ≫ (gammaLiftIso X).hom) =
        (gammaLiftIso Y).hom ≫ ringLift.map f.appTop := by
    intro X Y f
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, appLE_schemeHomLift]
    simp only [gammaLiftIso, Functor.mapIso_hom]
    refine ((ringLift.map_comp _ _).symm).trans (Eq.trans ?_ (ringLift.map_comp _ _))
    congr 1
    erw [Scheme.Hom.appLE_map, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE]
    rfl

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have schemeHomLift_liftIsoSpec : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} [inst_21 : IsAffine X] [inst_22 : IsAffine Y] (f : X ⟶ Y), (schemeHomLift f ≫ (liftIsoSpec Y).hom) =
        (liftIsoSpec X).hom ≫ Spec.map (ringLift.map f.appTop) := by
    intro X Y inst_21 inst_22 f
    simp only [liftIsoSpec, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom,
      Scheme.Spec_map, Quiver.Hom.unop_op]
    rw [← Scheme.isoSpec_hom_naturality_assoc, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    rw [Iso.inv_comp_eq, ← Category.assoc, ← appTop_schemeHomLift_gammaLiftIso, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry Topology in
  have bijective_of_ringLift_map : ∀ {A : CommRingCat.{0}} {B : CommRingCat.{0}} (φ : A ⟶ B) (h : Function.Bijective (ringLift.map φ).hom), Function.Bijective φ.hom := by
    intro A B φ h
    rw [ringLift_map_hom_eq] at h
    have e1 : (φ.hom : A → B) = (ULift.ringEquiv : ULift.{u} B ≃+* B) ∘
        ((ULift.ringEquiv : ULift.{u} B ≃+* B).symm.toRingHom.comp
          (φ.hom.comp (ULift.ringEquiv : ULift.{u} A ≃+* A).toRingHom)) ∘
          (ULift.ringEquiv : ULift.{u} A ≃+* A).symm := by
      funext a; simp
    rw [e1]
    exact (ULift.ringEquiv.bijective.comp h).comp ULift.ringEquiv.symm.bijective

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry Topology in
  have isOpenImmersion_of_schemeHomLift : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y) [inst_23 : IsOpenImmersion (schemeHomLift f)], IsOpenImmersion f := by
    intro X Y f inst_23
    have hb : IsOpenEmbedding (schemeHomLift f) := (schemeHomLift f).isOpenEmbedding
    rw [schemeHomLift_base] at hb
    have hb' : IsOpenEmbedding f := by
      have := ((pointsHomeo Y).symm.isOpenEmbedding.comp hb).comp
        (pointsHomeo X).isOpenEmbedding
      convert this using 1
      funext x
      simp
    have key : ∀ x' : schemeLift X, IsIso (f.stalkMap (dn X.carrier x')) := by
      intro x'
      have h := sL_stalkMap f x'
      haveI h2 : IsIso (sL ((schemeHomLift f) x') ≫
          ringLift.map (f.stalkMap (dn X.carrier x'))) := by
        haveI := isIso_sL (X := Y) ((schemeHomLift f) x')
        rw [← h]; infer_instance
      haveI i1 : IsIso (sL ((schemeHomLift f) x')) := isIso_sL (X := Y) _
      have h1 : IsIso (ringLift.map (f.stalkMap (dn X.carrier x'))) :=
        @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ i1 h2
      rw [ConcreteCategory.isIso_iff_bijective] at h1
      rw [ConcreteCategory.isIso_iff_bijective]
      exact bijective_of_ringLift_map _ h1
    have hst : ∀ x, IsIso (f.stalkMap x) := by
      intro x
      obtain ⟨x', rfl⟩ : ∃ x' : schemeLift X, dn X.carrier x' = x :=
        ⟨pointsHomeo X x, (pointsHomeo X).symm_apply_apply x⟩
      exact key x'
    exact IsOpenImmersion.of_isIso_stalkMap f hb'

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have quasiSeparated_of_schemeHomLift : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y) [inst_24 : QuasiSeparated (schemeHomLift f)], QuasiSeparated f := by
    intro X Y f inst_24
    rw [@HasAffineProperty.iff_of_iSup_eq_top _ _ AlgebraicGeometry.instHasAffinePropertyQuasiSeparatedQuasiSeparatedSpaceCarrierCarrierCommRingCat _ _ _ _ (fun i : Y.affineOpens => i)
      (iSup_affineOpens_eq_top Y)]
    intro i
    have hA : IsAffineOpen (liftOpens (i.1 : Y.Opens)) := isAffineOpen_liftOpens i.2
    have : IsAffine (liftOpens (i.1 : Y.Opens)).toScheme := hA
    have h0 : QuasiSeparatedSpace ((schemeHomLift f) ⁻¹ᵁ (liftOpens (i.1 : Y.Opens))) :=
      (@HasAffineProperty.iff_of_isAffine _ _ AlgebraicGeometry.instHasAffinePropertyQuasiSeparatedQuasiSeparatedSpaceCarrierCarrierCommRingCat _ _
        (schemeHomLift f ∣_ liftOpens (i.1 : Y.Opens)) _).1 inferInstance
    exact (quasiSeparatedSpace_preimage_iff f i.1).1 h0

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift in
  haveI ulift_isDomain : ∀ (R : Type 0) [inst_25 : CommRing R] [inst_26 : IsDomain R], IsDomain (ULift.{u} R) := by
    intro R inst_25 inst_26
    exact
      Function.Injective.isDomain (ULift.ringEquiv : ULift.{u} R ≃+* R).toRingHom
        ULift.ringEquiv.injective

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift in
  haveI ulift_valuationRing : ∀ (R : Type 0) [inst_27 : CommRing R] [inst_28 : IsDomain R] [inst_29 : ValuationRing R], ValuationRing (ULift.{u} R) := by
    intro R inst_27 inst_28 inst_29
    refine ValuationRing.iff_dvd_total.mpr ⟨fun a b => ?_⟩
    rcases (ValuationRing.iff_dvd_total.mp (inferInstance : ValuationRing R)).total a.down b.down with
      ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨ULift.up c, ULift.ext _ _ hc⟩
    · exact Or.inr ⟨ULift.up c, ULift.ext _ _ hc⟩

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift in
  let uliftAlgebra : ∀ (R : Type 0) [inst_30 : CommRing R] (K : Type 0) [inst_31 : Field K] [inst_32 : Algebra R K], Algebra (ULift.{u} R) (ULift.{u} K) :=
    fun (R : Type 0) [inst_30 : CommRing R] (K : Type 0) [inst_31 : Field K] [inst_32 : Algebra R K] => 
      (ringLift.map (CommRingCat.ofHom (algebraMap R K))).hom.toAlgebra

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift in
  have uliftAlgebra_algebraMap : ∀ (R : Type 0) [inst_33 : CommRing R] [inst_34 : IsDomain R] (K : Type 0) [inst_35 : Field K] [inst_36 : Algebra R K] (a : ULift.{u} R), @algebraMap _ _ _ _ (uliftAlgebra R K : Algebra (ULift.{u} R) (ULift.{u} K)) a = ULift.up (algebraMap R K a.down) := by
    intro R inst_33 inst_34 K inst_35 inst_36 a
    exact rfl

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift in
  have ulift_isFractionRing : ∀ (R : Type 0) [inst_37 : CommRing R] [inst_38 : IsDomain R] (K : Type 0) [inst_39 : Field K] [inst_40 : Algebra R K] [inst_41 : IsFractionRing R K], @IsFractionRing (ULift.{u} R) _ (ULift.{u} K) _ (uliftAlgebra R K : Algebra (ULift.{u} R) (ULift.{u} K)) := by
    intro R inst_37 inst_38 K inst_39 inst_40 inst_41
    letI : Algebra (ULift.{u} R) (ULift.{u} K) := uliftAlgebra R K
    have hinj : Function.Injective (algebraMap (ULift.{u} R) (ULift.{u} K)) := by
      intro a b h
      have h' : algebraMap R K a.down = algebraMap R K b.down := congrArg ULift.down h
      exact ULift.ext _ _ (IsFractionRing.injective R K h')
    rw [IsFractionRing, isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} h => ⟨1, by rw [hinj h]⟩⟩
    · have hy : (y : ULift.{u} R) ≠ 0 := nonZeroDivisors.coe_ne_zero y
      have : algebraMap (ULift.{u} R) (ULift.{u} K) y ≠ 0 := by
        intro h0
        exact hy (hinj (h0.trans (map_zero _).symm))
      exact this.isUnit
    · obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) z.down
      have hb : (ULift.up (b : R) : ULift.{u} R) ∈ nonZeroDivisors (ULift.{u} R) := by
        rw [mem_nonZeroDivisors_iff_ne_zero]
        intro h0
        exact nonZeroDivisors.coe_ne_zero b (congrArg ULift.down h0)
      exact ⟨⟨ULift.up a, ⟨_, hb⟩⟩, ULift.ext _ _ hab⟩

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have uniqueness_of_schemeHomLift : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y) (hf : ValuativeCriterion.Uniqueness (schemeHomLift f)), ValuativeCriterion.Uniqueness f := by
    intro X Y f hf
    intro S
    refine ⟨fun L L' => ?_⟩
    letI : Algebra (ULift.{u} S.R) (ULift.{u} S.K) := uliftAlgebra S.R S.K
    haveI : IsFractionRing (ULift.{u} S.R) (ULift.{u} S.K) := ulift_isFractionRing S.R S.K
    let x := S.i₁ (IsLocalRing.closedPoint (CommRingCat.of S.K))
    let y := S.i₂ (IsLocalRing.closedPoint (CommRingCat.of S.R))
    let θK := Scheme.stalkClosedPointTo S.i₁
    let θR := Scheme.stalkClosedPointTo S.i₂
    haveI hθK : IsLocalHom θK.hom := Scheme.isLocalHom_stalkClosedPointTo S.i₁
    haveI hθR : IsLocalHom θR.hom := Scheme.isLocalHom_stalkClosedPointTo S.i₂
    have ei₁ : (Spec.map θK ≫ X.fromSpecStalk x) = S.i₁ := Scheme.Spec_stalkClosedPointTo_fromSpecStalk _
    have ei₂ : (Spec.map θR ≫ Y.fromSpecStalk y) = S.i₂ := Scheme.Spec_stalkClosedPointTo_fromSpecStalk _
    let alg : CommRingCat.of S.R ⟶ CommRingCat.of S.K := CommRingCat.ofHom (algebraMap S.R S.K)
    let x' : schemeLift X := pointsHomeo X x
    let y' : schemeLift Y := pointsHomeo Y y
    let i₁' : Spec (CommRingCat.of (ULift.{u} S.K)) ⟶ schemeLift X := up x' (ringLift.map θK)
    let i₂' : Spec (CommRingCat.of (ULift.{u} S.R)) ⟶ schemeLift Y := up y' (ringLift.map θR)
    have hsq : (i₁' ≫ schemeHomLift f) =
        Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} S.R) (ULift.{u} S.K))) ≫ i₂' := by
      have hw : (Spec.map (θR ≫ alg) ≫ Y.fromSpecStalk y) =
          Spec.map (f.stalkMap x ≫ θK) ≫ Y.fromSpecStalk (f x) := by
        rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
          Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc (Spec.map θK), ei₁, ei₂]
        exact S.commSq.w.symm
      haveI hloc : IsLocalHom (f.stalkMap x ≫ θK).hom := by
        rw [CommRingCat.hom_comp]
        exact RingHom.isLocalHom_comp _ _
      have T := @up_transfer Y (CommRingCat.of S.K) _ y' ((schemeHomLift f) x')
        (θR ≫ alg) (f.stalkMap x ≫ θK) hloc hw _ (𝟙 _)
      rw [Category.comp_id, Category.comp_id] at T
      change (up x' (ringLift.map θK) ≫ schemeHomLift f) =
        Spec.map (ringLift.map alg) ≫ up y' (ringLift.map θR)
      rw [up_schemeHomLift, up_comp]
      exact (congrArg (up ((schemeHomLift f) x')) (ringLift.map_comp _ _).symm).trans
        (T.symm.trans (congrArg (up y') (ringLift.map_comp _ _)))
    let S' : ValuativeCommSq (schemeHomLift f) :=
      { R := ULift.{u} S.R, K := ULift.{u} S.K, i₁ := i₁', i₂ := i₂', commSq := ⟨hsq⟩ }
    have mk : ∀ L : S.commSq.LiftStruct, ∃ M : S'.commSq.LiftStruct,
        M.l = up (pointsHomeo X (L.l (IsLocalRing.closedPoint (CommRingCat.of S.R))))
          (ringLift.map (Scheme.stalkClosedPointTo L.l)) := by
      intro L
      let x1 := L.l (IsLocalRing.closedPoint (CommRingCat.of S.R))
      let B1 := Scheme.stalkClosedPointTo L.l
      haveI hB1 : IsLocalHom B1.hom := Scheme.isLocalHom_stalkClosedPointTo L.l
      have eL : (Spec.map B1 ≫ X.fromSpecStalk x1) = L.l := Scheme.Spec_stalkClosedPointTo_fromSpecStalk _
      refine ⟨⟨up (pointsHomeo X x1) (ringLift.map B1), ?_, ?_⟩, rfl⟩
      · have h : (Spec.map (B1 ≫ alg) ≫ X.fromSpecStalk x1) = Spec.map θK ≫ X.fromSpecStalk x := by
          rw [Spec.map_comp, Category.assoc, eL, ei₁]
          exact L.fac_left
        have T := @up_transfer X (CommRingCat.of S.K) _ (pointsHomeo X x1) x'
          (B1 ≫ alg) θK hθK h _ (𝟙 _)
        rw [Category.comp_id, Category.comp_id] at T
        change (Spec.map (ringLift.map alg) ≫ up (pointsHomeo X x1) (ringLift.map B1)) =
          up x' (ringLift.map θK)
        rw [up_comp]
        exact (congrArg (up (pointsHomeo X x1)) (ringLift.map_comp _ _).symm).trans T
      · have h : (Spec.map (f.stalkMap x1 ≫ B1) ≫ Y.fromSpecStalk (f x1)) =
            Spec.map θR ≫ Y.fromSpecStalk y := by
          rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
            ← Category.assoc, eL, ei₂]
          exact L.fac_right
        have T := @up_transfer Y (CommRingCat.of S.R) _
          ((schemeHomLift f) (pointsHomeo X x1)) y' (f.stalkMap x1 ≫ B1) θR hθR h _ (𝟙 _)
        rw [Category.comp_id, Category.comp_id] at T
        change (up (pointsHomeo X x1) (ringLift.map B1) ≫ schemeHomLift f) =
          up y' (ringLift.map θR)
        rw [up_schemeHomLift]
        exact (congrArg (up ((schemeHomLift f) (pointsHomeo X x1)))
          (ringLift.map_comp _ _).symm).trans T
    obtain ⟨M, hM⟩ := mk L
    obtain ⟨M', hM'⟩ := mk L'
    have hMM : M.l = M'.l :=
      congrArg CategoryTheory.CommSq.LiftStruct.l (@Subsingleton.elim _ (hf S') M M')
    rw [hM, hM'] at hMM
    let B2 := Scheme.stalkClosedPointTo L'.l
    haveI hB2 : IsLocalHom B2.hom := Scheme.isLocalHom_stalkClosedPointTo L'.l
    have hB2' : IsLocalHom (ringLift.map B2 ≫ 𝟙 _).hom := by
      rw [Category.comp_id]; exact isLocalHom_ringLift_map _
    have hMM' : up (pointsHomeo X (L.l (IsLocalRing.closedPoint (CommRingCat.of S.R))))
        (ringLift.map (Scheme.stalkClosedPointTo L.l) ≫ 𝟙 _) =
        up (pointsHomeo X (L'.l (IsLocalRing.closedPoint (CommRingCat.of S.R))))
        (ringLift.map B2 ≫ 𝟙 _) := by
      rw [Category.comp_id, Category.comp_id]; exact hMM
    have hLR : IsLocalRing ↑(ringLift.obj (CommRingCat.of S.R)) :=
      (inferInstance : IsLocalRing (ULift.{u} S.R))
    have R := @up_reflect X (CommRingCat.of S.R) _ _ (Scheme.stalkClosedPointTo L.l) B2 _ hLR
      (𝟙 _) hB2' (fun a b h => h) hMM'
    apply CategoryTheory.CommSq.LiftStruct.ext
    rw [← Scheme.Spec_stalkClosedPointTo_fromSpecStalk L.l,
      ← Scheme.Spec_stalkClosedPointTo_fromSpecStalk L'.l]
    exact R

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have isSeparated_of_schemeHomLift : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y) [inst_42 : IsSeparated (schemeHomLift f)], IsSeparated f := by
    intro X Y f inst_42
    haveI := quasiSeparated_of_schemeHomLift f
    exact IsSeparated.of_valuativeCriterion f
      (uniqueness_of_schemeHomLift f (IsSeparated.valuativeCriterion _))

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have locallyOfFiniteType_of_schemeHomLift : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y) [hf : LocallyOfFiniteType (schemeHomLift f)], LocallyOfFiniteType f := by
    intro X Y f hf
    rw [HasRingHomProperty.iff_appLE (P := @LocallyOfFiniteType)]
    intro U V e
    have e' : liftOpens V.1 ≤ (schemeHomLift f) ⁻¹ᵁ (liftOpens U.1) := by
      intro y hy
      have hy' : dn X.carrier y ∈ V.1 := (mem_liftOpens (V := V.1)).1 hy
      exact (mem_liftOpens (V := U.1)).2 (e hy')
    have h := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) (schemeHomLift f) hf
      ⟨liftOpens U.1, isAffineOpen_liftOpens U.2⟩ ⟨liftOpens V.1, isAffineOpen_liftOpens V.2⟩ e'
    change (Scheme.Hom.appLE (schemeHomLift f) (liftOpens U.1) (liftOpens V.1) e').hom.FiniteType at h
    rw [appLE_schemeHomLift] at h
    have h2 := (finiteType_ringLift_map_iff _).1 h
    exact appLE_congr_prop f (fun φ => φ.hom.FiniteType) (opensEquiv_liftOpens U.1)
      (opensEquiv_liftOpens V.1) _ e h2

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have isIntegral_of_schemeLift : ∀ (X : Scheme.{0}) [inst_43 : IsIntegral (schemeLift X)], IsIntegral X := by
    intro X inst_43
    haveI : IrreducibleSpace X :=
      (pointsHomeo X).symm.surjective.irreducibleSpace (pointsHomeo X).symm.continuous
    haveI : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := by
      intro x
      let x' := pointsHomeo X x
      have h1 : _root_.IsReduced ((schemeLift X).presheaf.stalk x') := inferInstance
      let e := asIso (sL x')
      have h2 : _root_.IsReduced (ringLift.obj (X.presheaf.stalk (dn X.carrier x'))) :=
        isReduced_of_injective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv).1
      have h3 : _root_.IsReduced (X.presheaf.stalk (dn X.carrier x')) :=
        haveI h2' : _root_.IsReduced (ULift.{u} (X.presheaf.stalk (dn X.carrier x'))) := h2
        isReduced_of_injective (ULift.ringEquiv : ULift.{u} _ ≃+* _).symm.toRingHom
          ULift.ringEquiv.symm.injective
      exact h3
    haveI : IsReduced X := isReduced_of_isReduced_stalk X
    exact isIntegral_of_irreducibleSpace_of_isReduced X

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  let LS : ∀ (R : CommRingCat.{0}), schemeLift (Spec R) ≅ Spec (ringLift.obj R) :=
    fun (R : CommRingCat.{0}) => 
      liftIsoSpec (Spec R) ≪≫ Scheme.Spec.mapIso (ringLift.mapIso (Scheme.ΓSpecIso R)).symm.op

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have LS_hom : ∀ (R : CommRingCat.{0}), (LS R).hom = (liftIsoSpec (Spec R)).hom ≫
        Spec.map (ringLift.map (Scheme.ΓSpecIso R).inv) := by
    intro R
    exact rfl

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have LS_nat : ∀ {R : CommRingCat.{0}} {R' : CommRingCat.{0}} (φ : R ⟶ R'), (schemeHomLift (Spec.map φ) ≫ (LS R).hom) =
        (LS R').hom ≫ Spec.map (ringLift.map φ) := by
    intro R R' φ
    rw [LS_hom, LS_hom, ← Category.assoc, schemeHomLift_liftIsoSpec, Category.assoc, Category.assoc,
      ← Spec.map_comp, ← Spec.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    congr 3
    rw [Scheme.ΓSpecIso_inv_naturality]

  open CategoryTheory Limits TopologicalSpace Opposite OMAULift AlgebraicGeometry in
  have schemeHomLift_pointsHomeo : ∀ {X : Scheme.{0}} {Y : Scheme.{0}} (f : X ⟶ Y) (x : X), schemeHomLift f (pointsHomeo X x) = pointsHomeo Y (f x) := by
    intro X Y f x
    rw [schemeHomLift_base]
    simp

  exact ⟨schemeLiftFunctor, pointsHomeo, LS, LS_nat, fun X _ => by exact isIntegral_schemeLift X, fun f _ => by exact schemeHomLift_isOpenImmersion f, fun sX h => by exact hasRes_schemeHomLift sX h, fun f _ => by exact isOpenImmersion_of_schemeHomLift f, fun f _ => by exact isSeparated_of_schemeHomLift f, fun f _ => by exact locallyOfFiniteType_of_schemeHomLift f, fun X _ => by exact isIntegral_of_schemeLift X, fun f x => by exact schemeHomLift_pointsHomeo f x⟩

open Cardinal TensorProduct MvPolynomial OMASpread CategoryTheory Limits AlgebraicGeometry Opposite OMAULift OMAFpqc in
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem blockB1 :
    ∀ (L : Scheme.{0} ⥤ Scheme.{u}) (θ : ∀ X : Scheme.{0}, X ≃ₜ L.obj X) (LS : ∀ R : CommRingCat.{0}, L.obj (Spec R) ≅ Spec (CommRingCat.of (ULift.{u} R))) (LS_nat : ∀ {R R' : CommRingCat.{0}} (φ : R ⟶ R'), CategoryTheory.CategoryStruct.comp (L.map (Spec.map φ)) (LS R).hom = CategoryTheory.CategoryStruct.comp (LS R').hom (Spec.map (CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp (φ.hom.comp ULift.ringEquiv.toRingHom))))) (isIntegral_schemeLift : ∀ (X : Scheme.{0}) [IsIntegral X], IsIntegral (L.obj X)) (schemeHomLift_isOpenImmersion : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f], IsOpenImmersion (L.map f)) (hasRes_schemeHomLift : ∀ {S X : Scheme.{0}} (sX : X ⟶ S), AlgebraicGeometry.Scheme.HasResolution sX → AlgebraicGeometry.Scheme.HasResolution (L.map sX)) (isOpenImmersion_of_schemeHomLift : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion (L.map f)], IsOpenImmersion f) (isSeparated_of_schemeHomLift : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [IsSeparated (L.map f)], IsSeparated f) (locallyOfFiniteType_of_schemeHomLift : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [LocallyOfFiniteType (L.map f)], LocallyOfFiniteType f) (isIntegral_of_schemeLift : ∀ (X : Scheme.{0}) [IsIntegral (L.obj X)], IsIntegral X) (schemeHomLift_pointsHomeo : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) (x : X), L.map f (θ X x) = θ Y (f x)),
    let schemeLiftFunctor : Scheme.{0} ⥤ Scheme.{u} := L;
    let schemeLift : Scheme.{0} → Scheme.{u} := fun X => L.obj X;
    let schemeHomLift : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y), schemeLift X ⟶ schemeLift Y := fun f => L.map f;
    let pointsHomeo : ∀ X : Scheme.{0}, X ≃ₜ schemeLift X := θ;
    let ringLift : CommRingCat.{0} ⥤ CommRingCat.{u} :=
        { obj := fun R => CommRingCat.of (ULift.{u} R)
          map := fun f => CommRingCat.ofHom
            (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom)) };
    ∃ (I0 : (∀ {k0 : Type u} {A : Type u} [inst_44 : Field k0] [inst_45 : CommRing A] [inst_46 : Algebra k0 A] {σ : Type} (g : σ → A), Ideal (MvPolynomial σ k0))),
    let model : (∀ {k0 : Type u} {A : Type u} [inst_47 : Field k0] [inst_48 : CommRing A] [inst_49 : Algebra k0 A] {σ : Type} (g : σ → A), Type _) :=
        (fun {k0 : Type u} {A : Type u} [inst_47 : Field k0] [inst_48 : CommRing A] [inst_49 : Algebra k0 A] {σ : Type} (g : σ → A) => MvPolynomial σ k0 ⧸ I0 (k0 := k0) g);
    let Var : (∀ {N : Type} [inst_120 : Preorder N] (m : N → Type) (S : N), Type) :=
        (fun {N : Type} [inst_120 : Preorder N] (m : N → Type) (S : N) => Σ T : {T : N // S ≤ T}, m T.1);
    ∃ (gen : (∀ {k : Type u} [inst_121 : Field k] {N : Type} [inst_122 : Preorder N] (A : N → Type u) [inst_123 : ∀ S, CommRing (A S)] [inst_124 : ∀ S, Algebra k (A S)] (res : ∀ {S T : N}, S ≤ T → A T →ₐ[k] A S) (m : N → Type) (gg : ∀ S, m S → A S) (S : N), Var m S → A S)),
    let NS : (∀ (ι : Type), Type) :=
        (fun (ι : Type) => (({S : Finset ι // S.Nonempty}) : Type)ᵒᵈ);
    ∃ (interOf : (∀ {X : Scheme.{u}} {ι : Type} (U : ι → X.Opens) (S : NS ι), X.Opens)),
    ∃ (interOf_mono : (∀ {X : Scheme.{u}} {ι : Type} [inst_179 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} (h : S ≤ T), interOf U S ≤ interOf U T)),
    let interDiagram : (∀ {X : Scheme.{u}} {ι : Type} [inst_180 : DecidableEq ι] (U : ι → X.Opens), NS ι ⥤ Scheme.{u}) :=
        (fun {X : Scheme.{u}} {ι : Type} [inst_180 : DecidableEq ι] (U : ι → X.Opens) => {
            obj S := interOf U S
            map f := X.homOfLE (interOf_mono U (leOfHom f))
            map_id S := X.homOfLE_rfl _
            map_comp f g := (X.homOfLE_homOfLE _ _).symm });
    ∃ (anonInst1 : (∀ {X : Scheme.{u}} {ι : Type} [inst_181 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι) (T : NS ι) (f : S ⟶ T), IsOpenImmersion ((interDiagram U).map f))),
    ∃ (unionNS : (∀ {ι : Type} [inst_182 : DecidableEq ι] (S : NS ι) (T : NS ι), NS ι)),
    ∃ (unionNS_le_left : (∀ {ι : Type} [inst_183 : DecidableEq ι] (S : NS ι) (T : NS ι), unionNS S T ≤ S)),
    ∃ (unionNS_le_right : (∀ {ι : Type} [inst_184 : DecidableEq ι] (S : NS ι) (T : NS ι), unionNS S T ≤ T)),
    ∃ (mem_interOf_union : (∀ {X : Scheme.{u}} {ι : Type} [inst_185 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} {x : X} (hS : x ∈ interOf U S) (hT : x ∈ interOf U T), x ∈ interOf U (unionNS S T))),
    ∃ (anonInst2 : (∀ {X : Scheme.{u}} {ι : Type} [inst_187 : DecidableEq ι] (U : ι → X.Opens), (interDiagram U ⋙ Scheme.forget).IsLocallyDirected)),
    let interCocone : (∀ {X : Scheme.{u}} {ι : Type} [inst_188 : DecidableEq ι] (U : ι → X.Opens), Cocone (interDiagram U)) :=
        (fun {X : Scheme.{u}} {ι : Type} [inst_188 : DecidableEq ι] (U : ι → X.Opens) => {
            pt := X
            ι := { app S := (interOf U S).ι
                   naturality S T f := by simp [interDiagram] } });
    ∃ (anonInst3 : (∀ {X : Scheme.{u}} {ι : Type} [inst_189 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι), IsOpenImmersion ((interCocone U).ι.app S))),
    ∃ (anonInst4 : (∀ {ι : Type}, Small.{u} (NS ι))),
    ∃ (isIso_interCocone : (∀ {X : Scheme.{u}} {ι : Type} [inst_190 : DecidableEq ι] (U : ι → X.Opens) (hU : ∀ x : X, ∃ i, x ∈ U i), IsIso (colimit.desc (interDiagram U) (interCocone U)))),
    ∃ (isAffineOpen_interOf : (∀ {k : Type u} [inst_193 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_194 : DecidableEq ι] (U : ι → X.Opens) [inst_195 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsAffineOpen (interOf U S))),
    let AS : (∀ {k : Type u} [inst_196 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι), Type u) :=
        (fun {k : Type u} [inst_196 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι) => Function.const _ Γ(X, interOf U S) sX);
    letI anonInst5 : (∀ {k : Type u} [inst_197 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι), CommRing (AS sX U S)) :=
        (fun {k : Type u} [inst_197 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι) => (inferInstance : CommRing Γ(X, interOf U S)));
    ∃ (anonInst6 : (∀ {k : Type u} [inst_202 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_203 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι), Algebra k (AS sX U S))),
    ∃ (resAS : (∀ {k : Type u} [inst_206 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_207 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} (h : S ≤ T), AS sX U T →ₐ[k] AS sX U S)),
    ∃ (resAS_comp : (∀ {k : Type u} [inst_210 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_211 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} {V : NS ι} (h1 : S ≤ T) (h2 : T ≤ V) (x : AS sX U V), resAS sX U h1 (resAS sX U h2 x) = resAS sX U (h1.trans h2) x)),
    ∃ (nGen : (∀ {k : Type u} [inst_226 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_227 : DecidableEq ι] (U : ι → X.Opens) [inst_228 : IsSeparated sX] [inst_229 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), ℕ)),
    ∃ (ggX : (∀ {k : Type u} [inst_230 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_231 : DecidableEq ι] (U : ι → X.Opens) [inst_232 : IsSeparated sX] [inst_233 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Fin (nGen sX U hU S) → AS sX U S)),
    let genX : (∀ {k : Type u} [inst_238 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_239 : DecidableEq ι] (U : ι → X.Opens) [inst_240 : IsSeparated sX] [inst_241 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Var (fun T => Fin (nGen sX U hU T)) S → AS sX U S) :=
        (fun {k : Type u} [inst_238 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_239 : DecidableEq ι] (U : ι → X.Opens) [inst_240 : IsSeparated sX] [inst_241 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) =>   gen (AS sX U) (fun h => resAS sX U h) (fun T => Fin (nGen sX U hU T)) (ggX sX U hU) S);
    let mX : (∀ {k : Type u} [inst_246 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_247 : DecidableEq ι] (U : ι → X.Opens) [inst_248 : IsSeparated sX] [inst_249 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), NS ι → Type) :=
        (fun {k : Type u} [inst_246 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_247 : DecidableEq ι] (U : ι → X.Opens) [inst_248 : IsSeparated sX] [inst_249 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => fun T => Fin (nGen sX U hU T));
    ∃ (anonInst7 : (∀ {k : Type u} [inst_250 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_251 : DecidableEq ι] (U : ι → X.Opens) [inst_252 : IsSeparated sX] [inst_253 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Finite (Var (mX sX U hU) S))),
    ∃ (coeffSet : (∀ {k : Type u} [inst_263 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_264 : DecidableEq ι] (U : ι → X.Opens) [inst_265 : IsSeparated sX] [inst_266 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Set k)),
    ∃ (anonInst8 : (∀ {k : Type u} [inst_277 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_278 : DecidableEq ι] [inst_279 : Fintype ι] (U : ι → X.Opens) [inst_280 : IsSeparated sX] [inst_281 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Small.{0} (coeffSet sX U hU))),
    ∃ (k0s : (∀ {k : Type u} [inst_282 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_283 : DecidableEq ι] [inst_284 : Fintype ι] (U : ι → X.Opens) [inst_285 : IsSeparated sX] [inst_286 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_287 : PerfectField k], Subfield k)),
    ∃ (small_k0s : (∀ {k : Type u} [inst_294 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_295 : DecidableEq ι] [inst_296 : Fintype ι] (U : ι → X.Opens) [inst_297 : IsSeparated sX] [inst_298 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_299 : PerfectField k], Small.{0} (k0s sX U hU))),
    ∃ (perfectField_k0s : (∀ {k : Type u} [inst_300 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_301 : DecidableEq ι] [inst_302 : Fintype ι] (U : ι → X.Opens) [inst_303 : IsSeparated sX] [inst_304 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_305 : PerfectField k], PerfectField (k0s sX U hU))),
    let MX : (∀ {k : Type u} [inst_312 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_313 : DecidableEq ι] [inst_314 : Fintype ι] (U : ι → X.Opens) [inst_315 : IsSeparated sX] [inst_316 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_317 : PerfectField k] (S : NS ι), Type u) :=
        (fun {k : Type u} [inst_312 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_313 : DecidableEq ι] [inst_314 : Fintype ι] (U : ι → X.Opens) [inst_315 : IsSeparated sX] [inst_316 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_317 : PerfectField k] (S : NS ι) => model (k0 := k0s sX U hU) (genX sX U hU S));
    ∃ (mmX : (∀ {k : Type u} [inst_324 : Field k] [inst_325 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_326 : DecidableEq ι] [inst_327 : Fintype ι] (U : ι → X.Opens) [inst_328 : IsSeparated sX] [inst_329 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), MX sX U hU T →ₐ[k0s sX U hU] MX sX U hU S)),
    ∃ (mmX_id : (∀ {k : Type u} [inst_330 : Field k] [inst_331 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_332 : DecidableEq ι] [inst_333 : Fintype ι] (U : ι → X.Opens) [inst_334 : IsSeparated sX] [inst_335 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) (x : MX sX U hU S), mmX sX U hU (le_refl S) x = x)),
    ∃ (mmX_comp : (∀ {k : Type u} [inst_336 : Field k] [inst_337 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_338 : DecidableEq ι] [inst_339 : Fintype ι] (U : ι → X.Opens) [inst_340 : IsSeparated sX] [inst_341 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} {V : NS ι} (h1 : S ≤ T) (h2 : T ≤ V) (x : MX sX U hU V), mmX sX U hU h1 (mmX sX U hU h2 x) = mmX sX U hU (h1.trans h2) x)),
    ∃ (deltaX : (∀ {k : Type u} [inst_342 : Field k] [inst_343 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_344 : DecidableEq ι] [inst_345 : Fintype ι] (U : ι → X.Opens) [inst_346 : IsSeparated sX] [inst_347 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), MX sX U hU S →+* AS sX U S)),
    ∃ (isPullback_X : (∀ {k : Type u} [inst_366 : Field k] [inst_367 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_368 : DecidableEq ι] [inst_369 : Fintype ι] (U : ι → X.Opens) [inst_370 : IsSeparated sX] [inst_371 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsPullback (Spec.map (CommRingCat.ofHom (deltaX sX U hU S)))
          (Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S))))
          (Spec.map (CommRingCat.ofHom (algebraMap (k0s sX U hU) (MX sX U hU S))))
          (Spec.map (CommRingCat.ofHom (algebraMap (k0s sX U hU) k))))),
    ∃ (SpecMap_res_gamma : (∀ {k : Type u} [inst_372 : Field k] [inst_373 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_374 : DecidableEq ι] [inst_375 : Fintype ι] (U : ι → X.Opens) [inst_376 : IsSeparated sX] [inst_377 : LocallyOfFiniteType sX] {S : NS ι} {T : NS ι} (h : S ≤ T), (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U T)))) =
          Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S))))),
    ∃ (isPullback_X_trans : (∀ {k : Type u} [inst_390 : Field k] [inst_391 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_392 : DecidableEq ι] [inst_393 : Fintype ι] (U : ι → X.Opens) [inst_394 : IsSeparated sX] [inst_395 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), IsPullback (Spec.map (CommRingCat.ofHom (deltaX sX U hU S)))
          (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom))
          (Spec.map (CommRingCat.ofHom (mmX sX U hU h).toRingHom))
          (Spec.map (CommRingCat.ofHom (deltaX sX U hU T))))),
    ∃ (fromSpecX : (∀ {k : Type u} [inst_396 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_397 : DecidableEq ι] (U : ι → X.Opens) [inst_398 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Spec (CommRingCat.of (AS sX U S)) ⟶ X)),
    ∃ (fromSpecX_eq : (∀ {k : Type u} [inst_399 : Field k] [inst_400 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_401 : DecidableEq ι] [inst_402 : Fintype ι] (U : ι → X.Opens) [inst_403 : IsSeparated sX] [inst_404 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), fromSpecX sX U hU S = (isAffineOpen_interOf sX U hU S).fromSpec)),
    ∃ (SpecMap_res_fromSpecX : (∀ {k : Type u} [inst_405 : Field k] [inst_406 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_407 : DecidableEq ι] [inst_408 : Fintype ι] (U : ι → X.Opens) [inst_409 : IsSeparated sX] [inst_410 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom) ≫ fromSpecX sX U hU T) =
          fromSpecX sX U hU S)),
    ∃ (range_fromSpecX : (∀ {k : Type u} [inst_411 : Field k] [inst_412 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_413 : DecidableEq ι] [inst_414 : Fintype ι] (U : ι → X.Opens) [inst_415 : IsSeparated sX] [inst_416 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Set.range (fromSpecX sX U hU S) = (interOf U S : Set X))),
    ∃ (fromSpecX_sX : (∀ {k : Type u} [inst_417 : Field k] [inst_418 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_419 : DecidableEq ι] [inst_420 : Fintype ι] (U : ι → X.Opens) [inst_421 : IsSeparated sX] [inst_422 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (fromSpecX sX U hU S ≫ sX) = Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S))))),
    ∃ (anonInst9 : (∀ {k : Type u} [inst_423 : Field k] [inst_424 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_425 : DecidableEq ι] [inst_426 : Fintype ι] (U : ι → X.Opens) [inst_427 : IsSeparated sX] [inst_428 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsOpenImmersion (fromSpecX sX U hU S))),
    ∃ (isOpenImmersion_SpecRes : (∀ {k : Type u} [inst_429 : Field k] [inst_430 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_431 : DecidableEq ι] [inst_432 : Fintype ι] (U : ι → X.Opens) [inst_433 : IsSeparated sX] [inst_434 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), IsOpenImmersion (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom)))),
    True := by
  intro L θ LS LS_nat isIntegral_schemeLift schemeHomLift_isOpenImmersion hasRes_schemeHomLift isOpenImmersion_of_schemeHomLift isSeparated_of_schemeHomLift locallyOfFiniteType_of_schemeHomLift isIntegral_of_schemeLift schemeHomLift_pointsHomeo schemeLiftFunctor schemeLift schemeHomLift pointsHomeo ringLift
  open Cardinal TensorProduct MvPolynomial OMASpread in
  let I0 : ∀ {k0 : Type u} {A : Type u} [inst_44 : Field k0] [inst_45 : CommRing A] [inst_46 : Algebra k0 A] {σ : Type} (g : σ → A), Ideal (MvPolynomial σ k0) :=
    fun {k0 : Type u} {A : Type u} [inst_44 : Field k0] [inst_45 : CommRing A] [inst_46 : Algebra k0 A] {σ : Type} (g : σ → A) => RingHom.ker (aeval (R := k0) g)

  open Cardinal TensorProduct MvPolynomial OMASpread in
  let model : ∀ {k0 : Type u} {A : Type u} [inst_47 : Field k0] [inst_48 : CommRing A] [inst_49 : Algebra k0 A] {σ : Type} (g : σ → A), Type _ :=
    fun {k0 : Type u} {A : Type u} [inst_47 : Field k0] [inst_48 : CommRing A] [inst_49 : Algebra k0 A] {σ : Type} (g : σ → A) => MvPolynomial σ k0 ⧸ I0 (k0 := k0) g

  open Cardinal TensorProduct MvPolynomial OMASpread in
  let modelToA : ∀ {k0 : Type u} {A : Type u} [inst_50 : Field k0] [inst_51 : CommRing A] [inst_52 : Algebra k0 A] {σ : Type} (g : σ → A), model (k0 := k0) g →ₐ[k0] A :=
    fun {k0 : Type u} {A : Type u} [inst_50 : Field k0] [inst_51 : CommRing A] [inst_52 : Algebra k0 A] {σ : Type} (g : σ → A) => 
      Ideal.Quotient.liftₐ _ (aeval g) (fun _ h => h)

  open Cardinal TensorProduct MvPolynomial OMASpread in
  have modelToA_mk : ∀ {k0 : Type u} {A : Type u} [inst_53 : Field k0] [inst_54 : CommRing A] [inst_55 : Algebra k0 A] {σ : Type} (g : σ → A) (q : MvPolynomial σ k0), modelToA (k0 := k0) g (Ideal.Quotient.mk _ q) = aeval g q := by
    intro k0 A inst_53 inst_54 inst_55 σ g q
    exact rfl

  open Cardinal TensorProduct MvPolynomial OMASpread in
  let compMap : ∀ {k0 : Type u} {k : Type u} {A : Type u} [inst_56 : Field k0] [inst_57 : Field k] [inst_58 : Algebra k0 k] [inst_59 : CommRing A] [inst_60 : Algebra k A] [inst_61 : Algebra k0 A] [inst_62 : IsScalarTower k0 k A] {σ : Type} (g : σ → A), k ⊗[k0] model (k0 := k0) g →ₐ[k] A :=
    fun {k0 : Type u} {k : Type u} {A : Type u} [inst_56 : Field k0] [inst_57 : Field k] [inst_58 : Algebra k0 k] [inst_59 : CommRing A] [inst_60 : Algebra k A] [inst_61 : Algebra k0 A] [inst_62 : IsScalarTower k0 k A] {σ : Type} (g : σ → A) => 
      Algebra.TensorProduct.lift (Algebra.ofId k A) (modelToA g) (fun _ _ => Commute.all _ _)

  open Cardinal TensorProduct MvPolynomial OMASpread in
  have aeval_surjective : ∀ {k : Type u} {A : Type u} [inst_63 : Field k] [inst_64 : CommRing A] [inst_65 : Algebra k A] {σ : Type} (g : σ → A) (hg : Algebra.adjoin k (Set.range g) = ⊤), Function.Surjective (aeval (R := k) g) := by
    intro k A inst_63 inst_64 inst_65 σ g hg
    intro a
    have : a ∈ Algebra.adjoin k (Set.range g) := hg ▸ Algebra.mem_top
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this

  open Cardinal TensorProduct MvPolynomial OMASpread in
  let invPoly : ∀ {k0 : Type u} {k : Type u} {A : Type u} [inst_66 : Field k0] [inst_67 : Field k] [inst_68 : Algebra k0 k] [inst_69 : CommRing A] [inst_70 : Algebra k0 A] {σ : Type} (g : σ → A), MvPolynomial σ k →ₐ[k] k ⊗[k0] model (k0 := k0) g :=
    fun {k0 : Type u} {k : Type u} {A : Type u} [inst_66 : Field k0] [inst_67 : Field k] [inst_68 : Algebra k0 k] [inst_69 : CommRing A] [inst_70 : Algebra k0 A] {σ : Type} (g : σ → A) => 
      aeval (R := k) (fun i => ((1 : k) ⊗ₜ[k0] (Ideal.Quotient.mk (I0 (k0 := k0) g) (X i)) :
        k ⊗[k0] model (k0 := k0) g))

  open Cardinal TensorProduct MvPolynomial OMASpread in
  have invPoly_map : ∀ {k0 : Type u} {k : Type u} {A : Type u} [inst_71 : Field k0] [inst_72 : Field k] [inst_73 : Algebra k0 k] [inst_74 : CommRing A] [inst_75 : Algebra k A] [inst_76 : Algebra k0 A] [inst_77 : IsScalarTower k0 k A] {σ : Type} (g : σ → A) (q : MvPolynomial σ k0), invPoly (k0 := k0) g (MvPolynomial.map (algebraMap k0 k) q) =
        (1 : k) ⊗ₜ Ideal.Quotient.mk _ q := by
    intro k0 k A inst_71 inst_72 inst_73 inst_74 inst_75 inst_76 inst_77 σ g q
    have : ((invPoly (k0 := k0) g).restrictScalars k0).comp (MvPolynomial.mapAlgHom
        (Algebra.ofId k0 k)) = Algebra.TensorProduct.includeRight.comp
          (Ideal.Quotient.mkₐ k0 (I0 (k0 := k0) g)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [invPoly, Algebra.TensorProduct.includeRight_apply]
    exact congrArg (· q) (congrArg DFunLike.coe this)

  open Cardinal TensorProduct MvPolynomial OMASpread in
  have invPoly_ker : ∀ {k0 : Type u} {k : Type u} {A : Type u} [inst_78 : Field k0] [inst_79 : Field k] [inst_80 : Algebra k0 k] [inst_81 : CommRing A] [inst_82 : Algebra k A] [inst_83 : Algebra k0 A] [inst_84 : IsScalarTower k0 k A] {σ : Type} (g : σ → A) (hker : RingHom.ker (aeval (R := k) g) ≤ (I0 (k0 := k0) g).map (MvPolynomial.map (algebraMap k0 k))), ∀ p ∈ RingHom.ker (aeval (R := k) g), invPoly (k0 := k0) g p = 0 := by
    intro k0 k A inst_78 inst_79 inst_80 inst_81 inst_82 inst_83 inst_84 σ g hker
    intro p hp
    have h := hker hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ h
    · rintro _ ⟨q, hq, rfl⟩
      rw [invPoly_map]
      simp [Ideal.Quotient.eq_zero_iff_mem.2 hq]
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro a x _ hx; simp [hx]

  open Cardinal TensorProduct MvPolynomial OMASpread in
  let invMap : ∀ {k0 : Type u} {k : Type u} {A : Type u} [inst_85 : Field k0] [inst_86 : Field k] [inst_87 : Algebra k0 k] [inst_88 : CommRing A] [inst_89 : Algebra k A] [inst_90 : Algebra k0 A] [inst_91 : IsScalarTower k0 k A] {σ : Type} (g : σ → A) (hg : Algebra.adjoin k (Set.range g) = ⊤) (hker : RingHom.ker (aeval (R := k) g) ≤ (I0 (k0 := k0) g).map (MvPolynomial.map (algebraMap k0 k))), A →ₐ[k] k ⊗[k0] model (k0 := k0) g :=
    fun {k0 : Type u} {k : Type u} {A : Type u} [inst_85 : Field k0] [inst_86 : Field k] [inst_87 : Algebra k0 k] [inst_88 : CommRing A] [inst_89 : Algebra k A] [inst_90 : Algebra k0 A] [inst_91 : IsScalarTower k0 k A] {σ : Type} (g : σ → A) (hg : Algebra.adjoin k (Set.range g) = ⊤) (hker : RingHom.ker (aeval (R := k) g) ≤ (I0 (k0 := k0) g).map (MvPolynomial.map (algebraMap k0 k))) => 
      (Ideal.Quotient.liftₐ _ (invPoly g) (invPoly_ker g hker)).comp
        (Ideal.quotientKerAlgEquivOfSurjective (aeval_surjective g hg)).symm.toAlgHom

  open Cardinal TensorProduct MvPolynomial OMASpread in
  have invMap_g : ∀ {k0 : Type u} {k : Type u} {A : Type u} [inst_92 : Field k0] [inst_93 : Field k] [inst_94 : Algebra k0 k] [inst_95 : CommRing A] [inst_96 : Algebra k A] [inst_97 : Algebra k0 A] [inst_98 : IsScalarTower k0 k A] {σ : Type} (g : σ → A) (hg : Algebra.adjoin k (Set.range g) = ⊤) (hker : RingHom.ker (aeval (R := k) g) ≤ (I0 (k0 := k0) g).map (MvPolynomial.map (algebraMap k0 k))) (i : σ), invMap g hg hker (g i) = (1 : k) ⊗ₜ Ideal.Quotient.mk _ (X i) := by
    intro k0 k A inst_92 inst_93 inst_94 inst_95 inst_96 inst_97 inst_98 σ g hg hker i
    have hx : g i = aeval (R := k) g (X i) := (aeval_X _ _).symm
    simp only [invMap, AlgHom.comp_apply]
    rw [hx]
    erw [Ideal.quotientKerAlgEquivOfSurjective_symm_apply]
    exact (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _ _)

  open Cardinal TensorProduct MvPolynomial OMASpread in
  have compMap_mk : ∀ {k0 : Type u} {k : Type u} {A : Type u} [inst_99 : Field k0] [inst_100 : Field k] [inst_101 : Algebra k0 k] [inst_102 : CommRing A] [inst_103 : Algebra k A] [inst_104 : Algebra k0 A] [inst_105 : IsScalarTower k0 k A] {σ : Type} (g : σ → A) (c : k) (q : MvPolynomial σ k0), compMap (k0 := k0) (k := k) g (c ⊗ₜ Ideal.Quotient.mk _ q) = c • aeval g q := by
    intro k0 k A inst_99 inst_100 inst_101 inst_102 inst_103 inst_104 inst_105 σ g c q
    simp [compMap, modelToA_mk, Algebra.smul_def]

  open Cardinal TensorProduct MvPolynomial OMASpread in
  let modelEquiv : ∀ {k0 : Type u} {k : Type u} {A : Type u} [inst_106 : Field k0] [inst_107 : Field k] [inst_108 : Algebra k0 k] [inst_109 : CommRing A] [inst_110 : Algebra k A] [inst_111 : Algebra k0 A] [inst_112 : IsScalarTower k0 k A] {σ : Type} (g : σ → A) (hg : Algebra.adjoin k (Set.range g) = ⊤) (hker : RingHom.ker (aeval (R := k) g) ≤ (I0 (k0 := k0) g).map (MvPolynomial.map (algebraMap k0 k))), k ⊗[k0] model (k0 := k0) g ≃ₐ[k] A :=
    fun {k0 : Type u} {k : Type u} {A : Type u} [inst_106 : Field k0] [inst_107 : Field k] [inst_108 : Algebra k0 k] [inst_109 : CommRing A] [inst_110 : Algebra k A] [inst_111 : Algebra k0 A] [inst_112 : IsScalarTower k0 k A] {σ : Type} (g : σ → A) (hg : Algebra.adjoin k (Set.range g) = ⊤) (hker : RingHom.ker (aeval (R := k) g) ≤ (I0 (k0 := k0) g).map (MvPolynomial.map (algebraMap k0 k))) => by
      refine AlgEquiv.ofAlgHom (compMap g) (invMap g hg hker) ?_ ?_
      · apply AlgHom.ext
        intro a
        obtain ⟨p, rfl⟩ := aeval_surjective g hg a
        induction p using MvPolynomial.induction_on with
        | C c => simp [Algebra.algebraMap_eq_smul_one]
        | add p q hp hq =>
          simp only [map_add, AlgHom.comp_apply, AlgHom.id_apply] at hp hq ⊢; rw [hp, hq]
        | mul_X p i hp =>
          simp only [map_mul, aeval_X, AlgHom.comp_apply, AlgHom.id_apply] at hp ⊢
          rw [hp, invMap_g g hg hker, compMap_mk, aeval_X, one_smul]
      · apply Algebra.TensorProduct.ext (Subsingleton.elim _ _)
        apply Ideal.Quotient.algHom_ext
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply,
          Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply]
        rw [compMap_mk, aeval_X, one_smul, invMap_g g hg hker]

  open Cardinal TensorProduct MvPolynomial OMASpread in
  have hker_of_coeffs : ∀ {k0 : Type u} {k : Type u} {A : Type u} [inst_113 : Field k0] [inst_114 : Field k] [inst_115 : Algebra k0 k] [inst_116 : CommRing A] [inst_117 : Algebra k0 A] {σ : Type} (g : σ → A) [inst_118 : Algebra k A] [inst_119 : IsScalarTower k0 k A] (gens : Set (MvPolynomial σ k)) (hgen : Ideal.span gens = RingHom.ker (aeval (R := k) g)) (hc : ∀ p ∈ gens, (p.coeffs : Set k) ⊆ Set.range (algebraMap k0 k)), RingHom.ker (aeval (R := k) g) ≤ (I0 (k0 := k0) g).map (MvPolynomial.map (algebraMap k0 k)) := by
    intro k0 k A inst_113 inst_114 inst_115 inst_116 inst_117 σ g inst_118 inst_119 gens hgen hc
    rw [← hgen, Ideal.span_le]
    intro p hp
    obtain ⟨q, rfl⟩ := mem_range_map_iff_coeffs_subset.2 (hc p hp)
    refine Ideal.mem_map_of_mem _ ?_
    have : aeval (R := k) g (MvPolynomial.map (algebraMap k0 k) q) = 0 := by
      have := (hgen ▸ Ideal.subset_span hp : _ ∈ RingHom.ker (aeval (R := k) g))
      exact this
    rw [MvPolynomial.aeval_map_algebraMap] at this
    exact this

  open Cardinal TensorProduct MvPolynomial OMASpread in
  let Var : ∀ {N : Type} [inst_120 : Preorder N] (m : N → Type) (S : N), Type :=
    fun {N : Type} [inst_120 : Preorder N] (m : N → Type) (S : N) => Σ T : {T : N // S ≤ T}, m T.1

  open Cardinal TensorProduct MvPolynomial OMASpread in
  let gen : ∀ {k : Type u} [inst_121 : Field k] {N : Type} [inst_122 : Preorder N] (A : N → Type u) [inst_123 : ∀ S, CommRing (A S)] [inst_124 : ∀ S, Algebra k (A S)] (res : ∀ {S T : N}, S ≤ T → A T →ₐ[k] A S) (m : N → Type) (gg : ∀ S, m S → A S) (S : N), Var m S → A S :=
    fun {k : Type u} [inst_121 : Field k] {N : Type} [inst_122 : Preorder N] (A : N → Type u) [inst_123 : ∀ S, CommRing (A S)] [inst_124 : ∀ S, Algebra k (A S)] (res : ∀ {S T : N}, S ≤ T → A T →ₐ[k] A S) (m : N → Type) (gg : ∀ S, m S → A S) (S : N) => fun x => res x.1.2 (gg x.1.1 x.2)

  open Cardinal TensorProduct MvPolynomial OMASpread in
  let incl : ∀ {N : Type} [inst_125 : Preorder N] (m : N → Type) {S : N} {T : N} (h : S ≤ T), Var m T → Var m S :=
    fun {N : Type} [inst_125 : Preorder N] (m : N → Type) {S : N} {T : N} (h : S ≤ T) => fun x => ⟨⟨x.1.1, h.trans x.1.2⟩, x.2⟩

  open Cardinal TensorProduct MvPolynomial OMASpread in
  have gen_incl : ∀ {k : Type u} [inst_126 : Field k] {N : Type} [inst_127 : Preorder N] {A : N → Type u} [inst_128 : ∀ S, CommRing (A S)] [inst_129 : ∀ S, Algebra k (A S)] {res : ∀ {S T : N}, S ≤ T → A T →ₐ[k] A S} {m : N → Type} {gg : ∀ S, m S → A S} (res_comp : ∀ {S T V : N} (h1 : S ≤ T) (h2 : T ≤ V) (x : A V),
    res h1 (res h2 x) = res (h1.trans h2) x) {S : N} {T : N} (h : S ≤ T), gen A res m gg S ∘ incl m h = res h ∘ gen A res m gg T := by
    intro k inst_126 N inst_127 A inst_128 inst_129 res m gg res_comp S T h
    funext x
    simp only [Function.comp_apply, gen, incl]
    exact (res_comp _ _ _).symm

  open Cardinal TensorProduct MvPolynomial OMASpread in
  have aeval_gen_rename : ∀ {k0 : Type u} {k : Type u} [inst_130 : Field k0] [inst_131 : Field k] [inst_132 : Algebra k0 k] {N : Type} [inst_133 : Preorder N] {A : N → Type u} [inst_134 : ∀ S, CommRing (A S)] [inst_135 : ∀ S, Algebra k (A S)] [inst_136 : ∀ S, Algebra k0 (A S)] [inst_137 : ∀ S, IsScalarTower k0 k (A S)] {res : ∀ {S T : N}, S ≤ T → A T →ₐ[k] A S} {m : N → Type} {gg : ∀ S, m S → A S} (res_comp : ∀ {S T V : N} (h1 : S ≤ T) (h2 : T ≤ V) (x : A V),
    res h1 (res h2 x) = res (h1.trans h2) x) {S : N} {T : N} (h : S ≤ T) (q : MvPolynomial (Var m T) k0), aeval (gen A res m gg S) (rename (incl m h) q) = res h (aeval (gen A res m gg T) q) := by
    intro k0 k inst_130 inst_131 inst_132 N inst_133 A inst_134 inst_135 inst_136 inst_137 res m gg res_comp S T h q
    rw [aeval_rename, gen_incl res_comp h]
    have : ((res h).restrictScalars k0).comp (aeval (R := k0) (gen A res m gg T)) =
        aeval (R := k0) ((res h) ∘ gen A res m gg T) := by
      apply MvPolynomial.algHom_ext; intro i; simp
    exact (congrArg (· q) (congrArg DFunLike.coe this)).symm

  open Cardinal TensorProduct MvPolynomial OMASpread in
  let modelMap : ∀ {k0 : Type u} {k : Type u} [inst_138 : Field k0] [inst_139 : Field k] [inst_140 : Algebra k0 k] {N : Type} [inst_141 : Preorder N] {A : N → Type u} [inst_142 : ∀ S, CommRing (A S)] [inst_143 : ∀ S, Algebra k (A S)] [inst_144 : ∀ S, Algebra k0 (A S)] [inst_145 : ∀ S, IsScalarTower k0 k (A S)] {res : ∀ {S T : N}, S ≤ T → A T →ₐ[k] A S} {m : N → Type} {gg : ∀ S, m S → A S} (res_comp : ∀ {S T V : N} (h1 : S ≤ T) (h2 : T ≤ V) (x : A V),
    res h1 (res h2 x) = res (h1.trans h2) x) {S : N} {T : N} (h : S ≤ T), model (k0 := k0) (gen A res m gg T) →ₐ[k0] model (k0 := k0) (gen A res m gg S) :=
    fun {k0 : Type u} {k : Type u} [inst_138 : Field k0] [inst_139 : Field k] [inst_140 : Algebra k0 k] {N : Type} [inst_141 : Preorder N] {A : N → Type u} [inst_142 : ∀ S, CommRing (A S)] [inst_143 : ∀ S, Algebra k (A S)] [inst_144 : ∀ S, Algebra k0 (A S)] [inst_145 : ∀ S, IsScalarTower k0 k (A S)] {res : ∀ {S T : N}, S ≤ T → A T →ₐ[k] A S} {m : N → Type} {gg : ∀ S, m S → A S} (res_comp : ∀ {S T V : N} (h1 : S ≤ T) (h2 : T ≤ V) (x : A V),
    res h1 (res h2 x) = res (h1.trans h2) x) {S : N} {T : N} (h : S ≤ T) => 
      Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ k0 _).comp (rename (incl m h))) (by
        intro q hq
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        rw [Ideal.Quotient.eq_zero_iff_mem]
        change aeval (gen A res m gg S) (rename (incl m h) q) = 0
        rw [aeval_gen_rename res_comp h]
        change aeval _ q = 0 at hq
        rw [hq, map_zero])

  open Cardinal TensorProduct MvPolynomial OMASpread in
  have modelMap_mk : ∀ {k0 : Type u} {k : Type u} [inst_146 : Field k0] [inst_147 : Field k] [inst_148 : Algebra k0 k] {N : Type} [inst_149 : Preorder N] {A : N → Type u} [inst_150 : ∀ S, CommRing (A S)] [inst_151 : ∀ S, Algebra k (A S)] [inst_152 : ∀ S, Algebra k0 (A S)] [inst_153 : ∀ S, IsScalarTower k0 k (A S)] {res : ∀ {S T : N}, S ≤ T → A T →ₐ[k] A S} {m : N → Type} {gg : ∀ S, m S → A S} (res_comp : ∀ {S T V : N} (h1 : S ≤ T) (h2 : T ≤ V) (x : A V),
    res h1 (res h2 x) = res (h1.trans h2) x) {S : N} {T : N} (h : S ≤ T) (q : MvPolynomial (Var m T) k0), modelMap (gg := gg) res_comp h (Ideal.Quotient.mk _ q) =
        Ideal.Quotient.mk _ (rename (incl m h) q) := by
    intro k0 k inst_146 inst_147 inst_148 N inst_149 A inst_150 inst_151 inst_152 inst_153 res m gg res_comp S T h q
    exact rfl

  open Cardinal TensorProduct MvPolynomial OMASpread in
  have modelMap_id : ∀ {k0 : Type u} {k : Type u} [inst_154 : Field k0] [inst_155 : Field k] [inst_156 : Algebra k0 k] {N : Type} [inst_157 : Preorder N] {A : N → Type u} [inst_158 : ∀ S, CommRing (A S)] [inst_159 : ∀ S, Algebra k (A S)] [inst_160 : ∀ S, Algebra k0 (A S)] [inst_161 : ∀ S, IsScalarTower k0 k (A S)] {res : ∀ {S T : N}, S ≤ T → A T →ₐ[k] A S} {m : N → Type} {gg : ∀ S, m S → A S} (res_comp : ∀ {S T V : N} (h1 : S ≤ T) (h2 : T ≤ V) (x : A V),
    res h1 (res h2 x) = res (h1.trans h2) x) (S : N) (x : model (k0 := k0) (gen A res m gg S)), modelMap (gg := gg) res_comp (le_refl S) x = x := by
    intro k0 k inst_154 inst_155 inst_156 N inst_157 A inst_158 inst_159 inst_160 inst_161 res m gg res_comp S x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [modelMap_mk res_comp (le_refl S) q]
    congr 1
    have : incl m (le_refl S) = id := by funext x; rfl
    rw [this, rename_id]; rfl

  open Cardinal TensorProduct MvPolynomial OMASpread in
  have modelMap_comp : ∀ {k0 : Type u} {k : Type u} [inst_162 : Field k0] [inst_163 : Field k] [inst_164 : Algebra k0 k] {N : Type} [inst_165 : Preorder N] {A : N → Type u} [inst_166 : ∀ S, CommRing (A S)] [inst_167 : ∀ S, Algebra k (A S)] [inst_168 : ∀ S, Algebra k0 (A S)] [inst_169 : ∀ S, IsScalarTower k0 k (A S)] {res : ∀ {S T : N}, S ≤ T → A T →ₐ[k] A S} {m : N → Type} {gg : ∀ S, m S → A S} (res_comp : ∀ {S T V : N} (h1 : S ≤ T) (h2 : T ≤ V) (x : A V),
    res h1 (res h2 x) = res (h1.trans h2) x) {S : N} {T : N} {V : N} (h1 : S ≤ T) (h2 : T ≤ V) (x : model (k0 := k0) (gen A res m gg V)), modelMap (gg := gg) res_comp h1 (modelMap (gg := gg) res_comp h2 x) =
        modelMap (gg := gg) res_comp (h1.trans h2) x := by
    intro k0 k inst_162 inst_163 inst_164 N inst_165 A inst_166 inst_167 inst_168 inst_169 res m gg res_comp S T V h1 h2 x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [modelMap_mk res_comp h2 q, modelMap_mk res_comp h1, modelMap_mk res_comp (h1.trans h2) q, rename_rename]
    rfl

  open Cardinal TensorProduct MvPolynomial OMASpread in
  have compMap_modelMap : ∀ {k0 : Type u} {k : Type u} [inst_170 : Field k0] [inst_171 : Field k] [inst_172 : Algebra k0 k] {N : Type} [inst_173 : Preorder N] {A : N → Type u} [inst_174 : ∀ S, CommRing (A S)] [inst_175 : ∀ S, Algebra k (A S)] [inst_176 : ∀ S, Algebra k0 (A S)] [inst_177 : ∀ S, IsScalarTower k0 k (A S)] {res : ∀ {S T : N}, S ≤ T → A T →ₐ[k] A S} {m : N → Type} {gg : ∀ S, m S → A S} (res_comp : ∀ {S T V : N} (h1 : S ≤ T) (h2 : T ≤ V) (x : A V),
    res h1 (res h2 x) = res (h1.trans h2) x) {S : N} {T : N} (h : S ≤ T) (c : k) (q : MvPolynomial (Var m T) k0), compMap (k0 := k0) (k := k) (gen A res m gg S) (c ⊗ₜ modelMap (gg := gg) res_comp h (Ideal.Quotient.mk _ q)) =
        res h (compMap (k0 := k0) (k := k) (gen A res m gg T) (c ⊗ₜ Ideal.Quotient.mk _ q)) := by
    intro k0 k inst_170 inst_171 inst_172 N inst_173 A inst_174 inst_175 inst_176 inst_177 res m gg res_comp S T h c q
    rw [modelMap_mk res_comp h q, compMap_mk, compMap_mk, map_smul, aeval_gen_rename res_comp h]

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread in
  let NS : ∀ (ι : Type), Type :=
    fun (ι : Type) => (({S : Finset ι // S.Nonempty}) : Type)ᵒᵈ

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread in
  let interOf : ∀ {X : Scheme.{u}} {ι : Type} (U : ι → X.Opens) (S : NS ι), X.Opens :=
    fun {X : Scheme.{u}} {ι : Type} (U : ι → X.Opens) (S : NS ι) => 
      ⟨⋂ i ∈ (OrderDual.ofDual S).1, (U i : Set X),
        isOpen_biInter_finset (fun i _ => (U i).2)⟩

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread in
  have mem_interOf : ∀ {X : Scheme.{u}} {ι : Type} [inst_178 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {x : X}, x ∈ interOf U S ↔ ∀ i ∈ (OrderDual.ofDual S).1, x ∈ U i := by
    intro X ι inst_178 U S x
    change x ∈ ⋂ i ∈ (OrderDual.ofDual S).1, (U i : Set X) ↔ _
    simp

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread in
  have interOf_mono : ∀ {X : Scheme.{u}} {ι : Type} [inst_179 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} (h : S ≤ T), interOf U S ≤ interOf U T := by
    intro X ι inst_179 U S T h
    intro x hx
    have hx' := (mem_interOf U).1 hx
    exact (mem_interOf U).2 (fun i hi => hx' i (h hi))

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread in
  let interDiagram : ∀ {X : Scheme.{u}} {ι : Type} [inst_180 : DecidableEq ι] (U : ι → X.Opens), NS ι ⥤ Scheme.{u} :=
    fun {X : Scheme.{u}} {ι : Type} [inst_180 : DecidableEq ι] (U : ι → X.Opens) => {
      obj S := interOf U S
      map f := X.homOfLE (interOf_mono U (leOfHom f))
      map_id S := X.homOfLE_rfl _
      map_comp f g := (X.homOfLE_homOfLE _ _).symm }

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread in
  haveI anonInst1 : ∀ {X : Scheme.{u}} {ι : Type} [inst_181 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι) (T : NS ι) (f : S ⟶ T), IsOpenImmersion ((interDiagram U).map f) := by
    intro X ι inst_181 U S T f
    dsimp [interDiagram]; infer_instance

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread in
  let unionNS : ∀ {ι : Type} [inst_182 : DecidableEq ι] (S : NS ι) (T : NS ι), NS ι :=
    fun {ι : Type} [inst_182 : DecidableEq ι] (S : NS ι) (T : NS ι) => 
      OrderDual.toDual ⟨(OrderDual.ofDual S).1 ∪ (OrderDual.ofDual T).1,
        (OrderDual.ofDual S).2.mono Finset.subset_union_left⟩

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread in
  have unionNS_le_left : ∀ {ι : Type} [inst_183 : DecidableEq ι] (S : NS ι) (T : NS ι), unionNS S T ≤ S := by
    intro ι inst_183 S T
    exact fun _ h => Finset.mem_union_left _ h

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread in
  have unionNS_le_right : ∀ {ι : Type} [inst_184 : DecidableEq ι] (S : NS ι) (T : NS ι), unionNS S T ≤ T := by
    intro ι inst_184 S T
    exact fun _ h => Finset.mem_union_right _ h

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread in
  have mem_interOf_union : ∀ {X : Scheme.{u}} {ι : Type} [inst_185 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} {x : X} (hS : x ∈ interOf U S) (hT : x ∈ interOf U T), x ∈ interOf U (unionNS S T) := by
    intro X ι inst_185 U S T x hS hT
    rw [mem_interOf] at hS hT ⊢
    intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · exact hS i h
    · exact hT i h

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread in
  have interDiagram_map_val : ∀ {X : Scheme.{u}} {ι : Type} [inst_186 : DecidableEq ι] (U : ι → X.Opens) {A : NS ι} {B : NS ι} (f : A ⟶ B) (x : interOf U A), @Subtype.val X (· ∈ interOf U B) ((interDiagram U).map f x) = x.1 := by
    intro X ι inst_186 U A B f x
    exact
      X.homOfLE_apply (interOf_mono U (leOfHom f)) x

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread in
  haveI anonInst2 : ∀ {X : Scheme.{u}} {ι : Type} [inst_187 : DecidableEq ι] (U : ι → X.Opens), (interDiagram U ⋙ Scheme.forget).IsLocallyDirected := by
    intro X ι inst_187 U
    constructor
    intro S T K fS fT xS xT h
    change ↥(interOf U S) at xS
    change ↥(interOf U T) at xT
    change (interDiagram U).map fS xS = (interDiagram U).map fT xT at h
    have h' : (xS : X) = (xT : X) :=
      (interDiagram_map_val U fS xS).symm.trans ((congrArg Subtype.val h).trans
        (interDiagram_map_val U fT xT))
    refine ⟨unionNS S T, homOfLE (unionNS_le_left S T), homOfLE (unionNS_le_right S T),
      ⟨xS.1, mem_interOf_union U xS.2 (h' ▸ xT.2)⟩, ?_, ?_⟩
    · exact Subtype.ext (interDiagram_map_val U (homOfLE (unionNS_le_left S T)) _)
    · exact Subtype.ext ((interDiagram_map_val U (homOfLE (unionNS_le_right S T)) _).trans h')

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread in
  let interCocone : ∀ {X : Scheme.{u}} {ι : Type} [inst_188 : DecidableEq ι] (U : ι → X.Opens), Cocone (interDiagram U) :=
    fun {X : Scheme.{u}} {ι : Type} [inst_188 : DecidableEq ι] (U : ι → X.Opens) => {
      pt := X
      ι := { app S := (interOf U S).ι
             naturality S T f := by simp [interDiagram] } }

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread in
  haveI anonInst3 : ∀ {X : Scheme.{u}} {ι : Type} [inst_189 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι), IsOpenImmersion ((interCocone U).ι.app S) := by
    intro X ι inst_189 U S
    exact
      inferInstanceAs (IsOpenImmersion (interOf U S).ι)

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread in
  haveI anonInst4 : ∀ {ι : Type}, Small.{u} (NS ι) := by
    intro ι
    have : Small.{0} (NS ι) := small_self _
    exact small_lift _

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread in
  have isIso_interCocone : ∀ {X : Scheme.{u}} {ι : Type} [inst_190 : DecidableEq ι] (U : ι → X.Opens) (hU : ∀ x : X, ∃ i, x ∈ U i), IsIso (colimit.desc (interDiagram U) (interCocone U)) := by
    intro X ι inst_190 U hU
    apply isIso_colimit_desc
    · intro x
      change ↥X at x
      obtain ⟨i, hi⟩ := hU x
      refine ⟨OrderDual.toDual ⟨{i}, Finset.singleton_nonempty i⟩, ⟨x, ?_⟩, rfl⟩
      rw [mem_interOf]; simpa using hi
    · intro S T xS xT h
      change ↥(interOf U S) at xS
      change ↥(interOf U T) at xT
      have h' : (xS : X) = (xT : X) := h
      refine ⟨unionNS S T, homOfLE (unionNS_le_left S T), homOfLE (unionNS_le_right S T),
        ⟨xS.1, mem_interOf_union U xS.2 (h' ▸ xT.2)⟩, ?_, ?_⟩
      · exact Subtype.ext (interDiagram_map_val U (homOfLE (unionNS_le_left S T)) _)
      · exact Subtype.ext ((interDiagram_map_val U (homOfLE (unionNS_le_right S T)) _).trans h')

  try clear_value unionNS
  try clear_value interOf

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have interOf_eq_cons : ∀ {X : Scheme.{u}} {ι : Type} [inst_191 : DecidableEq ι] (U : ι → X.Opens) (a : ι) (s : Finset ι) (h : a ∉ s) (hs : s.Nonempty), interOf U (OrderDual.toDual ⟨Finset.cons a s h, Finset.cons_nonempty h⟩) =
        U a ⊓ interOf U (OrderDual.toDual ⟨s, hs⟩) := by
    intro X ι inst_191 U a s h hs
    ext x
    simp only [SetLike.mem_coe, TopologicalSpace.Opens.mem_inf]
    rw [mem_interOf, mem_interOf]
    simp

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have interOf_eq_singleton : ∀ {X : Scheme.{u}} {ι : Type} [inst_192 : DecidableEq ι] (U : ι → X.Opens) (a : ι), interOf U (OrderDual.toDual ⟨{a}, Finset.singleton_nonempty a⟩) = U a := by
    intro X ι inst_192 U a
    ext x
    simp only [SetLike.mem_coe]
    rw [mem_interOf]
    simp

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have isAffineOpen_interOf : ∀ {k : Type u} [inst_193 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_194 : DecidableEq ι] (U : ι → X.Opens) [inst_195 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsAffineOpen (interOf U S) := by
    intro k inst_193 X sX ι inst_194 U inst_195 hU S
    have key := (isAffineHom_diagonal_iff (f := sX)).mp inferInstance ⊤ (isAffineOpen_top _)
    obtain ⟨s, hs⟩ := S
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => erw [interOf_eq_singleton]; exact hU a
    | cons a s h hs ih =>
      erw [interOf_eq_cons U a s h hs]
      exact key _ (by simp) _ (by simp) (hU a) ih

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  let AS : ∀ {k : Type u} [inst_196 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι), Type u :=
    fun {k : Type u} [inst_196 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι) => Function.const _ Γ(X, interOf U S) sX

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  letI anonInst5 : ∀ {k : Type u} [inst_197 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι), CommRing (AS sX U S) :=
    fun {k : Type u} [inst_197 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι) => (inferInstance : CommRing Γ(X, interOf U S))

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have le_preimage_top : ∀ {k : Type u} [inst_198 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_199 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι), interOf U S ≤ sX ⁻¹ᵁ ⊤ := by
    intro k inst_198 X sX ι inst_199 U S
    rw [Scheme.Hom.preimage_top]; exact le_top

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  let phiS : ∀ {k : Type u} [inst_200 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_201 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι), k →+* AS sX U S :=
    fun {k : Type u} [inst_200 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_201 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι) => 
      (sX.appLE ⊤ (interOf U S) (le_preimage_top sX U S)).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  letI anonInst6 : ∀ {k : Type u} [inst_202 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_203 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι), Algebra k (AS sX U S) :=
    fun {k : Type u} [inst_202 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_203 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι) => (phiS sX U S).toAlgebra

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have algebraMap_AS : ∀ {k : Type u} [inst_204 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_205 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι) (c : k), algebraMap k (AS sX U S) c = (sX.appLE ⊤ (interOf U S) (le_preimage_top sX U S)).hom
        ((Scheme.ΓSpecIso (.of k)).inv.hom c) := by
    intro k inst_204 X sX ι inst_205 U S c
    exact rfl

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  let resAS : ∀ {k : Type u} [inst_206 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_207 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} (h : S ≤ T), AS sX U T →ₐ[k] AS sX U S :=
    fun {k : Type u} [inst_206 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_207 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} (h : S ≤ T) => {
      toRingHom := (X.presheaf.map (homOfLE (interOf_mono U h)).op).hom
      commutes' c := by
        change (X.presheaf.map (homOfLE (interOf_mono U h)).op).hom
          ((sX.appLE ⊤ (interOf U T) (le_preimage_top sX U T)).hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)) =
          (sX.appLE ⊤ (interOf U S) (le_preimage_top sX U S)).hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)
        erw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map] }

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have resAS_apply : ∀ {k : Type u} [inst_208 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_209 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} (h : S ≤ T) (x : AS sX U T), resAS sX U h x = (X.presheaf.map (homOfLE (interOf_mono U h)).op).hom x := by
    intro k inst_208 X sX ι inst_209 U S T h x
    exact rfl

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have resAS_comp : ∀ {k : Type u} [inst_210 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_211 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} {V : NS ι} (h1 : S ≤ T) (h2 : T ≤ V) (x : AS sX U V), resAS sX U h1 (resAS sX U h2 x) = resAS sX U (h1.trans h2) x := by
    intro k inst_210 X sX ι inst_211 U S T V h1 h2 x
    change (X.presheaf.map (homOfLE (interOf_mono U h2)).op ≫
      X.presheaf.map (homOfLE (interOf_mono U h1)).op).hom x = _
    rw [← Functor.map_comp]
    rfl

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have resAS_refl : ∀ {k : Type u} [inst_212 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_213 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι) (x : AS sX U S), resAS sX U (le_refl S) x = x := by
    intro k inst_212 X sX ι inst_213 U S x
    rw [resAS_apply sX U (le_refl S)]
    have : (homOfLE (interOf_mono U (le_refl S))).op = 𝟙 (op (interOf U S)) := rfl
    rw [this, CategoryTheory.Functor.map_id]
    rfl

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have finiteType_AS : ∀ {k : Type u} [inst_214 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_215 : DecidableEq ι] (U : ι → X.Opens) [inst_216 : IsSeparated sX] [inst_217 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Algebra.FiniteType k (AS sX U S) := by
    intro k inst_214 X sX ι inst_215 U inst_216 inst_217 hU S
    have h1 : (sX.appLE ⊤ (interOf U S) (le_preimage_top sX U S)).hom.FiniteType :=
      HasRingHomProperty.appLE (P := @LocallyOfFiniteType) sX inferInstance
        ⟨⊤, isAffineOpen_top _⟩ ⟨interOf U S, isAffineOpen_interOf sX U hU S⟩ (by simp)
    have h2 : (Scheme.ΓSpecIso (.of k)).inv.hom.FiniteType :=
      RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (.of k)).inv).2
    exact h1.comp h2

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  let genSet : ∀ {k : Type u} [inst_218 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_219 : DecidableEq ι] (U : ι → X.Opens) [inst_220 : IsSeparated sX] [inst_221 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Finset (AS sX U S) :=
    fun {k : Type u} [inst_218 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_219 : DecidableEq ι] (U : ι → X.Opens) [inst_220 : IsSeparated sX] [inst_221 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) => 
      Classical.choose (finiteType_AS sX U hU S).out

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have adjoin_genSet : ∀ {k : Type u} [inst_222 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_223 : DecidableEq ι] (U : ι → X.Opens) [inst_224 : IsSeparated sX] [inst_225 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Algebra.adjoin k (genSet sX U hU S : Set (AS sX U S)) = ⊤ := by
    intro k inst_222 X sX ι inst_223 U inst_224 inst_225 hU S
    exact
      Classical.choose_spec (finiteType_AS sX U hU S).out

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  let nGen : ∀ {k : Type u} [inst_226 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_227 : DecidableEq ι] (U : ι → X.Opens) [inst_228 : IsSeparated sX] [inst_229 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), ℕ :=
    fun {k : Type u} [inst_226 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_227 : DecidableEq ι] (U : ι → X.Opens) [inst_228 : IsSeparated sX] [inst_229 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) => (genSet sX U hU S).card

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  let ggX : ∀ {k : Type u} [inst_230 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_231 : DecidableEq ι] (U : ι → X.Opens) [inst_232 : IsSeparated sX] [inst_233 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Fin (nGen sX U hU S) → AS sX U S :=
    fun {k : Type u} [inst_230 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_231 : DecidableEq ι] (U : ι → X.Opens) [inst_232 : IsSeparated sX] [inst_233 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) => 
      fun i => ((genSet sX U hU S).equivFin.symm i).1

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have range_ggX : ∀ {k : Type u} [inst_234 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_235 : DecidableEq ι] (U : ι → X.Opens) [inst_236 : IsSeparated sX] [inst_237 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Set.range (ggX sX U hU S) = (genSet sX U hU S : Set (AS sX U S)) := by
    intro k inst_234 X sX ι inst_235 U inst_236 inst_237 hU S
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact ((genSet sX U hU S).equivFin.symm i).2
    · intro ha
      exact ⟨(genSet sX U hU S).equivFin ⟨a, ha⟩, by simp [ggX]⟩

  clear_value genSet nGen ggX

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  let genX : ∀ {k : Type u} [inst_238 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_239 : DecidableEq ι] (U : ι → X.Opens) [inst_240 : IsSeparated sX] [inst_241 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Var (fun T => Fin (nGen sX U hU T)) S → AS sX U S :=
    fun {k : Type u} [inst_238 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_239 : DecidableEq ι] (U : ι → X.Opens) [inst_240 : IsSeparated sX] [inst_241 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) => 
      gen (AS sX U) (fun h => resAS sX U h) (fun T => Fin (nGen sX U hU T)) (ggX sX U hU) S

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have adjoin_genX : ∀ {k : Type u} [inst_242 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_243 : DecidableEq ι] (U : ι → X.Opens) [inst_244 : IsSeparated sX] [inst_245 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Algebra.adjoin k (Set.range (genX sX U hU S)) = ⊤ := by
    intro k inst_242 X sX ι inst_243 U inst_244 inst_245 hU S
    rw [eq_top_iff, ← adjoin_genSet sX U hU S, ← range_ggX sX U hU S]
    apply Algebra.adjoin_mono
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨⟨S, le_refl S⟩, i⟩, ?_⟩
    change resAS sX U (le_refl S) (ggX sX U hU S i) = ggX sX U hU S i
    exact resAS_refl sX U S _

  clear_value gen incl

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  let mX : ∀ {k : Type u} [inst_246 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_247 : DecidableEq ι] (U : ι → X.Opens) [inst_248 : IsSeparated sX] [inst_249 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), NS ι → Type :=
    fun {k : Type u} [inst_246 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_247 : DecidableEq ι] (U : ι → X.Opens) [inst_248 : IsSeparated sX] [inst_249 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => fun T => Fin (nGen sX U hU T)

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  haveI anonInst7 : ∀ {k : Type u} [inst_250 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_251 : DecidableEq ι] (U : ι → X.Opens) [inst_252 : IsSeparated sX] [inst_253 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Finite (Var (mX sX U hU) S) := by
    intro k inst_250 X sX ι inst_251 U inst_252 inst_253 hU S
    exact inferInstance

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  let kerGens : ∀ {k : Type u} [inst_254 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_255 : DecidableEq ι] (U : ι → X.Opens) [inst_256 : IsSeparated sX] [inst_257 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Finset (MvPolynomial (Var (mX sX U hU) S) k) :=
    fun {k : Type u} [inst_254 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_255 : DecidableEq ι] (U : ι → X.Opens) [inst_256 : IsSeparated sX] [inst_257 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) => 
      Classical.choose (IsNoetherian.noetherian (RingHom.ker (aeval (R := k) (genX sX U hU S))))

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have span_kerGens : ∀ {k : Type u} [inst_258 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_259 : DecidableEq ι] [inst_260 : Fintype ι] (U : ι → X.Opens) [inst_261 : IsSeparated sX] [inst_262 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Ideal.span (kerGens sX U hU S : Set (MvPolynomial (Var (mX sX U hU) S) k)) =
        RingHom.ker (aeval (R := k) (genX sX U hU S)) := by
    intro k inst_258 X sX ι inst_259 inst_260 U inst_261 inst_262 hU S
    exact
      Classical.choose_spec (IsNoetherian.noetherian (RingHom.ker (aeval (R := k) (genX sX U hU S))))

  clear_value kerGens

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  let coeffSet : ∀ {k : Type u} [inst_263 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_264 : DecidableEq ι] (U : ι → X.Opens) [inst_265 : IsSeparated sX] [inst_266 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Set k :=
    fun {k : Type u} [inst_263 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_264 : DecidableEq ι] (U : ι → X.Opens) [inst_265 : IsSeparated sX] [inst_266 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => ⋃ S : NS ι, ⋃ p ∈ kerGens sX U hU S, (p.coeffs : Set k)

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have mem_coeffSet : ∀ {k : Type u} [inst_267 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_268 : DecidableEq ι] [inst_269 : Fintype ι] (U : ι → X.Opens) [inst_270 : IsSeparated sX] [inst_271 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (c : k), c ∈ coeffSet sX U hU ↔ ∃ S : NS ι, ∃ p ∈ kerGens sX U hU S, c ∈ (p.coeffs : Set k) := by
    intro k inst_267 X sX ι inst_268 inst_269 U inst_270 inst_271 hU c
    simp only [coeffSet, Set.mem_iUnion, exists_prop]

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have coeffSet_finite : ∀ {k : Type u} [inst_272 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_273 : DecidableEq ι] [inst_274 : Fintype ι] (U : ι → X.Opens) [inst_275 : IsSeparated sX] [inst_276 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), (coeffSet sX U hU).Finite := by
    intro k inst_272 X sX ι inst_273 inst_274 U inst_275 inst_276 hU
    refine Set.finite_iUnion fun S => ?_
    exact Set.Finite.biUnion (kerGens sX U hU S).finite_toSet fun p _ => p.coeffs.finite_toSet

  clear_value coeffSet

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  haveI anonInst8 : ∀ {k : Type u} [inst_277 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_278 : DecidableEq ι] [inst_279 : Fintype ι] (U : ι → X.Opens) [inst_280 : IsSeparated sX] [inst_281 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Small.{0} (coeffSet sX U hU) := by
    intro k inst_277 X sX ι inst_278 inst_279 U inst_280 inst_281 hU
    haveI := (coeffSet_finite sX U hU).to_subtype
    exact Countable.toSmall _

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  let k0s : ∀ {k : Type u} [inst_282 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_283 : DecidableEq ι] [inst_284 : Fintype ι] (U : ι → X.Opens) [inst_285 : IsSeparated sX] [inst_286 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_287 : PerfectField k], Subfield k :=
    fun {k : Type u} [inst_282 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_283 : DecidableEq ι] [inst_284 : Fintype ι] (U : ι → X.Opens) [inst_285 : IsSeparated sX] [inst_286 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_287 : PerfectField k] => 
      Classical.choose (exists_small_perfect_subfield (coeffSet sX U hU))

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have coeffSet_subset : ∀ {k : Type u} [inst_288 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_289 : DecidableEq ι] [inst_290 : Fintype ι] (U : ι → X.Opens) [inst_291 : IsSeparated sX] [inst_292 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_293 : PerfectField k], coeffSet sX U hU ⊆ k0s sX U hU := by
    intro k inst_288 X sX ι inst_289 inst_290 U inst_291 inst_292 hU inst_293
    exact
      (Classical.choose_spec (exists_small_perfect_subfield (coeffSet sX U hU))).1

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  haveI small_k0s : ∀ {k : Type u} [inst_294 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_295 : DecidableEq ι] [inst_296 : Fintype ι] (U : ι → X.Opens) [inst_297 : IsSeparated sX] [inst_298 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_299 : PerfectField k], Small.{0} (k0s sX U hU) := by
    intro k inst_294 X sX ι inst_295 inst_296 U inst_297 inst_298 hU inst_299
    exact
      (Classical.choose_spec (exists_small_perfect_subfield (coeffSet sX U hU))).2.1

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  haveI perfectField_k0s : ∀ {k : Type u} [inst_300 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_301 : DecidableEq ι] [inst_302 : Fintype ι] (U : ι → X.Opens) [inst_303 : IsSeparated sX] [inst_304 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_305 : PerfectField k], PerfectField (k0s sX U hU) := by
    intro k inst_300 X sX ι inst_301 inst_302 U inst_303 inst_304 hU inst_305
    exact
      (Classical.choose_spec (exists_small_perfect_subfield (coeffSet sX U hU))).2.2

  clear_value k0s

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have hkerX : ∀ {k : Type u} [inst_306 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_307 : DecidableEq ι] [inst_308 : Fintype ι] (U : ι → X.Opens) [inst_309 : IsSeparated sX] [inst_310 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_311 : PerfectField k] (S : NS ι), RingHom.ker (aeval (R := k) (genX sX U hU S)) ≤
        (I0 (k0 := k0s sX U hU) (genX sX U hU S)).map
          (MvPolynomial.map (algebraMap (k0s sX U hU) k)) := by
    intro k inst_306 X sX ι inst_307 inst_308 U inst_309 inst_310 hU inst_311 S
    refine hker_of_coeffs (genX sX U hU S) (kerGens sX U hU S : Set _) (span_kerGens sX U hU S) ?_
    intro p hp c hc
    have : c ∈ coeffSet sX U hU := (mem_coeffSet sX U hU c).2 ⟨S, p, hp, hc⟩
    exact ⟨⟨c, coeffSet_subset sX U hU this⟩, rfl⟩

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  let MX : ∀ {k : Type u} [inst_312 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_313 : DecidableEq ι] [inst_314 : Fintype ι] (U : ι → X.Opens) [inst_315 : IsSeparated sX] [inst_316 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_317 : PerfectField k] (S : NS ι), Type u :=
    fun {k : Type u} [inst_312 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_313 : DecidableEq ι] [inst_314 : Fintype ι] (U : ι → X.Opens) [inst_315 : IsSeparated sX] [inst_316 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_317 : PerfectField k] (S : NS ι) => model (k0 := k0s sX U hU) (genX sX U hU S)

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  let eX : ∀ {k : Type u} [inst_318 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_319 : DecidableEq ι] [inst_320 : Fintype ι] (U : ι → X.Opens) [inst_321 : IsSeparated sX] [inst_322 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_323 : PerfectField k] (S : NS ι), k ⊗[k0s sX U hU] MX sX U hU S ≃ₐ[k] AS sX U S :=
    fun {k : Type u} [inst_318 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_319 : DecidableEq ι] [inst_320 : Fintype ι] (U : ι → X.Opens) [inst_321 : IsSeparated sX] [inst_322 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_323 : PerfectField k] (S : NS ι) => 
      modelEquiv (genX sX U hU S) (adjoin_genX sX U hU S) (hkerX sX U hU S)

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  let mmX : ∀ {k : Type u} [inst_324 : Field k] [inst_325 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_326 : DecidableEq ι] [inst_327 : Fintype ι] (U : ι → X.Opens) [inst_328 : IsSeparated sX] [inst_329 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), MX sX U hU T →ₐ[k0s sX U hU] MX sX U hU S :=
    fun {k : Type u} [inst_324 : Field k] [inst_325 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_326 : DecidableEq ι] [inst_327 : Fintype ι] (U : ι → X.Opens) [inst_328 : IsSeparated sX] [inst_329 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T) => 
      modelMap (m := mX sX U hU) (gg := ggX sX U hU) (fun h1 h2 x => resAS_comp sX U h1 h2 x) h

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have mmX_id : ∀ {k : Type u} [inst_330 : Field k] [inst_331 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_332 : DecidableEq ι] [inst_333 : Fintype ι] (U : ι → X.Opens) [inst_334 : IsSeparated sX] [inst_335 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) (x : MX sX U hU S), mmX sX U hU (le_refl S) x = x := by
    intro k inst_330 inst_331 X sX ι inst_332 inst_333 U inst_334 inst_335 hU S x
    exact
      modelMap_id (fun h1 h2 x => resAS_comp sX U h1 h2 x) S x

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have mmX_comp : ∀ {k : Type u} [inst_336 : Field k] [inst_337 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_338 : DecidableEq ι] [inst_339 : Fintype ι] (U : ι → X.Opens) [inst_340 : IsSeparated sX] [inst_341 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} {V : NS ι} (h1 : S ≤ T) (h2 : T ≤ V) (x : MX sX U hU V), mmX sX U hU h1 (mmX sX U hU h2 x) = mmX sX U hU (h1.trans h2) x := by
    intro k inst_336 inst_337 X sX ι inst_338 inst_339 U inst_340 inst_341 hU S T V h1 h2 x
    exact
      modelMap_comp (fun h1 h2 x => resAS_comp sX U h1 h2 x) h1 h2 x

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  let deltaX : ∀ {k : Type u} [inst_342 : Field k] [inst_343 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_344 : DecidableEq ι] [inst_345 : Fintype ι] (U : ι → X.Opens) [inst_346 : IsSeparated sX] [inst_347 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), MX sX U hU S →+* AS sX U S :=
    fun {k : Type u} [inst_342 : Field k] [inst_343 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_344 : DecidableEq ι] [inst_345 : Fintype ι] (U : ι → X.Opens) [inst_346 : IsSeparated sX] [inst_347 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) => 
      (eX sX U hU S).toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have deltaX_apply : ∀ {k : Type u} [inst_348 : Field k] [inst_349 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_350 : DecidableEq ι] [inst_351 : Fintype ι] (U : ι → X.Opens) [inst_352 : IsSeparated sX] [inst_353 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) (x : MX sX U hU S), deltaX sX U hU S x = eX sX U hU S ((1 : k) ⊗ₜ x) := by
    intro k inst_348 inst_349 X sX ι inst_350 inst_351 U inst_352 inst_353 hU S x
    exact rfl

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have deltaX_mmX : ∀ {k : Type u} [inst_354 : Field k] [inst_355 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_356 : DecidableEq ι] [inst_357 : Fintype ι] (U : ι → X.Opens) [inst_358 : IsSeparated sX] [inst_359 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T) (x : MX sX U hU T), deltaX sX U hU S (mmX sX U hU h x) = resAS sX U h (deltaX sX U hU T x) := by
    intro k inst_354 inst_355 X sX ι inst_356 inst_357 U inst_358 inst_359 hU S T h x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [deltaX_apply, deltaX_apply]
    exact compMap_modelMap (m := mX sX U hU) (gg := ggX sX U hU)
      (fun h1 h2 x => resAS_comp sX U h1 h2 x) h 1 q

  clear_value eX I0 modelToA compMap invPoly invMap modelEquiv modelMap

  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  have isPushout_X : ∀ {k : Type u} [inst_360 : Field k] [inst_361 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_362 : DecidableEq ι] [inst_363 : Fintype ι] (U : ι → X.Opens) [inst_364 : IsSeparated sX] [inst_365 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsPushout (CommRingCat.ofHom (algebraMap (k0s sX U hU) k))
        (CommRingCat.ofHom (algebraMap (k0s sX U hU) (MX sX U hU S)))
        (CommRingCat.ofHom (algebraMap k (AS sX U S))) (CommRingCat.ofHom (deltaX sX U hU S)) := by
    intro k inst_360 inst_361 X sX ι inst_362 inst_363 U inst_364 inst_365 hU S
    refine (CommRingCat.isPushout_tensorProduct (k0s sX U hU) k (MX sX U hU S)).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (eX sX U hU S).toRingEquiv.toCommRingCatIso
      (by simp) (by simp) ?_ ?_
    · ext c
      exact (eX sX U hU S).commutes c
    · rfl

  try clear_value deltaX
  try clear_value mmX

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial in
  have isPullback_X : ∀ {k : Type u} [inst_366 : Field k] [inst_367 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_368 : DecidableEq ι] [inst_369 : Fintype ι] (U : ι → X.Opens) [inst_370 : IsSeparated sX] [inst_371 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsPullback (Spec.map (CommRingCat.ofHom (deltaX sX U hU S)))
        (Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S))))
        (Spec.map (CommRingCat.ofHom (algebraMap (k0s sX U hU) (MX sX U hU S))))
        (Spec.map (CommRingCat.ofHom (algebraMap (k0s sX U hU) k))) := by
    intro k inst_366 inst_367 X sX ι inst_368 inst_369 U inst_370 inst_371 hU S
    exact
      (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_X sX U hU S)).flip

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial in
  have SpecMap_res_gamma : ∀ {k : Type u} [inst_372 : Field k] [inst_373 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_374 : DecidableEq ι] [inst_375 : Fintype ι] (U : ι → X.Opens) [inst_376 : IsSeparated sX] [inst_377 : LocallyOfFiniteType sX] {S : NS ι} {T : NS ι} (h : S ≤ T), (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U T)))) =
        Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S))) := by
    intro k inst_372 inst_373 X sX ι inst_374 inst_375 U inst_376 inst_377 S T h
    rw [← Spec.map_comp]
    congr 1
    ext c
    exact (resAS sX U h).commutes c

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial in
  have SpecMap_mm_alpha : ∀ {k : Type u} [inst_378 : Field k] [inst_379 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_380 : DecidableEq ι] [inst_381 : Fintype ι] (U : ι → X.Opens) [inst_382 : IsSeparated sX] [inst_383 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), (Spec.map (CommRingCat.ofHom (mmX sX U hU h).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (k0s sX U hU) (MX sX U hU T)))) =
        Spec.map (CommRingCat.ofHom (algebraMap (k0s sX U hU) (MX sX U hU S))) := by
    intro k inst_378 inst_379 X sX ι inst_380 inst_381 U inst_382 inst_383 hU S T h
    rw [← Spec.map_comp]
    congr 1
    ext c
    exact (mmX sX U hU h).commutes c

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial in
  have SpecMap_delta_mm : ∀ {k : Type u} [inst_384 : Field k] [inst_385 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_386 : DecidableEq ι] [inst_387 : Fintype ι] (U : ι → X.Opens) [inst_388 : IsSeparated sX] [inst_389 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), (Spec.map (CommRingCat.ofHom (deltaX sX U hU S)) ≫
        Spec.map (CommRingCat.ofHom (mmX sX U hU h).toRingHom)) =
        Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (deltaX sX U hU T)) := by
    intro k inst_384 inst_385 X sX ι inst_386 inst_387 U inst_388 inst_389 hU S T h
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x => deltaX_mmX sX U hU h x)

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial in
  have isPullback_X_trans : ∀ {k : Type u} [inst_390 : Field k] [inst_391 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_392 : DecidableEq ι] [inst_393 : Fintype ι] (U : ι → X.Opens) [inst_394 : IsSeparated sX] [inst_395 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), IsPullback (Spec.map (CommRingCat.ofHom (deltaX sX U hU S)))
        (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom))
        (Spec.map (CommRingCat.ofHom (mmX sX U hU h).toRingHom))
        (Spec.map (CommRingCat.ofHom (deltaX sX U hU T))) := by
    intro k inst_390 inst_391 X sX ι inst_392 inst_393 U inst_394 inst_395 hU S T h
    refine IsPullback.of_bot ?_ (SpecMap_delta_mm sX U hU h) (isPullback_X sX U hU T)
    rw [SpecMap_res_gamma (sX := sX) (U := U) (h := h), SpecMap_mm_alpha (sX := sX) (U := U) (hU := hU) (h := h)]
    exact isPullback_X sX U hU S

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial in
  let fromSpecX : ∀ {k : Type u} [inst_396 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_397 : DecidableEq ι] (U : ι → X.Opens) [inst_398 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Spec (CommRingCat.of (AS sX U S)) ⟶ X :=
    fun {k : Type u} [inst_396 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_397 : DecidableEq ι] (U : ι → X.Opens) [inst_398 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) => 
      (isAffineOpen_interOf sX U hU S).fromSpec

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial in
  have fromSpecX_eq : ∀ {k : Type u} [inst_399 : Field k] [inst_400 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_401 : DecidableEq ι] [inst_402 : Fintype ι] (U : ι → X.Opens) [inst_403 : IsSeparated sX] [inst_404 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), fromSpecX sX U hU S = (isAffineOpen_interOf sX U hU S).fromSpec := by
    intro k inst_399 inst_400 X sX ι inst_401 inst_402 U inst_403 inst_404 hU S
    exact rfl

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial in
  have SpecMap_res_fromSpecX : ∀ {k : Type u} [inst_405 : Field k] [inst_406 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_407 : DecidableEq ι] [inst_408 : Fintype ι] (U : ι → X.Opens) [inst_409 : IsSeparated sX] [inst_410 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom) ≫ fromSpecX sX U hU T) =
        fromSpecX sX U hU S := by
    intro k inst_405 inst_406 X sX ι inst_407 inst_408 U inst_409 inst_410 hU S T h
    exact
      IsAffineOpen.map_fromSpec _ _ _

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial in
  have range_fromSpecX : ∀ {k : Type u} [inst_411 : Field k] [inst_412 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_413 : DecidableEq ι] [inst_414 : Fintype ι] (U : ι → X.Opens) [inst_415 : IsSeparated sX] [inst_416 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Set.range (fromSpecX sX U hU S) = (interOf U S : Set X) := by
    intro k inst_411 inst_412 X sX ι inst_413 inst_414 U inst_415 inst_416 hU S
    exact
      IsAffineOpen.range_fromSpec _

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial in
  have fromSpecX_sX : ∀ {k : Type u} [inst_417 : Field k] [inst_418 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_419 : DecidableEq ι] [inst_420 : Fintype ι] (U : ι → X.Opens) [inst_421 : IsSeparated sX] [inst_422 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (fromSpecX sX U hU S ≫ sX) = Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S))) := by
    intro k inst_417 inst_418 X sX ι inst_419 inst_420 U inst_421 inst_422 hU S
    have h := IsAffineOpen.SpecMap_appLE_fromSpec sX (isAffineOpen_top (Spec (.of k)))
      (isAffineOpen_interOf sX U hU S) (le_preimage_top sX U S)
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
    exact h.symm

  clear_value resAS anonInst6 phiS fromSpecX

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial in
  haveI anonInst9 : ∀ {k : Type u} [inst_423 : Field k] [inst_424 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_425 : DecidableEq ι] [inst_426 : Fintype ι] (U : ι → X.Opens) [inst_427 : IsSeparated sX] [inst_428 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsOpenImmersion (fromSpecX sX U hU S) := by
    intro k inst_423 inst_424 X sX ι inst_425 inst_426 U inst_427 inst_428 hU S
    rw [fromSpecX_eq sX U hU S]; exact IsAffineOpen.isOpenImmersion_fromSpec _

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial in
  have isOpenImmersion_SpecRes : ∀ {k : Type u} [inst_429 : Field k] [inst_430 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_431 : DecidableEq ι] [inst_432 : Fintype ι] (U : ι → X.Opens) [inst_433 : IsSeparated sX] [inst_434 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), IsOpenImmersion (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom)) := by
    intro k inst_429 inst_430 X sX ι inst_431 inst_432 U inst_433 inst_434 hU S T h
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom) ≫
        fromSpecX sX U hU T) := by
      rw [SpecMap_res_fromSpecX (sX := sX) (U := U) (hU := hU) (h := h)]; infer_instance
    exact IsOpenImmersion.of_comp _ (fromSpecX sX U hU T)

  exact ⟨@I0, @gen, @interOf, @interOf_mono, @anonInst1, @unionNS, @unionNS_le_left, @unionNS_le_right, @mem_interOf_union, @anonInst2, @anonInst3, @anonInst4, @isIso_interCocone, @isAffineOpen_interOf, @anonInst6, @resAS, @resAS_comp, @nGen, @ggX, @anonInst7, @coeffSet, @anonInst8, @k0s, @small_k0s, @perfectField_k0s, @mmX, @mmX_id, @mmX_comp, @deltaX, @isPullback_X, @SpecMap_res_gamma, @isPullback_X_trans, @fromSpecX, @fromSpecX_eq, @SpecMap_res_fromSpecX, @range_fromSpecX, @fromSpecX_sX, @anonInst9, @isOpenImmersion_SpecRes, trivial⟩

open Cardinal TensorProduct MvPolynomial OMASpread CategoryTheory Limits AlgebraicGeometry Opposite OMAULift OMAFpqc in
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem blockB2 :
    ∀ (L : Scheme.{0} ⥤ Scheme.{u}) (θ : ∀ X : Scheme.{0}, X ≃ₜ L.obj X) (LS : ∀ R : CommRingCat.{0}, L.obj (Spec R) ≅ Spec (CommRingCat.of (ULift.{u} R))) (LS_nat : ∀ {R R' : CommRingCat.{0}} (φ : R ⟶ R'), CategoryTheory.CategoryStruct.comp (L.map (Spec.map φ)) (LS R).hom = CategoryTheory.CategoryStruct.comp (LS R').hom (Spec.map (CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp (φ.hom.comp ULift.ringEquiv.toRingHom))))) (isIntegral_schemeLift : ∀ (X : Scheme.{0}) [IsIntegral X], IsIntegral (L.obj X)) (schemeHomLift_isOpenImmersion : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f], IsOpenImmersion (L.map f)) (hasRes_schemeHomLift : ∀ {S X : Scheme.{0}} (sX : X ⟶ S), AlgebraicGeometry.Scheme.HasResolution sX → AlgebraicGeometry.Scheme.HasResolution (L.map sX)) (isOpenImmersion_of_schemeHomLift : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion (L.map f)], IsOpenImmersion f) (isSeparated_of_schemeHomLift : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [IsSeparated (L.map f)], IsSeparated f) (locallyOfFiniteType_of_schemeHomLift : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [LocallyOfFiniteType (L.map f)], LocallyOfFiniteType f) (isIntegral_of_schemeLift : ∀ (X : Scheme.{0}) [IsIntegral (L.obj X)], IsIntegral X) (schemeHomLift_pointsHomeo : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) (x : X), L.map f (θ X x) = θ Y (f x)),
    let schemeLiftFunctor : Scheme.{0} ⥤ Scheme.{u} := L;
    let schemeLift : Scheme.{0} → Scheme.{u} := fun X => L.obj X;
    let schemeHomLift : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y), schemeLift X ⟶ schemeLift Y := fun f => L.map f;
    let pointsHomeo : ∀ X : Scheme.{0}, X ≃ₜ schemeLift X := θ;
    let ringLift : CommRingCat.{0} ⥤ CommRingCat.{u} :=
        { obj := fun R => CommRingCat.of (ULift.{u} R)
          map := fun f => CommRingCat.ofHom
            (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom)) };
    ∀ (I0 : (∀ {k0 : Type u} {A : Type u} [inst_44 : Field k0] [inst_45 : CommRing A] [inst_46 : Algebra k0 A] {σ : Type} (g : σ → A), Ideal (MvPolynomial σ k0))),
    let model : (∀ {k0 : Type u} {A : Type u} [inst_47 : Field k0] [inst_48 : CommRing A] [inst_49 : Algebra k0 A] {σ : Type} (g : σ → A), Type _) :=
        (fun {k0 : Type u} {A : Type u} [inst_47 : Field k0] [inst_48 : CommRing A] [inst_49 : Algebra k0 A] {σ : Type} (g : σ → A) => MvPolynomial σ k0 ⧸ I0 (k0 := k0) g);
    let Var : (∀ {N : Type} [inst_120 : Preorder N] (m : N → Type) (S : N), Type) :=
        (fun {N : Type} [inst_120 : Preorder N] (m : N → Type) (S : N) => Σ T : {T : N // S ≤ T}, m T.1);
    ∀ (gen : (∀ {k : Type u} [inst_121 : Field k] {N : Type} [inst_122 : Preorder N] (A : N → Type u) [inst_123 : ∀ S, CommRing (A S)] [inst_124 : ∀ S, Algebra k (A S)] (res : ∀ {S T : N}, S ≤ T → A T →ₐ[k] A S) (m : N → Type) (gg : ∀ S, m S → A S) (S : N), Var m S → A S)),
    let NS : (∀ (ι : Type), Type) :=
        (fun (ι : Type) => (({S : Finset ι // S.Nonempty}) : Type)ᵒᵈ);
    ∀ (interOf : (∀ {X : Scheme.{u}} {ι : Type} (U : ι → X.Opens) (S : NS ι), X.Opens)),
    ∀ (interOf_mono : (∀ {X : Scheme.{u}} {ι : Type} [inst_179 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} (h : S ≤ T), interOf U S ≤ interOf U T)),
    let interDiagram : (∀ {X : Scheme.{u}} {ι : Type} [inst_180 : DecidableEq ι] (U : ι → X.Opens), NS ι ⥤ Scheme.{u}) :=
        (fun {X : Scheme.{u}} {ι : Type} [inst_180 : DecidableEq ι] (U : ι → X.Opens) => {
            obj S := interOf U S
            map f := X.homOfLE (interOf_mono U (leOfHom f))
            map_id S := X.homOfLE_rfl _
            map_comp f g := (X.homOfLE_homOfLE _ _).symm });
    ∀ (anonInst1 : (∀ {X : Scheme.{u}} {ι : Type} [inst_181 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι) (T : NS ι) (f : S ⟶ T), IsOpenImmersion ((interDiagram U).map f))),
    ∀ (unionNS : (∀ {ι : Type} [inst_182 : DecidableEq ι] (S : NS ι) (T : NS ι), NS ι)),
    ∀ (unionNS_le_left : (∀ {ι : Type} [inst_183 : DecidableEq ι] (S : NS ι) (T : NS ι), unionNS S T ≤ S)),
    ∀ (unionNS_le_right : (∀ {ι : Type} [inst_184 : DecidableEq ι] (S : NS ι) (T : NS ι), unionNS S T ≤ T)),
    ∀ (mem_interOf_union : (∀ {X : Scheme.{u}} {ι : Type} [inst_185 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} {x : X} (hS : x ∈ interOf U S) (hT : x ∈ interOf U T), x ∈ interOf U (unionNS S T))),
    ∀ (anonInst2 : (∀ {X : Scheme.{u}} {ι : Type} [inst_187 : DecidableEq ι] (U : ι → X.Opens), (interDiagram U ⋙ Scheme.forget).IsLocallyDirected)),
    let interCocone : (∀ {X : Scheme.{u}} {ι : Type} [inst_188 : DecidableEq ι] (U : ι → X.Opens), Cocone (interDiagram U)) :=
        (fun {X : Scheme.{u}} {ι : Type} [inst_188 : DecidableEq ι] (U : ι → X.Opens) => {
            pt := X
            ι := { app S := (interOf U S).ι
                   naturality S T f := by simp [interDiagram] } });
    ∀ (anonInst3 : (∀ {X : Scheme.{u}} {ι : Type} [inst_189 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι), IsOpenImmersion ((interCocone U).ι.app S))),
    ∀ (anonInst4 : (∀ {ι : Type}, Small.{u} (NS ι))),
    ∀ (isIso_interCocone : (∀ {X : Scheme.{u}} {ι : Type} [inst_190 : DecidableEq ι] (U : ι → X.Opens) (hU : ∀ x : X, ∃ i, x ∈ U i), IsIso (colimit.desc (interDiagram U) (interCocone U)))),
    ∀ (isAffineOpen_interOf : (∀ {k : Type u} [inst_193 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_194 : DecidableEq ι] (U : ι → X.Opens) [inst_195 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsAffineOpen (interOf U S))),
    let AS : (∀ {k : Type u} [inst_196 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι), Type u) :=
        (fun {k : Type u} [inst_196 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι) => Function.const _ Γ(X, interOf U S) sX);
    letI anonInst5 : (∀ {k : Type u} [inst_197 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι), CommRing (AS sX U S)) :=
        (fun {k : Type u} [inst_197 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι) => (inferInstance : CommRing Γ(X, interOf U S)));
    ∀ (anonInst6 : (∀ {k : Type u} [inst_202 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_203 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι), Algebra k (AS sX U S))),
    ∀ (resAS : (∀ {k : Type u} [inst_206 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_207 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} (h : S ≤ T), AS sX U T →ₐ[k] AS sX U S)),
    ∀ (resAS_comp : (∀ {k : Type u} [inst_210 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_211 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} {V : NS ι} (h1 : S ≤ T) (h2 : T ≤ V) (x : AS sX U V), resAS sX U h1 (resAS sX U h2 x) = resAS sX U (h1.trans h2) x)),
    ∀ (nGen : (∀ {k : Type u} [inst_226 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_227 : DecidableEq ι] (U : ι → X.Opens) [inst_228 : IsSeparated sX] [inst_229 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), ℕ)),
    ∀ (ggX : (∀ {k : Type u} [inst_230 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_231 : DecidableEq ι] (U : ι → X.Opens) [inst_232 : IsSeparated sX] [inst_233 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Fin (nGen sX U hU S) → AS sX U S)),
    let genX : (∀ {k : Type u} [inst_238 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_239 : DecidableEq ι] (U : ι → X.Opens) [inst_240 : IsSeparated sX] [inst_241 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Var (fun T => Fin (nGen sX U hU T)) S → AS sX U S) :=
        (fun {k : Type u} [inst_238 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_239 : DecidableEq ι] (U : ι → X.Opens) [inst_240 : IsSeparated sX] [inst_241 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) =>   gen (AS sX U) (fun h => resAS sX U h) (fun T => Fin (nGen sX U hU T)) (ggX sX U hU) S);
    let mX : (∀ {k : Type u} [inst_246 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_247 : DecidableEq ι] (U : ι → X.Opens) [inst_248 : IsSeparated sX] [inst_249 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), NS ι → Type) :=
        (fun {k : Type u} [inst_246 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_247 : DecidableEq ι] (U : ι → X.Opens) [inst_248 : IsSeparated sX] [inst_249 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => fun T => Fin (nGen sX U hU T));
    ∀ (anonInst7 : (∀ {k : Type u} [inst_250 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_251 : DecidableEq ι] (U : ι → X.Opens) [inst_252 : IsSeparated sX] [inst_253 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Finite (Var (mX sX U hU) S))),
    ∀ (coeffSet : (∀ {k : Type u} [inst_263 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_264 : DecidableEq ι] (U : ι → X.Opens) [inst_265 : IsSeparated sX] [inst_266 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Set k)),
    ∀ (anonInst8 : (∀ {k : Type u} [inst_277 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_278 : DecidableEq ι] [inst_279 : Fintype ι] (U : ι → X.Opens) [inst_280 : IsSeparated sX] [inst_281 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Small.{0} (coeffSet sX U hU))),
    ∀ (k0s : (∀ {k : Type u} [inst_282 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_283 : DecidableEq ι] [inst_284 : Fintype ι] (U : ι → X.Opens) [inst_285 : IsSeparated sX] [inst_286 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_287 : PerfectField k], Subfield k)),
    ∀ (small_k0s : (∀ {k : Type u} [inst_294 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_295 : DecidableEq ι] [inst_296 : Fintype ι] (U : ι → X.Opens) [inst_297 : IsSeparated sX] [inst_298 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_299 : PerfectField k], Small.{0} (k0s sX U hU))),
    ∀ (perfectField_k0s : (∀ {k : Type u} [inst_300 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_301 : DecidableEq ι] [inst_302 : Fintype ι] (U : ι → X.Opens) [inst_303 : IsSeparated sX] [inst_304 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_305 : PerfectField k], PerfectField (k0s sX U hU))),
    let MX : (∀ {k : Type u} [inst_312 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_313 : DecidableEq ι] [inst_314 : Fintype ι] (U : ι → X.Opens) [inst_315 : IsSeparated sX] [inst_316 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_317 : PerfectField k] (S : NS ι), Type u) :=
        (fun {k : Type u} [inst_312 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_313 : DecidableEq ι] [inst_314 : Fintype ι] (U : ι → X.Opens) [inst_315 : IsSeparated sX] [inst_316 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_317 : PerfectField k] (S : NS ι) => model (k0 := k0s sX U hU) (genX sX U hU S));
    ∀ (mmX : (∀ {k : Type u} [inst_324 : Field k] [inst_325 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_326 : DecidableEq ι] [inst_327 : Fintype ι] (U : ι → X.Opens) [inst_328 : IsSeparated sX] [inst_329 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), MX sX U hU T →ₐ[k0s sX U hU] MX sX U hU S)),
    ∀ (mmX_id : (∀ {k : Type u} [inst_330 : Field k] [inst_331 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_332 : DecidableEq ι] [inst_333 : Fintype ι] (U : ι → X.Opens) [inst_334 : IsSeparated sX] [inst_335 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) (x : MX sX U hU S), mmX sX U hU (le_refl S) x = x)),
    ∀ (mmX_comp : (∀ {k : Type u} [inst_336 : Field k] [inst_337 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_338 : DecidableEq ι] [inst_339 : Fintype ι] (U : ι → X.Opens) [inst_340 : IsSeparated sX] [inst_341 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} {V : NS ι} (h1 : S ≤ T) (h2 : T ≤ V) (x : MX sX U hU V), mmX sX U hU h1 (mmX sX U hU h2 x) = mmX sX U hU (h1.trans h2) x)),
    ∀ (deltaX : (∀ {k : Type u} [inst_342 : Field k] [inst_343 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_344 : DecidableEq ι] [inst_345 : Fintype ι] (U : ι → X.Opens) [inst_346 : IsSeparated sX] [inst_347 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), MX sX U hU S →+* AS sX U S)),
    ∀ (isPullback_X : (∀ {k : Type u} [inst_366 : Field k] [inst_367 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_368 : DecidableEq ι] [inst_369 : Fintype ι] (U : ι → X.Opens) [inst_370 : IsSeparated sX] [inst_371 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsPullback (Spec.map (CommRingCat.ofHom (deltaX sX U hU S)))
          (Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S))))
          (Spec.map (CommRingCat.ofHom (algebraMap (k0s sX U hU) (MX sX U hU S))))
          (Spec.map (CommRingCat.ofHom (algebraMap (k0s sX U hU) k))))),
    ∀ (SpecMap_res_gamma : (∀ {k : Type u} [inst_372 : Field k] [inst_373 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_374 : DecidableEq ι] [inst_375 : Fintype ι] (U : ι → X.Opens) [inst_376 : IsSeparated sX] [inst_377 : LocallyOfFiniteType sX] {S : NS ι} {T : NS ι} (h : S ≤ T), (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U T)))) =
          Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S))))),
    ∀ (isPullback_X_trans : (∀ {k : Type u} [inst_390 : Field k] [inst_391 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_392 : DecidableEq ι] [inst_393 : Fintype ι] (U : ι → X.Opens) [inst_394 : IsSeparated sX] [inst_395 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), IsPullback (Spec.map (CommRingCat.ofHom (deltaX sX U hU S)))
          (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom))
          (Spec.map (CommRingCat.ofHom (mmX sX U hU h).toRingHom))
          (Spec.map (CommRingCat.ofHom (deltaX sX U hU T))))),
    ∀ (fromSpecX : (∀ {k : Type u} [inst_396 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_397 : DecidableEq ι] (U : ι → X.Opens) [inst_398 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Spec (CommRingCat.of (AS sX U S)) ⟶ X)),
    ∀ (fromSpecX_eq : (∀ {k : Type u} [inst_399 : Field k] [inst_400 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_401 : DecidableEq ι] [inst_402 : Fintype ι] (U : ι → X.Opens) [inst_403 : IsSeparated sX] [inst_404 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), fromSpecX sX U hU S = (isAffineOpen_interOf sX U hU S).fromSpec)),
    ∀ (SpecMap_res_fromSpecX : (∀ {k : Type u} [inst_405 : Field k] [inst_406 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_407 : DecidableEq ι] [inst_408 : Fintype ι] (U : ι → X.Opens) [inst_409 : IsSeparated sX] [inst_410 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom) ≫ fromSpecX sX U hU T) =
          fromSpecX sX U hU S)),
    ∀ (range_fromSpecX : (∀ {k : Type u} [inst_411 : Field k] [inst_412 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_413 : DecidableEq ι] [inst_414 : Fintype ι] (U : ι → X.Opens) [inst_415 : IsSeparated sX] [inst_416 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Set.range (fromSpecX sX U hU S) = (interOf U S : Set X))),
    ∀ (fromSpecX_sX : (∀ {k : Type u} [inst_417 : Field k] [inst_418 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_419 : DecidableEq ι] [inst_420 : Fintype ι] (U : ι → X.Opens) [inst_421 : IsSeparated sX] [inst_422 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (fromSpecX sX U hU S ≫ sX) = Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S))))),
    ∀ (anonInst9 : (∀ {k : Type u} [inst_423 : Field k] [inst_424 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_425 : DecidableEq ι] [inst_426 : Fintype ι] (U : ι → X.Opens) [inst_427 : IsSeparated sX] [inst_428 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsOpenImmersion (fromSpecX sX U hU S))),
    ∀ (isOpenImmersion_SpecRes : (∀ {k : Type u} [inst_429 : Field k] [inst_430 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_431 : DecidableEq ι] [inst_432 : Fintype ι] (U : ι → X.Opens) [inst_433 : IsSeparated sX] [inst_434 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), IsOpenImmersion (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom)))),
    let K0 : (∀ {k : Type u} [inst_435 : Field k] [inst_436 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_437 : DecidableEq ι] [inst_438 : Fintype ι] (U : ι → X.Opens) [inst_439 : IsSeparated sX] [inst_440 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Type) :=
        (fun {k : Type u} [inst_435 : Field k] [inst_436 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_437 : DecidableEq ι] [inst_438 : Fintype ι] (U : ι → X.Opens) [inst_439 : IsSeparated sX] [inst_440 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => Shrink.{0} (k0s sX U hU));
    ∃ (anonInst10 : (∀ {k : Type u} [inst_447 : Field k] [inst_448 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_449 : DecidableEq ι] [inst_450 : Fintype ι] (U : ι → X.Opens) [inst_451 : IsSeparated sX] [inst_452 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), PerfectField (K0 sX U hU))),
    let M0 : (∀ {k : Type u} [inst_453 : Field k] [inst_454 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_455 : DecidableEq ι] [inst_456 : Fintype ι] (U : ι → X.Opens) [inst_457 : IsSeparated sX] [inst_458 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Type) :=
        (fun {k : Type u} [inst_453 : Field k] [inst_454 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_455 : DecidableEq ι] [inst_456 : Fintype ι] (U : ι → X.Opens) [inst_457 : IsSeparated sX] [inst_458 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) => Shrink.{0} (MX sX U hU S));
    ∃ (F0 : (∀ {k : Type u} [inst_495 : Field k] [inst_496 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_497 : DecidableEq ι] [inst_498 : Fintype ι] (U : ι → X.Opens) [inst_499 : IsSeparated sX] [inst_500 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), NS ι ⥤ Scheme.{0})),
    let base0 : (∀ {k : Type u} [inst_501 : Field k] [inst_502 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_503 : DecidableEq ι] [inst_504 : Fintype ι] (U : ι → X.Opens) [inst_505 : IsSeparated sX] [inst_506 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Scheme.{0}) :=
        (fun {k : Type u} [inst_501 : Field k] [inst_502 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_503 : DecidableEq ι] [inst_504 : Fintype ι] (U : ι → X.Opens) [inst_505 : IsSeparated sX] [inst_506 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => Spec (CommRingCat.of (K0 sX U hU)));
    ∃ (s0 : (∀ {k : Type u} [inst_507 : Field k] [inst_508 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_509 : DecidableEq ι] [inst_510 : Fintype ι] (U : ι → X.Opens) [inst_511 : IsSeparated sX] [inst_512 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (F0 sX U hU).obj S ⟶ base0 sX U hU)),
    ∃ (F0_map_s0 : (∀ {k : Type u} [inst_513 : Field k] [inst_514 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_515 : DecidableEq ι] [inst_516 : Fintype ι] (U : ι → X.Opens) [inst_517 : IsSeparated sX] [inst_518 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (f : S ⟶ T), ((F0 sX U hU).map f ≫ s0 sX U hU T) = s0 sX U hU S)),
    let c0 : (∀ {k : Type u} [inst_519 : Field k] [inst_520 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_521 : DecidableEq ι] [inst_522 : Fintype ι] (U : ι → X.Opens) [inst_523 : IsSeparated sX] [inst_524 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Cocone (F0 sX U hU)) :=
        (fun {k : Type u} [inst_519 : Field k] [inst_520 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_521 : DecidableEq ι] [inst_522 : Fintype ι] (U : ι → X.Opens) [inst_523 : IsSeparated sX] [inst_524 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => {
            pt := base0 sX U hU
            ι := { app S := s0 sX U hU S
                   naturality S T f := by simp [F0_map_s0] } });
    ∃ (EM : (∀ {k : Type u} [inst_537 : Field k] [inst_538 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_539 : DecidableEq ι] [inst_540 : Fintype ι] (U : ι → X.Opens) [inst_541 : IsSeparated sX] [inst_542 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), schemeLift ((F0 sX U hU).obj S) ≅ Spec (CommRingCat.of (MX sX U hU S)))),
    ∃ (EK : (∀ {k : Type u} [inst_543 : Field k] [inst_544 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_545 : DecidableEq ι] [inst_546 : Fintype ι] (U : ι → X.Opens) [inst_547 : IsSeparated sX] [inst_548 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), schemeLift (base0 sX U hU) ≅ Spec (CommRingCat.of (k0s sX U hU)))),
    ∃ (EM_nat : (∀ {k : Type u} [inst_549 : Field k] [inst_550 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_551 : DecidableEq ι] [inst_552 : Fintype ι] (U : ι → X.Opens) [inst_553 : IsSeparated sX] [inst_554 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (f : S ⟶ T), (schemeHomLift ((F0 sX U hU).map f) ≫ (EM sX U hU T).hom) =
          (EM sX U hU S).hom ≫ Spec.map (CommRingCat.ofHom (mmX sX U hU (leOfHom f)).toRingHom))),
    ∃ (EK_nat : (∀ {k : Type u} [inst_555 : Field k] [inst_556 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_557 : DecidableEq ι] [inst_558 : Fintype ι] (U : ι → X.Opens) [inst_559 : IsSeparated sX] [inst_560 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (schemeHomLift (s0 sX U hU S) ≫ (EK sX U hU).hom) =
          (EM sX U hU S).hom ≫
            Spec.map (CommRingCat.ofHom (algebraMap (k0s sX U hU) (MX sX U hU S))))),
    True := by
  intro L θ LS LS_nat isIntegral_schemeLift schemeHomLift_isOpenImmersion hasRes_schemeHomLift isOpenImmersion_of_schemeHomLift isSeparated_of_schemeHomLift locallyOfFiniteType_of_schemeHomLift isIntegral_of_schemeLift schemeHomLift_pointsHomeo schemeLiftFunctor schemeLift schemeHomLift pointsHomeo ringLift I0 model Var gen NS interOf interOf_mono interDiagram anonInst1 unionNS unionNS_le_left unionNS_le_right mem_interOf_union anonInst2 interCocone anonInst3 anonInst4 isIso_interCocone isAffineOpen_interOf AS anonInst6 resAS resAS_comp nGen ggX genX mX anonInst7 coeffSet anonInst8 k0s small_k0s perfectField_k0s MX mmX mmX_id mmX_comp deltaX isPullback_X SpecMap_res_gamma isPullback_X_trans fromSpecX fromSpecX_eq SpecMap_res_fromSpecX range_fromSpecX fromSpecX_sX anonInst9 isOpenImmersion_SpecRes
  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  letI anonInst5 : ∀ {k : Type u} [inst_197 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι), CommRing (AS sX U S) :=
    fun {k : Type u} [inst_197 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι) => (inferInstance : CommRing Γ(X, interOf U S))

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let K0 : ∀ {k : Type u} [inst_435 : Field k] [inst_436 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_437 : DecidableEq ι] [inst_438 : Fintype ι] (U : ι → X.Opens) [inst_439 : IsSeparated sX] [inst_440 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Type :=
    fun {k : Type u} [inst_435 : Field k] [inst_436 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_437 : DecidableEq ι] [inst_438 : Fintype ι] (U : ι → X.Opens) [inst_439 : IsSeparated sX] [inst_440 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => Shrink.{0} (k0s sX U hU)

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let eK : ∀ {k : Type u} [inst_441 : Field k] [inst_442 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_443 : DecidableEq ι] [inst_444 : Fintype ι] (U : ι → X.Opens) [inst_445 : IsSeparated sX] [inst_446 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), K0 sX U hU ≃+* k0s sX U hU :=
    fun {k : Type u} [inst_441 : Field k] [inst_442 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_443 : DecidableEq ι] [inst_444 : Fintype ι] (U : ι → X.Opens) [inst_445 : IsSeparated sX] [inst_446 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => Shrink.ringEquiv _

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  haveI anonInst10 : ∀ {k : Type u} [inst_447 : Field k] [inst_448 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_449 : DecidableEq ι] [inst_450 : Fintype ι] (U : ι → X.Opens) [inst_451 : IsSeparated sX] [inst_452 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), PerfectField (K0 sX U hU) := by
    intro k inst_447 inst_448 X sX ι inst_449 inst_450 U inst_451 inst_452 hU
    exact PerfectField.of_ringEquiv (eK sX U hU).symm

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let M0 : ∀ {k : Type u} [inst_453 : Field k] [inst_454 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_455 : DecidableEq ι] [inst_456 : Fintype ι] (U : ι → X.Opens) [inst_457 : IsSeparated sX] [inst_458 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Type :=
    fun {k : Type u} [inst_453 : Field k] [inst_454 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_455 : DecidableEq ι] [inst_456 : Fintype ι] (U : ι → X.Opens) [inst_457 : IsSeparated sX] [inst_458 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) => Shrink.{0} (MX sX U hU S)

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let eM : ∀ {k : Type u} [inst_459 : Field k] [inst_460 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_461 : DecidableEq ι] [inst_462 : Fintype ι] (U : ι → X.Opens) [inst_463 : IsSeparated sX] [inst_464 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), M0 sX U hU S ≃+* MX sX U hU S :=
    fun {k : Type u} [inst_459 : Field k] [inst_460 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_461 : DecidableEq ι] [inst_462 : Fintype ι] (U : ι → X.Opens) [inst_463 : IsSeparated sX] [inst_464 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) => Shrink.ringEquiv _

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let a0 : ∀ {k : Type u} [inst_465 : Field k] [inst_466 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_467 : DecidableEq ι] [inst_468 : Fintype ι] (U : ι → X.Opens) [inst_469 : IsSeparated sX] [inst_470 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), K0 sX U hU →+* M0 sX U hU S :=
    fun {k : Type u} [inst_465 : Field k] [inst_466 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_467 : DecidableEq ι] [inst_468 : Fintype ι] (U : ι → X.Opens) [inst_469 : IsSeparated sX] [inst_470 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) => 
      (eM sX U hU S).symm.toRingHom.comp ((algebraMap (k0s sX U hU) (MX sX U hU S)).comp
        (eK sX U hU).toRingHom)

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let t0 : ∀ {k : Type u} [inst_471 : Field k] [inst_472 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_473 : DecidableEq ι] [inst_474 : Fintype ι] (U : ι → X.Opens) [inst_475 : IsSeparated sX] [inst_476 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), M0 sX U hU T →+* M0 sX U hU S :=
    fun {k : Type u} [inst_471 : Field k] [inst_472 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_473 : DecidableEq ι] [inst_474 : Fintype ι] (U : ι → X.Opens) [inst_475 : IsSeparated sX] [inst_476 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T) => 
      (eM sX U hU S).symm.toRingHom.comp ((mmX sX U hU h).toRingHom.comp (eM sX U hU T).toRingHom)

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  have t0_refl : ∀ {k : Type u} [inst_477 : Field k] [inst_478 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_479 : DecidableEq ι] [inst_480 : Fintype ι] (U : ι → X.Opens) [inst_481 : IsSeparated sX] [inst_482 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), t0 sX U hU (le_refl S) = RingHom.id _ := by
    intro k inst_477 inst_478 X sX ι inst_479 inst_480 U inst_481 inst_482 hU S
    ext x
    simp [t0, mmX_id]

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  have t0_comp : ∀ {k : Type u} [inst_483 : Field k] [inst_484 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_485 : DecidableEq ι] [inst_486 : Fintype ι] (U : ι → X.Opens) [inst_487 : IsSeparated sX] [inst_488 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} {V : NS ι} (h1 : S ≤ T) (h2 : T ≤ V), (t0 sX U hU h1).comp (t0 sX U hU h2) = t0 sX U hU (h1.trans h2) := by
    intro k inst_483 inst_484 X sX ι inst_485 inst_486 U inst_487 inst_488 hU S T V h1 h2
    ext x
    simp [t0, mmX_comp]

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  have t0_a0 : ∀ {k : Type u} [inst_489 : Field k] [inst_490 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_491 : DecidableEq ι] [inst_492 : Fintype ι] (U : ι → X.Opens) [inst_493 : IsSeparated sX] [inst_494 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), (t0 sX U hU h).comp (a0 sX U hU T) = a0 sX U hU S := by
    intro k inst_489 inst_490 X sX ι inst_491 inst_492 U inst_493 inst_494 hU S T h
    ext c
    simp [t0, a0]

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let F0 : ∀ {k : Type u} [inst_495 : Field k] [inst_496 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_497 : DecidableEq ι] [inst_498 : Fintype ι] (U : ι → X.Opens) [inst_499 : IsSeparated sX] [inst_500 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), NS ι ⥤ Scheme.{0} :=
    fun {k : Type u} [inst_495 : Field k] [inst_496 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_497 : DecidableEq ι] [inst_498 : Fintype ι] (U : ι → X.Opens) [inst_499 : IsSeparated sX] [inst_500 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => {
      obj S := Spec (CommRingCat.of (M0 sX U hU S))
      map f := Spec.map (CommRingCat.ofHom (t0 sX U hU (leOfHom f)))
      map_id S := by
        rw [t0_refl]
        exact Spec.map_id _
      map_comp {S T V} f g := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, t0_comp] }

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let base0 : ∀ {k : Type u} [inst_501 : Field k] [inst_502 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_503 : DecidableEq ι] [inst_504 : Fintype ι] (U : ι → X.Opens) [inst_505 : IsSeparated sX] [inst_506 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Scheme.{0} :=
    fun {k : Type u} [inst_501 : Field k] [inst_502 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_503 : DecidableEq ι] [inst_504 : Fintype ι] (U : ι → X.Opens) [inst_505 : IsSeparated sX] [inst_506 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => Spec (CommRingCat.of (K0 sX U hU))

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let s0 : ∀ {k : Type u} [inst_507 : Field k] [inst_508 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_509 : DecidableEq ι] [inst_510 : Fintype ι] (U : ι → X.Opens) [inst_511 : IsSeparated sX] [inst_512 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (F0 sX U hU).obj S ⟶ base0 sX U hU :=
    fun {k : Type u} [inst_507 : Field k] [inst_508 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_509 : DecidableEq ι] [inst_510 : Fintype ι] (U : ι → X.Opens) [inst_511 : IsSeparated sX] [inst_512 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) => 
      Spec.map (CommRingCat.ofHom (a0 sX U hU S))

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  have F0_map_s0 : ∀ {k : Type u} [inst_513 : Field k] [inst_514 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_515 : DecidableEq ι] [inst_516 : Fintype ι] (U : ι → X.Opens) [inst_517 : IsSeparated sX] [inst_518 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (f : S ⟶ T), ((F0 sX U hU).map f ≫ s0 sX U hU T) = s0 sX U hU S := by
    intro k inst_513 inst_514 X sX ι inst_515 inst_516 U inst_517 inst_518 hU S T f
    change (Spec.map _ ≫ Spec.map _) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, t0_a0]
    try rfl

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let c0 : ∀ {k : Type u} [inst_519 : Field k] [inst_520 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_521 : DecidableEq ι] [inst_522 : Fintype ι] (U : ι → X.Opens) [inst_523 : IsSeparated sX] [inst_524 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Cocone (F0 sX U hU) :=
    fun {k : Type u} [inst_519 : Field k] [inst_520 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_521 : DecidableEq ι] [inst_522 : Fintype ι] (U : ι → X.Opens) [inst_523 : IsSeparated sX] [inst_524 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => {
      pt := base0 sX U hU
      ι := { app S := s0 sX U hU S
             naturality S T f := by simp [F0_map_s0] } }

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let ρM : ∀ {k : Type u} [inst_525 : Field k] [inst_526 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_527 : DecidableEq ι] [inst_528 : Fintype ι] (U : ι → X.Opens) [inst_529 : IsSeparated sX] [inst_530 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), ringLift.obj (CommRingCat.of (M0 sX U hU S)) ≅ CommRingCat.of (MX sX U hU S) :=
    fun {k : Type u} [inst_525 : Field k] [inst_526 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_527 : DecidableEq ι] [inst_528 : Fintype ι] (U : ι → X.Opens) [inst_529 : IsSeparated sX] [inst_530 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) => 
      (ULift.ringEquiv.trans (eM sX U hU S)).toCommRingCatIso

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let ρK : ∀ {k : Type u} [inst_531 : Field k] [inst_532 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_533 : DecidableEq ι] [inst_534 : Fintype ι] (U : ι → X.Opens) [inst_535 : IsSeparated sX] [inst_536 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), ringLift.obj (CommRingCat.of (K0 sX U hU)) ≅ CommRingCat.of (k0s sX U hU) :=
    fun {k : Type u} [inst_531 : Field k] [inst_532 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_533 : DecidableEq ι] [inst_534 : Fintype ι] (U : ι → X.Opens) [inst_535 : IsSeparated sX] [inst_536 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => 
      (ULift.ringEquiv.trans (eK sX U hU)).toCommRingCatIso

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let EM : ∀ {k : Type u} [inst_537 : Field k] [inst_538 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_539 : DecidableEq ι] [inst_540 : Fintype ι] (U : ι → X.Opens) [inst_541 : IsSeparated sX] [inst_542 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), schemeLift ((F0 sX U hU).obj S) ≅ Spec (CommRingCat.of (MX sX U hU S)) :=
    fun {k : Type u} [inst_537 : Field k] [inst_538 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_539 : DecidableEq ι] [inst_540 : Fintype ι] (U : ι → X.Opens) [inst_541 : IsSeparated sX] [inst_542 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) => 
      LS _ ≪≫ Scheme.Spec.mapIso (ρM sX U hU S).symm.op

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let EK : ∀ {k : Type u} [inst_543 : Field k] [inst_544 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_545 : DecidableEq ι] [inst_546 : Fintype ι] (U : ι → X.Opens) [inst_547 : IsSeparated sX] [inst_548 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), schemeLift (base0 sX U hU) ≅ Spec (CommRingCat.of (k0s sX U hU)) :=
    fun {k : Type u} [inst_543 : Field k] [inst_544 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_545 : DecidableEq ι] [inst_546 : Fintype ι] (U : ι → X.Opens) [inst_547 : IsSeparated sX] [inst_548 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => 
      LS _ ≪≫ Scheme.Spec.mapIso (ρK sX U hU).symm.op

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  have EM_nat : ∀ {k : Type u} [inst_549 : Field k] [inst_550 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_551 : DecidableEq ι] [inst_552 : Fintype ι] (U : ι → X.Opens) [inst_553 : IsSeparated sX] [inst_554 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (f : S ⟶ T), (schemeHomLift ((F0 sX U hU).map f) ≫ (EM sX U hU T).hom) =
        (EM sX U hU S).hom ≫ Spec.map (CommRingCat.ofHom (mmX sX U hU (leOfHom f)).toRingHom) := by
    intro k inst_549 inst_550 X sX ι inst_551 inst_552 U inst_553 inst_554 hU S T f
    change (schemeHomLift (Spec.map _) ≫ (LS _).hom ≫ Spec.map (ρM sX U hU T).inv) = _
    change _ = ((LS _).hom ≫ Spec.map (ρM sX U hU S).inv) ≫ _
    rw [← Category.assoc, LS_nat, Category.assoc, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    change ULift.up ((eM sX U hU S).symm (mmX sX U hU (leOfHom f) ((eM sX U hU T)
      ((eM sX U hU T).symm x)))) = ULift.up ((eM sX U hU S).symm (mmX sX U hU (leOfHom f) x))
    rw [RingEquiv.apply_symm_apply]

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  have EK_nat : ∀ {k : Type u} [inst_555 : Field k] [inst_556 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_557 : DecidableEq ι] [inst_558 : Fintype ι] (U : ι → X.Opens) [inst_559 : IsSeparated sX] [inst_560 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (schemeHomLift (s0 sX U hU S) ≫ (EK sX U hU).hom) =
        (EM sX U hU S).hom ≫
          Spec.map (CommRingCat.ofHom (algebraMap (k0s sX U hU) (MX sX U hU S))) := by
    intro k inst_555 inst_556 X sX ι inst_557 inst_558 U inst_559 inst_560 hU S
    change (schemeHomLift (Spec.map _) ≫ (LS _).hom ≫ Spec.map (ρK sX U hU).inv) = _
    change _ = ((LS _).hom ≫ Spec.map (ρM sX U hU S).inv) ≫ _
    rw [← Category.assoc, LS_nat, Category.assoc, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    change ULift.up ((eM sX U hU S).symm (algebraMap (k0s sX U hU) (MX sX U hU S) ((eK sX U hU)
      ((eK sX U hU).symm x)))) = ULift.up ((eM sX U hU S).symm (algebraMap _ (MX sX U hU S) x))
    rw [RingEquiv.apply_symm_apply]

  try clear_value EK
  try clear_value EM
  try clear_value ρK
  try clear_value ρM
  try clear_value s0
  try clear_value F0
  try clear_value t0
  try clear_value a0
  try clear_value eM
  try clear_value eK

  exact ⟨@anonInst10, @F0, @s0, @F0_map_s0, @EM, @EK, @EM_nat, @EK_nat, trivial⟩

open Cardinal TensorProduct MvPolynomial OMASpread CategoryTheory Limits AlgebraicGeometry Opposite OMAULift OMAFpqc in
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem blockB3 :
    ∀ (L : Scheme.{0} ⥤ Scheme.{u}) (θ : ∀ X : Scheme.{0}, X ≃ₜ L.obj X) (LS : ∀ R : CommRingCat.{0}, L.obj (Spec R) ≅ Spec (CommRingCat.of (ULift.{u} R))) (LS_nat : ∀ {R R' : CommRingCat.{0}} (φ : R ⟶ R'), CategoryTheory.CategoryStruct.comp (L.map (Spec.map φ)) (LS R).hom = CategoryTheory.CategoryStruct.comp (LS R').hom (Spec.map (CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp (φ.hom.comp ULift.ringEquiv.toRingHom))))) (isIntegral_schemeLift : ∀ (X : Scheme.{0}) [IsIntegral X], IsIntegral (L.obj X)) (schemeHomLift_isOpenImmersion : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f], IsOpenImmersion (L.map f)) (hasRes_schemeHomLift : ∀ {S X : Scheme.{0}} (sX : X ⟶ S), AlgebraicGeometry.Scheme.HasResolution sX → AlgebraicGeometry.Scheme.HasResolution (L.map sX)) (isOpenImmersion_of_schemeHomLift : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion (L.map f)], IsOpenImmersion f) (isSeparated_of_schemeHomLift : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [IsSeparated (L.map f)], IsSeparated f) (locallyOfFiniteType_of_schemeHomLift : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [LocallyOfFiniteType (L.map f)], LocallyOfFiniteType f) (isIntegral_of_schemeLift : ∀ (X : Scheme.{0}) [IsIntegral (L.obj X)], IsIntegral X) (schemeHomLift_pointsHomeo : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) (x : X), L.map f (θ X x) = θ Y (f x)),
    let schemeLiftFunctor : Scheme.{0} ⥤ Scheme.{u} := L;
    let schemeLift : Scheme.{0} → Scheme.{u} := fun X => L.obj X;
    let schemeHomLift : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y), schemeLift X ⟶ schemeLift Y := fun f => L.map f;
    let pointsHomeo : ∀ X : Scheme.{0}, X ≃ₜ schemeLift X := θ;
    let ringLift : CommRingCat.{0} ⥤ CommRingCat.{u} :=
        { obj := fun R => CommRingCat.of (ULift.{u} R)
          map := fun f => CommRingCat.ofHom
            (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom)) };
    ∀ (I0 : (∀ {k0 : Type u} {A : Type u} [inst_44 : Field k0] [inst_45 : CommRing A] [inst_46 : Algebra k0 A] {σ : Type} (g : σ → A), Ideal (MvPolynomial σ k0))),
    let model : (∀ {k0 : Type u} {A : Type u} [inst_47 : Field k0] [inst_48 : CommRing A] [inst_49 : Algebra k0 A] {σ : Type} (g : σ → A), Type _) :=
        (fun {k0 : Type u} {A : Type u} [inst_47 : Field k0] [inst_48 : CommRing A] [inst_49 : Algebra k0 A] {σ : Type} (g : σ → A) => MvPolynomial σ k0 ⧸ I0 (k0 := k0) g);
    let Var : (∀ {N : Type} [inst_120 : Preorder N] (m : N → Type) (S : N), Type) :=
        (fun {N : Type} [inst_120 : Preorder N] (m : N → Type) (S : N) => Σ T : {T : N // S ≤ T}, m T.1);
    ∀ (gen : (∀ {k : Type u} [inst_121 : Field k] {N : Type} [inst_122 : Preorder N] (A : N → Type u) [inst_123 : ∀ S, CommRing (A S)] [inst_124 : ∀ S, Algebra k (A S)] (res : ∀ {S T : N}, S ≤ T → A T →ₐ[k] A S) (m : N → Type) (gg : ∀ S, m S → A S) (S : N), Var m S → A S)),
    let NS : (∀ (ι : Type), Type) :=
        (fun (ι : Type) => (({S : Finset ι // S.Nonempty}) : Type)ᵒᵈ);
    ∀ (interOf : (∀ {X : Scheme.{u}} {ι : Type} (U : ι → X.Opens) (S : NS ι), X.Opens)),
    ∀ (interOf_mono : (∀ {X : Scheme.{u}} {ι : Type} [inst_179 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} (h : S ≤ T), interOf U S ≤ interOf U T)),
    let interDiagram : (∀ {X : Scheme.{u}} {ι : Type} [inst_180 : DecidableEq ι] (U : ι → X.Opens), NS ι ⥤ Scheme.{u}) :=
        (fun {X : Scheme.{u}} {ι : Type} [inst_180 : DecidableEq ι] (U : ι → X.Opens) => {
            obj S := interOf U S
            map f := X.homOfLE (interOf_mono U (leOfHom f))
            map_id S := X.homOfLE_rfl _
            map_comp f g := (X.homOfLE_homOfLE _ _).symm });
    ∀ (anonInst1 : (∀ {X : Scheme.{u}} {ι : Type} [inst_181 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι) (T : NS ι) (f : S ⟶ T), IsOpenImmersion ((interDiagram U).map f))),
    ∀ (unionNS : (∀ {ι : Type} [inst_182 : DecidableEq ι] (S : NS ι) (T : NS ι), NS ι)),
    ∀ (unionNS_le_left : (∀ {ι : Type} [inst_183 : DecidableEq ι] (S : NS ι) (T : NS ι), unionNS S T ≤ S)),
    ∀ (unionNS_le_right : (∀ {ι : Type} [inst_184 : DecidableEq ι] (S : NS ι) (T : NS ι), unionNS S T ≤ T)),
    ∀ (mem_interOf_union : (∀ {X : Scheme.{u}} {ι : Type} [inst_185 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} {x : X} (hS : x ∈ interOf U S) (hT : x ∈ interOf U T), x ∈ interOf U (unionNS S T))),
    ∀ (anonInst2 : (∀ {X : Scheme.{u}} {ι : Type} [inst_187 : DecidableEq ι] (U : ι → X.Opens), (interDiagram U ⋙ Scheme.forget).IsLocallyDirected)),
    let interCocone : (∀ {X : Scheme.{u}} {ι : Type} [inst_188 : DecidableEq ι] (U : ι → X.Opens), Cocone (interDiagram U)) :=
        (fun {X : Scheme.{u}} {ι : Type} [inst_188 : DecidableEq ι] (U : ι → X.Opens) => {
            pt := X
            ι := { app S := (interOf U S).ι
                   naturality S T f := by simp [interDiagram] } });
    ∀ (anonInst3 : (∀ {X : Scheme.{u}} {ι : Type} [inst_189 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι), IsOpenImmersion ((interCocone U).ι.app S))),
    ∀ (anonInst4 : (∀ {ι : Type}, Small.{u} (NS ι))),
    ∀ (isIso_interCocone : (∀ {X : Scheme.{u}} {ι : Type} [inst_190 : DecidableEq ι] (U : ι → X.Opens) (hU : ∀ x : X, ∃ i, x ∈ U i), IsIso (colimit.desc (interDiagram U) (interCocone U)))),
    ∀ (isAffineOpen_interOf : (∀ {k : Type u} [inst_193 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_194 : DecidableEq ι] (U : ι → X.Opens) [inst_195 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsAffineOpen (interOf U S))),
    let AS : (∀ {k : Type u} [inst_196 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι), Type u) :=
        (fun {k : Type u} [inst_196 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι) => Function.const _ Γ(X, interOf U S) sX);
    letI anonInst5 : (∀ {k : Type u} [inst_197 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι), CommRing (AS sX U S)) :=
        (fun {k : Type u} [inst_197 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι) => (inferInstance : CommRing Γ(X, interOf U S)));
    ∀ (anonInst6 : (∀ {k : Type u} [inst_202 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_203 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι), Algebra k (AS sX U S))),
    ∀ (resAS : (∀ {k : Type u} [inst_206 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_207 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} (h : S ≤ T), AS sX U T →ₐ[k] AS sX U S)),
    ∀ (resAS_comp : (∀ {k : Type u} [inst_210 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_211 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} {V : NS ι} (h1 : S ≤ T) (h2 : T ≤ V) (x : AS sX U V), resAS sX U h1 (resAS sX U h2 x) = resAS sX U (h1.trans h2) x)),
    ∀ (nGen : (∀ {k : Type u} [inst_226 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_227 : DecidableEq ι] (U : ι → X.Opens) [inst_228 : IsSeparated sX] [inst_229 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), ℕ)),
    ∀ (ggX : (∀ {k : Type u} [inst_230 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_231 : DecidableEq ι] (U : ι → X.Opens) [inst_232 : IsSeparated sX] [inst_233 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Fin (nGen sX U hU S) → AS sX U S)),
    let genX : (∀ {k : Type u} [inst_238 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_239 : DecidableEq ι] (U : ι → X.Opens) [inst_240 : IsSeparated sX] [inst_241 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Var (fun T => Fin (nGen sX U hU T)) S → AS sX U S) :=
        (fun {k : Type u} [inst_238 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_239 : DecidableEq ι] (U : ι → X.Opens) [inst_240 : IsSeparated sX] [inst_241 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) =>   gen (AS sX U) (fun h => resAS sX U h) (fun T => Fin (nGen sX U hU T)) (ggX sX U hU) S);
    let mX : (∀ {k : Type u} [inst_246 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_247 : DecidableEq ι] (U : ι → X.Opens) [inst_248 : IsSeparated sX] [inst_249 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), NS ι → Type) :=
        (fun {k : Type u} [inst_246 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_247 : DecidableEq ι] (U : ι → X.Opens) [inst_248 : IsSeparated sX] [inst_249 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => fun T => Fin (nGen sX U hU T));
    ∀ (anonInst7 : (∀ {k : Type u} [inst_250 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_251 : DecidableEq ι] (U : ι → X.Opens) [inst_252 : IsSeparated sX] [inst_253 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Finite (Var (mX sX U hU) S))),
    ∀ (coeffSet : (∀ {k : Type u} [inst_263 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_264 : DecidableEq ι] (U : ι → X.Opens) [inst_265 : IsSeparated sX] [inst_266 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Set k)),
    ∀ (anonInst8 : (∀ {k : Type u} [inst_277 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_278 : DecidableEq ι] [inst_279 : Fintype ι] (U : ι → X.Opens) [inst_280 : IsSeparated sX] [inst_281 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Small.{0} (coeffSet sX U hU))),
    ∀ (k0s : (∀ {k : Type u} [inst_282 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_283 : DecidableEq ι] [inst_284 : Fintype ι] (U : ι → X.Opens) [inst_285 : IsSeparated sX] [inst_286 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_287 : PerfectField k], Subfield k)),
    ∀ (small_k0s : (∀ {k : Type u} [inst_294 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_295 : DecidableEq ι] [inst_296 : Fintype ι] (U : ι → X.Opens) [inst_297 : IsSeparated sX] [inst_298 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_299 : PerfectField k], Small.{0} (k0s sX U hU))),
    ∀ (perfectField_k0s : (∀ {k : Type u} [inst_300 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_301 : DecidableEq ι] [inst_302 : Fintype ι] (U : ι → X.Opens) [inst_303 : IsSeparated sX] [inst_304 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_305 : PerfectField k], PerfectField (k0s sX U hU))),
    let MX : (∀ {k : Type u} [inst_312 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_313 : DecidableEq ι] [inst_314 : Fintype ι] (U : ι → X.Opens) [inst_315 : IsSeparated sX] [inst_316 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_317 : PerfectField k] (S : NS ι), Type u) :=
        (fun {k : Type u} [inst_312 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_313 : DecidableEq ι] [inst_314 : Fintype ι] (U : ι → X.Opens) [inst_315 : IsSeparated sX] [inst_316 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_317 : PerfectField k] (S : NS ι) => model (k0 := k0s sX U hU) (genX sX U hU S));
    ∀ (mmX : (∀ {k : Type u} [inst_324 : Field k] [inst_325 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_326 : DecidableEq ι] [inst_327 : Fintype ι] (U : ι → X.Opens) [inst_328 : IsSeparated sX] [inst_329 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), MX sX U hU T →ₐ[k0s sX U hU] MX sX U hU S)),
    ∀ (mmX_id : (∀ {k : Type u} [inst_330 : Field k] [inst_331 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_332 : DecidableEq ι] [inst_333 : Fintype ι] (U : ι → X.Opens) [inst_334 : IsSeparated sX] [inst_335 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) (x : MX sX U hU S), mmX sX U hU (le_refl S) x = x)),
    ∀ (mmX_comp : (∀ {k : Type u} [inst_336 : Field k] [inst_337 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_338 : DecidableEq ι] [inst_339 : Fintype ι] (U : ι → X.Opens) [inst_340 : IsSeparated sX] [inst_341 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} {V : NS ι} (h1 : S ≤ T) (h2 : T ≤ V) (x : MX sX U hU V), mmX sX U hU h1 (mmX sX U hU h2 x) = mmX sX U hU (h1.trans h2) x)),
    ∀ (deltaX : (∀ {k : Type u} [inst_342 : Field k] [inst_343 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_344 : DecidableEq ι] [inst_345 : Fintype ι] (U : ι → X.Opens) [inst_346 : IsSeparated sX] [inst_347 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), MX sX U hU S →+* AS sX U S)),
    ∀ (isPullback_X : (∀ {k : Type u} [inst_366 : Field k] [inst_367 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_368 : DecidableEq ι] [inst_369 : Fintype ι] (U : ι → X.Opens) [inst_370 : IsSeparated sX] [inst_371 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsPullback (Spec.map (CommRingCat.ofHom (deltaX sX U hU S)))
          (Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S))))
          (Spec.map (CommRingCat.ofHom (algebraMap (k0s sX U hU) (MX sX U hU S))))
          (Spec.map (CommRingCat.ofHom (algebraMap (k0s sX U hU) k))))),
    ∀ (SpecMap_res_gamma : (∀ {k : Type u} [inst_372 : Field k] [inst_373 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_374 : DecidableEq ι] [inst_375 : Fintype ι] (U : ι → X.Opens) [inst_376 : IsSeparated sX] [inst_377 : LocallyOfFiniteType sX] {S : NS ι} {T : NS ι} (h : S ≤ T), (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U T)))) =
          Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S))))),
    ∀ (isPullback_X_trans : (∀ {k : Type u} [inst_390 : Field k] [inst_391 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_392 : DecidableEq ι] [inst_393 : Fintype ι] (U : ι → X.Opens) [inst_394 : IsSeparated sX] [inst_395 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), IsPullback (Spec.map (CommRingCat.ofHom (deltaX sX U hU S)))
          (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom))
          (Spec.map (CommRingCat.ofHom (mmX sX U hU h).toRingHom))
          (Spec.map (CommRingCat.ofHom (deltaX sX U hU T))))),
    ∀ (fromSpecX : (∀ {k : Type u} [inst_396 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_397 : DecidableEq ι] (U : ι → X.Opens) [inst_398 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Spec (CommRingCat.of (AS sX U S)) ⟶ X)),
    ∀ (fromSpecX_eq : (∀ {k : Type u} [inst_399 : Field k] [inst_400 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_401 : DecidableEq ι] [inst_402 : Fintype ι] (U : ι → X.Opens) [inst_403 : IsSeparated sX] [inst_404 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), fromSpecX sX U hU S = (isAffineOpen_interOf sX U hU S).fromSpec)),
    ∀ (SpecMap_res_fromSpecX : (∀ {k : Type u} [inst_405 : Field k] [inst_406 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_407 : DecidableEq ι] [inst_408 : Fintype ι] (U : ι → X.Opens) [inst_409 : IsSeparated sX] [inst_410 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom) ≫ fromSpecX sX U hU T) =
          fromSpecX sX U hU S)),
    ∀ (range_fromSpecX : (∀ {k : Type u} [inst_411 : Field k] [inst_412 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_413 : DecidableEq ι] [inst_414 : Fintype ι] (U : ι → X.Opens) [inst_415 : IsSeparated sX] [inst_416 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Set.range (fromSpecX sX U hU S) = (interOf U S : Set X))),
    ∀ (fromSpecX_sX : (∀ {k : Type u} [inst_417 : Field k] [inst_418 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_419 : DecidableEq ι] [inst_420 : Fintype ι] (U : ι → X.Opens) [inst_421 : IsSeparated sX] [inst_422 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (fromSpecX sX U hU S ≫ sX) = Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S))))),
    ∀ (anonInst9 : (∀ {k : Type u} [inst_423 : Field k] [inst_424 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_425 : DecidableEq ι] [inst_426 : Fintype ι] (U : ι → X.Opens) [inst_427 : IsSeparated sX] [inst_428 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsOpenImmersion (fromSpecX sX U hU S))),
    ∀ (isOpenImmersion_SpecRes : (∀ {k : Type u} [inst_429 : Field k] [inst_430 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_431 : DecidableEq ι] [inst_432 : Fintype ι] (U : ι → X.Opens) [inst_433 : IsSeparated sX] [inst_434 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), IsOpenImmersion (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom)))),
    let K0 : (∀ {k : Type u} [inst_435 : Field k] [inst_436 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_437 : DecidableEq ι] [inst_438 : Fintype ι] (U : ι → X.Opens) [inst_439 : IsSeparated sX] [inst_440 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Type) :=
        (fun {k : Type u} [inst_435 : Field k] [inst_436 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_437 : DecidableEq ι] [inst_438 : Fintype ι] (U : ι → X.Opens) [inst_439 : IsSeparated sX] [inst_440 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => Shrink.{0} (k0s sX U hU));
    ∀ (anonInst10 : (∀ {k : Type u} [inst_447 : Field k] [inst_448 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_449 : DecidableEq ι] [inst_450 : Fintype ι] (U : ι → X.Opens) [inst_451 : IsSeparated sX] [inst_452 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), PerfectField (K0 sX U hU))),
    let M0 : (∀ {k : Type u} [inst_453 : Field k] [inst_454 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_455 : DecidableEq ι] [inst_456 : Fintype ι] (U : ι → X.Opens) [inst_457 : IsSeparated sX] [inst_458 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Type) :=
        (fun {k : Type u} [inst_453 : Field k] [inst_454 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_455 : DecidableEq ι] [inst_456 : Fintype ι] (U : ι → X.Opens) [inst_457 : IsSeparated sX] [inst_458 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) => Shrink.{0} (MX sX U hU S));
    ∀ (F0 : (∀ {k : Type u} [inst_495 : Field k] [inst_496 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_497 : DecidableEq ι] [inst_498 : Fintype ι] (U : ι → X.Opens) [inst_499 : IsSeparated sX] [inst_500 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), NS ι ⥤ Scheme.{0})),
    let base0 : (∀ {k : Type u} [inst_501 : Field k] [inst_502 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_503 : DecidableEq ι] [inst_504 : Fintype ι] (U : ι → X.Opens) [inst_505 : IsSeparated sX] [inst_506 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Scheme.{0}) :=
        (fun {k : Type u} [inst_501 : Field k] [inst_502 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_503 : DecidableEq ι] [inst_504 : Fintype ι] (U : ι → X.Opens) [inst_505 : IsSeparated sX] [inst_506 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => Spec (CommRingCat.of (K0 sX U hU)));
    ∀ (s0 : (∀ {k : Type u} [inst_507 : Field k] [inst_508 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_509 : DecidableEq ι] [inst_510 : Fintype ι] (U : ι → X.Opens) [inst_511 : IsSeparated sX] [inst_512 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (F0 sX U hU).obj S ⟶ base0 sX U hU)),
    ∀ (F0_map_s0 : (∀ {k : Type u} [inst_513 : Field k] [inst_514 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_515 : DecidableEq ι] [inst_516 : Fintype ι] (U : ι → X.Opens) [inst_517 : IsSeparated sX] [inst_518 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (f : S ⟶ T), ((F0 sX U hU).map f ≫ s0 sX U hU T) = s0 sX U hU S)),
    let c0 : (∀ {k : Type u} [inst_519 : Field k] [inst_520 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_521 : DecidableEq ι] [inst_522 : Fintype ι] (U : ι → X.Opens) [inst_523 : IsSeparated sX] [inst_524 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Cocone (F0 sX U hU)) :=
        (fun {k : Type u} [inst_519 : Field k] [inst_520 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_521 : DecidableEq ι] [inst_522 : Fintype ι] (U : ι → X.Opens) [inst_523 : IsSeparated sX] [inst_524 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => {
            pt := base0 sX U hU
            ι := { app S := s0 sX U hU S
                   naturality S T f := by simp [F0_map_s0] } });
    ∀ (EM : (∀ {k : Type u} [inst_537 : Field k] [inst_538 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_539 : DecidableEq ι] [inst_540 : Fintype ι] (U : ι → X.Opens) [inst_541 : IsSeparated sX] [inst_542 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), schemeLift ((F0 sX U hU).obj S) ≅ Spec (CommRingCat.of (MX sX U hU S)))),
    ∀ (EK : (∀ {k : Type u} [inst_543 : Field k] [inst_544 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_545 : DecidableEq ι] [inst_546 : Fintype ι] (U : ι → X.Opens) [inst_547 : IsSeparated sX] [inst_548 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), schemeLift (base0 sX U hU) ≅ Spec (CommRingCat.of (k0s sX U hU)))),
    ∀ (EM_nat : (∀ {k : Type u} [inst_549 : Field k] [inst_550 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_551 : DecidableEq ι] [inst_552 : Fintype ι] (U : ι → X.Opens) [inst_553 : IsSeparated sX] [inst_554 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (f : S ⟶ T), (schemeHomLift ((F0 sX U hU).map f) ≫ (EM sX U hU T).hom) =
          (EM sX U hU S).hom ≫ Spec.map (CommRingCat.ofHom (mmX sX U hU (leOfHom f)).toRingHom))),
    ∀ (EK_nat : (∀ {k : Type u} [inst_555 : Field k] [inst_556 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_557 : DecidableEq ι] [inst_558 : Fintype ι] (U : ι → X.Opens) [inst_559 : IsSeparated sX] [inst_560 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (schemeHomLift (s0 sX U hU S) ≫ (EK sX U hU).hom) =
          (EM sX U hU S).hom ≫
            Spec.map (CommRingCat.ofHom (algebraMap (k0s sX U hU) (MX sX U hU S))))),
    ∃ (jS : (∀ {k : Type u} [inst_561 : Field k] [inst_562 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_563 : DecidableEq ι] [inst_564 : Fintype ι] (U : ι → X.Opens) [inst_565 : IsSeparated sX] [inst_566 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Spec (CommRingCat.of (AS sX U S)) ⟶ schemeLift ((F0 sX U hU).obj S))),
    ∃ (tK : (∀ {k : Type u} [inst_567 : Field k] [inst_568 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_569 : DecidableEq ι] [inst_570 : Fintype ι] (U : ι → X.Opens) [inst_571 : IsSeparated sX] [inst_572 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Spec (.of k) ⟶ schemeLift (base0 sX U hU))),
    ∃ (isPullback_lift : (∀ {k : Type u} [inst_579 : Field k] [inst_580 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_581 : DecidableEq ι] [inst_582 : Fintype ι] (U : ι → X.Opens) [inst_583 : IsSeparated sX] [inst_584 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsPullback (jS sX U hU S) (Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S))))
          (schemeHomLift (s0 sX U hU S)) (tK sX U hU))),
    ∃ (anonInst11 : (∀ {k : Type u} [inst_591 : Field k] [inst_592 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_593 : DecidableEq ι] [inst_594 : Fintype ι] (U : ι → X.Opens) [inst_595 : IsSeparated sX] [inst_596 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Flat (tK sX U hU))),
    ∃ (anonInst12 : (∀ {k : Type u} [inst_597 : Field k] [inst_598 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_599 : DecidableEq ι] [inst_600 : Fintype ι] (U : ι → X.Opens) [inst_601 : IsSeparated sX] [inst_602 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Surjective (tK sX U hU))),
    ∃ (anonInst13 : (∀ {k : Type u} [inst_603 : Field k] [inst_604 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_605 : DecidableEq ι] [inst_606 : Fintype ι] (U : ι → X.Opens) [inst_607 : IsSeparated sX] [inst_608 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), QuasiCompact (tK sX U hU))),
    ∃ (anonInst14 : (∀ {k : Type u} [inst_609 : Field k] [inst_610 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_611 : DecidableEq ι] [inst_612 : Fintype ι] (U : ι → X.Opens) [inst_613 : IsSeparated sX] [inst_614 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Surjective (jS sX U hU S))),
    ∃ (anonInst15 : (∀ {k : Type u} [inst_615 : Field k] [inst_616 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_617 : DecidableEq ι] [inst_618 : Fintype ι] (U : ι → X.Opens) [inst_619 : IsSeparated sX] [inst_620 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Flat (jS sX U hU S))),
    ∃ (anonInst16 : (∀ {k : Type u} [inst_621 : Field k] [inst_622 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_623 : DecidableEq ι] [inst_624 : Fintype ι] (U : ι → X.Opens) [inst_625 : IsSeparated sX] [inst_626 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), QuasiCompact (jS sX U hU S))),
    ∃ (isOpenImmersion_F0_map : (∀ {k : Type u} [inst_627 : Field k] [inst_628 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_629 : DecidableEq ι] [inst_630 : Fintype ι] (U : ι → X.Opens) [inst_631 : IsSeparated sX] [inst_632 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (f : S ⟶ T), IsOpenImmersion ((F0 sX U hU).map f))),
    let sr : (∀ {k : Type u} [inst_633 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_634 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} (h : S ≤ T), Spec (CommRingCat.of (AS sX U S)) ⟶ Spec (CommRingCat.of (AS sX U T))) :=
        (fun {k : Type u} [inst_633 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_634 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} (h : S ≤ T) =>   Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom));
    ∃ (isLocallyDirected_F0 : (∀ {k : Type u} [inst_647 : Field k] [inst_648 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_649 : DecidableEq ι] [inst_650 : Fintype ι] (U : ι → X.Opens) [inst_651 : IsSeparated sX] [inst_652 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), (F0 sX U hU ⋙ Scheme.forget).IsLocallyDirected)),
    let X0 : (∀ {k : Type u} [inst_653 : Field k] [inst_654 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_655 : DecidableEq ι] [inst_656 : Fintype ι] (U : ι → X.Opens) [inst_657 : IsSeparated sX] [inst_658 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Scheme.{0}) :=
        (fun {k : Type u} [inst_653 : Field k] [inst_654 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_655 : DecidableEq ι] [inst_656 : Fintype ι] (U : ι → X.Opens) [inst_657 : IsSeparated sX] [inst_658 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => colimit (F0 sX U hU));
    ∃ (sX0 : (∀ {k : Type u} [inst_659 : Field k] [inst_660 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_661 : DecidableEq ι] [inst_662 : Fintype ι] (U : ι → X.Opens) [inst_663 : IsSeparated sX] [inst_664 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), X0 sX U hU ⟶ base0 sX U hU)),
    let PX : (∀ {k : Type u} [inst_671 : Field k] [inst_672 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_673 : DecidableEq ι] [inst_674 : Fintype ι] (U : ι → X.Opens) [inst_675 : IsSeparated sX] [inst_676 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Scheme.{u}) :=
        (fun {k : Type u} [inst_671 : Field k] [inst_672 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_673 : DecidableEq ι] [inst_674 : Fintype ι] (U : ι → X.Opens) [inst_675 : IsSeparated sX] [inst_676 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => pullback (schemeHomLift (sX0 sX U hU)) (tK sX U hU));
    ∃ (lift_ι_sX0 : (∀ {k : Type u} [inst_677 : Field k] [inst_678 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_679 : DecidableEq ι] [inst_680 : Fintype ι] (U : ι → X.Opens) [inst_681 : IsSeparated sX] [inst_682 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (schemeHomLift (colimit.ι (F0 sX U hU) S) ≫ schemeHomLift (sX0 sX U hU)) =
          schemeHomLift (s0 sX U hU S))),
    let pieceP : (∀ {k : Type u} [inst_683 : Field k] [inst_684 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_685 : DecidableEq ι] [inst_686 : Fintype ι] (U : ι → X.Opens) [inst_687 : IsSeparated sX] [inst_688 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Spec (CommRingCat.of (AS sX U S)) ⟶ PX sX U hU) :=
        (fun {k : Type u} [inst_683 : Field k] [inst_684 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_685 : DecidableEq ι] [inst_686 : Fintype ι] (U : ι → X.Opens) [inst_687 : IsSeparated sX] [inst_688 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) =>   pullback.lift (jS sX U hU S ≫ schemeHomLift (colimit.ι (F0 sX U hU) S))
              (Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S)))) (by
                rw [Category.assoc, lift_ι_sX0]
                exact (isPullback_lift sX U hU S).w));
    ∃ (anonInst17 : (∀ {k : Type u} [inst_701 : Field k] [inst_702 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_703 : DecidableEq ι] [inst_704 : Fintype ι] (U : ι → X.Opens) [inst_705 : IsSeparated sX] [inst_706 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsOpenImmersion (pieceP sX U hU S))),
    ∃ (sr_pieceP : (∀ {k : Type u} [inst_707 : Field k] [inst_708 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_709 : DecidableEq ι] [inst_710 : Fintype ι] (U : ι → X.Opens) [inst_711 : IsSeparated sX] [inst_712 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), (sr sX U h ≫ pieceP sX U hU T) = pieceP sX U hU S)),
    let isoA : (∀ {k : Type u} [inst_713 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_714 : DecidableEq ι] (U : ι → X.Opens) [inst_715 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (interOf U S).toScheme ≅ Spec (CommRingCat.of (AS sX U S))) :=
        (fun {k : Type u} [inst_713 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_714 : DecidableEq ι] (U : ι → X.Opens) [inst_715 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) =>   (isAffineOpen_interOf sX U hU S).isoSpec);
    ∃ (isoA_inv_ι : (∀ {k : Type u} [inst_716 : Field k] [inst_717 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_718 : DecidableEq ι] [inst_719 : Fintype ι] (U : ι → X.Opens) [inst_720 : IsSeparated sX] [inst_721 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), ((isoA sX U hU S).inv ≫ (interOf U S).ι) = fromSpecX sX U hU S)),
    let isoX : (∀ {k : Type u} [inst_722 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_723 : DecidableEq ι] (U : ι → X.Opens) [inst_724 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (interDiagram U).obj S ≅ Spec (CommRingCat.of (AS sX U S))) :=
        (fun {k : Type u} [inst_722 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_723 : DecidableEq ι] (U : ι → X.Opens) [inst_724 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) =>   isoA sX U hU S);
    ∃ (interDiagram_map_iso : (∀ {k : Type u} [inst_725 : Field k] [inst_726 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_727 : DecidableEq ι] [inst_728 : Fintype ι] (U : ι → X.Opens) [inst_729 : IsSeparated sX] [inst_730 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (f : S ⟶ T), (interDiagram U).map f = (isoX sX U hU S).hom ≫ sr sX U (leOfHom f) ≫ (isoX sX U hU T).inv)),
    let coconeP : (∀ {k : Type u} [inst_731 : Field k] [inst_732 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_733 : DecidableEq ι] [inst_734 : Fintype ι] (U : ι → X.Opens) [inst_735 : IsSeparated sX] [inst_736 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Cocone (interDiagram U)) :=
        (fun {k : Type u} [inst_731 : Field k] [inst_732 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_733 : DecidableEq ι] [inst_734 : Fintype ι] (U : ι → X.Opens) [inst_735 : IsSeparated sX] [inst_736 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => {
            pt := PX sX U hU
            ι := { app S := (isoX sX U hU S).hom ≫ pieceP sX U hU S
                   naturality S T f := by
                     simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
                     rw [interDiagram_map_iso sX U hU f, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
                       sr_pieceP] } });
    ∃ (anonInst18 : (∀ {k : Type u} [inst_737 : Field k] [inst_738 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_739 : DecidableEq ι] [inst_740 : Fintype ι] (U : ι → X.Opens) [inst_741 : IsSeparated sX] [inst_742 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsOpenImmersion ((coconeP sX U hU).ι.app S))),
    ∃ (isIso_coconeP : (∀ {k : Type u} [inst_743 : Field k] [inst_744 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_745 : DecidableEq ι] [inst_746 : Fintype ι] (U : ι → X.Opens) [inst_747 : IsSeparated sX] [inst_748 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), IsIso (colimit.desc (interDiagram U) (coconeP sX U hU)))),
    True := by
  intro L θ LS LS_nat isIntegral_schemeLift schemeHomLift_isOpenImmersion hasRes_schemeHomLift isOpenImmersion_of_schemeHomLift isSeparated_of_schemeHomLift locallyOfFiniteType_of_schemeHomLift isIntegral_of_schemeLift schemeHomLift_pointsHomeo schemeLiftFunctor schemeLift schemeHomLift pointsHomeo ringLift I0 model Var gen NS interOf interOf_mono interDiagram anonInst1 unionNS unionNS_le_left unionNS_le_right mem_interOf_union anonInst2 interCocone anonInst3 anonInst4 isIso_interCocone isAffineOpen_interOf AS anonInst6 resAS resAS_comp nGen ggX genX mX anonInst7 coeffSet anonInst8 k0s small_k0s perfectField_k0s MX mmX mmX_id mmX_comp deltaX isPullback_X SpecMap_res_gamma isPullback_X_trans fromSpecX fromSpecX_eq SpecMap_res_fromSpecX range_fromSpecX fromSpecX_sX anonInst9 isOpenImmersion_SpecRes K0 anonInst10 M0 F0 base0 s0 F0_map_s0 c0 EM EK EM_nat EK_nat
  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  letI anonInst5 : ∀ {k : Type u} [inst_197 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι), CommRing (AS sX U S) :=
    fun {k : Type u} [inst_197 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι) => (inferInstance : CommRing Γ(X, interOf U S))

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let jS : ∀ {k : Type u} [inst_561 : Field k] [inst_562 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_563 : DecidableEq ι] [inst_564 : Fintype ι] (U : ι → X.Opens) [inst_565 : IsSeparated sX] [inst_566 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Spec (CommRingCat.of (AS sX U S)) ⟶ schemeLift ((F0 sX U hU).obj S) :=
    fun {k : Type u} [inst_561 : Field k] [inst_562 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_563 : DecidableEq ι] [inst_564 : Fintype ι] (U : ι → X.Opens) [inst_565 : IsSeparated sX] [inst_566 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) => 
      Spec.map (CommRingCat.ofHom (deltaX sX U hU S)) ≫ (EM sX U hU S).inv

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let tK : ∀ {k : Type u} [inst_567 : Field k] [inst_568 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_569 : DecidableEq ι] [inst_570 : Fintype ι] (U : ι → X.Opens) [inst_571 : IsSeparated sX] [inst_572 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Spec (.of k) ⟶ schemeLift (base0 sX U hU) :=
    fun {k : Type u} [inst_567 : Field k] [inst_568 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_569 : DecidableEq ι] [inst_570 : Fintype ι] (U : ι → X.Opens) [inst_571 : IsSeparated sX] [inst_572 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => 
      Spec.map (CommRingCat.ofHom (algebraMap (k0s sX U hU) k)) ≫ (EK sX U hU).inv

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  have tK_eq : ∀ {k : Type u} [inst_573 : Field k] [inst_574 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_575 : DecidableEq ι] [inst_576 : Fintype ι] (U : ι → X.Opens) [inst_577 : IsSeparated sX] [inst_578 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), tK sX U hU =
      Spec.map (CommRingCat.ofHom (algebraMap (k0s sX U hU) k)) ≫ (EK sX U hU).inv := by
    intro k inst_573 inst_574 X sX ι inst_575 inst_576 U inst_577 inst_578 hU
    exact rfl

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  have isPullback_lift : ∀ {k : Type u} [inst_579 : Field k] [inst_580 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_581 : DecidableEq ι] [inst_582 : Fintype ι] (U : ι → X.Opens) [inst_583 : IsSeparated sX] [inst_584 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsPullback (jS sX U hU S) (Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S))))
        (schemeHomLift (s0 sX U hU S)) (tK sX U hU) := by
    intro k inst_579 inst_580 X sX ι inst_581 inst_582 U inst_583 inst_584 hU S
    refine (isPullback_X sX U hU S).of_iso (Iso.refl _) (EM sX U hU S).symm (Iso.refl _)
      (EK sX U hU).symm (by simp [jS]) (by simp) ?_ (by simp [tK])
    rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← EK_nat, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  have isPullback_lift_trans : ∀ {k : Type u} [inst_585 : Field k] [inst_586 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_587 : DecidableEq ι] [inst_588 : Fintype ι] (U : ι → X.Opens) [inst_589 : IsSeparated sX] [inst_590 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (f : S ⟶ T), IsPullback (jS sX U hU S) (Spec.map (CommRingCat.ofHom (resAS sX U (leOfHom f)).toRingHom))
        (schemeHomLift ((F0 sX U hU).map f)) (jS sX U hU T) := by
    intro k inst_585 inst_586 X sX ι inst_587 inst_588 U inst_589 inst_590 hU S T f
    refine (isPullback_X_trans sX U hU (leOfHom f)).of_iso (Iso.refl _) (EM sX U hU S).symm
      (Iso.refl _) (EM sX U hU T).symm (by simp [jS]) (by simp) ?_ (by simp [jS])
    rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← EM_nat, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]

  clear_value jS tK

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  haveI anonInst11 : ∀ {k : Type u} [inst_591 : Field k] [inst_592 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_593 : DecidableEq ι] [inst_594 : Fintype ι] (U : ι → X.Opens) [inst_595 : IsSeparated sX] [inst_596 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Flat (tK sX U hU) := by
    intro k inst_591 inst_592 X sX ι inst_593 inst_594 U inst_595 inst_596 hU
    have : Flat (Spec.map (CommRingCat.ofHom (algebraMap (k0s sX U hU) k))) := by
      rw [HasRingHomProperty.Spec_iff (P := @Flat)]
      change Module.Flat (k0s sX U hU) k
      infer_instance
    rw [tK_eq sX U hU]; infer_instance

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  haveI anonInst12 : ∀ {k : Type u} [inst_597 : Field k] [inst_598 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_599 : DecidableEq ι] [inst_600 : Fintype ι] (U : ι → X.Opens) [inst_601 : IsSeparated sX] [inst_602 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Surjective (tK sX U hU) := by
    intro k inst_597 inst_598 X sX ι inst_599 inst_600 U inst_601 inst_602 hU
    have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap (k0s sX U hU) k))) := by
      constructor
      intro y
      refine ⟨IsLocalRing.closedPoint k, ?_⟩
      exact Subsingleton.elim _ _
    rw [tK_eq sX U hU]; infer_instance

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  haveI anonInst13 : ∀ {k : Type u} [inst_603 : Field k] [inst_604 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_605 : DecidableEq ι] [inst_606 : Fintype ι] (U : ι → X.Opens) [inst_607 : IsSeparated sX] [inst_608 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), QuasiCompact (tK sX U hU) := by
    intro k inst_603 inst_604 X sX ι inst_605 inst_606 U inst_607 inst_608 hU
    rw [tK_eq sX U hU]; infer_instance

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  haveI anonInst14 : ∀ {k : Type u} [inst_609 : Field k] [inst_610 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_611 : DecidableEq ι] [inst_612 : Fintype ι] (U : ι → X.Opens) [inst_613 : IsSeparated sX] [inst_614 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Surjective (jS sX U hU S) := by
    intro k inst_609 inst_610 X sX ι inst_611 inst_612 U inst_613 inst_614 hU S
    exact
      MorphismProperty.of_isPullback (P := @Surjective) (isPullback_lift sX U hU S).flip inferInstance

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  haveI anonInst15 : ∀ {k : Type u} [inst_615 : Field k] [inst_616 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_617 : DecidableEq ι] [inst_618 : Fintype ι] (U : ι → X.Opens) [inst_619 : IsSeparated sX] [inst_620 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Flat (jS sX U hU S) := by
    intro k inst_615 inst_616 X sX ι inst_617 inst_618 U inst_619 inst_620 hU S
    exact
      MorphismProperty.of_isPullback (P := @Flat) (isPullback_lift sX U hU S).flip inferInstance

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  haveI anonInst16 : ∀ {k : Type u} [inst_621 : Field k] [inst_622 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_623 : DecidableEq ι] [inst_624 : Fintype ι] (U : ι → X.Opens) [inst_625 : IsSeparated sX] [inst_626 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), QuasiCompact (jS sX U hU S) := by
    intro k inst_621 inst_622 X sX ι inst_623 inst_624 U inst_625 inst_626 hU S
    exact
      MorphismProperty.of_isPullback (P := @QuasiCompact) (isPullback_lift sX U hU S).flip inferInstance

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  haveI isOpenImmersion_F0_map : ∀ {k : Type u} [inst_627 : Field k] [inst_628 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_629 : DecidableEq ι] [inst_630 : Fintype ι] (U : ι → X.Opens) [inst_631 : IsSeparated sX] [inst_632 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (f : S ⟶ T), IsOpenImmersion ((F0 sX U hU).map f) := by
    intro k inst_627 inst_628 X sX ι inst_629 inst_630 U inst_631 inst_632 hU S T f
    haveI := isOpenImmersion_SpecRes sX U hU (leOfHom f)
    haveI : IsOpenImmersion (schemeHomLift ((F0 sX U hU).map f)) :=
      OMAFpqc.isOpenImmersion_of_isPullback (isPullback_lift_trans sX U hU f)
    exact isOpenImmersion_of_schemeHomLift _

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let sr : ∀ {k : Type u} [inst_633 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_634 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} (h : S ≤ T), Spec (CommRingCat.of (AS sX U S)) ⟶ Spec (CommRingCat.of (AS sX U T)) :=
    fun {k : Type u} [inst_633 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_634 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} (h : S ≤ T) => 
      Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom)

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  have sr_comp : ∀ {k : Type u} [inst_635 : Field k] [inst_636 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_637 : DecidableEq ι] [inst_638 : Fintype ι] (U : ι → X.Opens) [inst_639 : IsSeparated sX] [inst_640 : LocallyOfFiniteType sX] {S : NS ι} {T : NS ι} {V : NS ι} (h1 : S ≤ T) (h2 : T ≤ V), (sr sX U h1 ≫ sr sX U h2) = sr sX U (h1.trans h2) := by
    intro k inst_635 inst_636 X sX ι inst_637 inst_638 U inst_639 inst_640 S T V h1 h2
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x => resAS_comp sX U h1 h2 x)

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  have mem_range_sr : ∀ {k : Type u} [inst_641 : Field k] [inst_642 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_643 : DecidableEq ι] [inst_644 : Fintype ι] (U : ι → X.Opens) [inst_645 : IsSeparated sX] [inst_646 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {K : NS ι} (h : S ≤ K) (p : Spec (CommRingCat.of (AS sX U K))), p ∈ Set.range (sr sX U h) ↔ fromSpecX sX U hU K p ∈ interOf U S := by
    intro k inst_641 inst_642 X sX ι inst_643 inst_644 U inst_645 inst_646 hU S K h p
    constructor
    · rintro ⟨a, rfl⟩
      rw [← Scheme.Hom.comp_apply, SpecMap_res_fromSpecX (sX := sX) (U := U) (hU := hU) (h := h), ← SetLike.mem_coe, ← range_fromSpecX sX U hU]
      exact ⟨a, rfl⟩
    · intro hp
      rw [← SetLike.mem_coe, ← range_fromSpecX sX U hU] at hp
      obtain ⟨a, ha⟩ := hp
      refine ⟨a, (fromSpecX sX U hU K).isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, SpecMap_res_fromSpecX (sX := sX) (U := U) (hU := hU) (h := h), ha]

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  haveI isLocallyDirected_F0 : ∀ {k : Type u} [inst_647 : Field k] [inst_648 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_649 : DecidableEq ι] [inst_650 : Fintype ι] (U : ι → X.Opens) [inst_651 : IsSeparated sX] [inst_652 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), (F0 sX U hU ⋙ Scheme.forget).IsLocallyDirected := by
    intro k inst_647 inst_648 X sX ι inst_649 inst_650 U inst_651 inst_652 hU
    constructor
    intro S T K fS fT xS xT hxy
    change ↥((F0 sX U hU).obj S) at xS
    change ↥((F0 sX U hU).obj T) at xT
    change (F0 sX U hU).map fS xS = (F0 sX U hU).map fT xT at hxy
    obtain ⟨p, hp⟩ := (jS sX U hU K).surjective
      (pointsHomeo _ ((F0 sX U hU).map fS xS))
    obtain ⟨a, -, ha2⟩ := exists_of_isPullback (isPullback_lift_trans sX U hU fS)
      (pointsHomeo _ xS) p (by rw [schemeHomLift_pointsHomeo, hp])
    obtain ⟨b, -, hb2⟩ := exists_of_isPullback (isPullback_lift_trans sX U hU fT)
      (pointsHomeo _ xT) p (by rw [schemeHomLift_pointsHomeo, ← hxy, hp])
    have hpS := (mem_range_sr sX U hU (leOfHom fS) p).1 ⟨a, ha2⟩
    have hpT := (mem_range_sr sX U hU (leOfHom fT) p).1 ⟨b, hb2⟩
    have hpW := mem_interOf_union U hpS hpT
    have hWK : unionNS S T ≤ K := (unionNS_le_left S T).trans (leOfHom fS)
    obtain ⟨q, hq⟩ := (mem_range_sr sX U hU hWK p).2 hpW
    have key : ∀ (A : NS ι) (hA : unionNS S T ≤ A) (fA : A ⟶ K) (xA : (F0 sX U hU).obj A),
        schemeHomLift ((F0 sX U hU).map fA) (pointsHomeo _ xA) = jS sX U hU K p →
        (F0 sX U hU).map (homOfLE hA) ((pointsHomeo _).symm (jS sX U hU _ q)) = xA := by
      intro A hA fA xA hxA
      apply (pointsHomeo _).injective
      rw [← schemeHomLift_pointsHomeo, Homeomorph.apply_symm_apply, ← Scheme.Hom.comp_apply,
        (isPullback_lift_trans sX U hU (homOfLE hA)).w, Scheme.Hom.comp_apply]
      apply (schemeHomLift ((F0 sX U hU).map fA)).isOpenEmbedding.injective
      rw [hxA, ← Scheme.Hom.comp_apply, (isPullback_lift_trans sX U hU fA).w, ← Scheme.Hom.comp_apply,
        ← Category.assoc, sr_comp]
      exact congrArg (jS sX U hU K) hq
    refine ⟨unionNS S T, homOfLE (unionNS_le_left S T), homOfLE (unionNS_le_right S T),
      (pointsHomeo _).symm (jS sX U hU _ q), ?_, ?_⟩
    · exact key S (unionNS_le_left S T) fS xS (by rw [schemeHomLift_pointsHomeo, hp])
    · exact key T (unionNS_le_right S T) fT xT (by rw [schemeHomLift_pointsHomeo, ← hxy, hp])

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let X0 : ∀ {k : Type u} [inst_653 : Field k] [inst_654 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_655 : DecidableEq ι] [inst_656 : Fintype ι] (U : ι → X.Opens) [inst_657 : IsSeparated sX] [inst_658 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Scheme.{0} :=
    fun {k : Type u} [inst_653 : Field k] [inst_654 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_655 : DecidableEq ι] [inst_656 : Fintype ι] (U : ι → X.Opens) [inst_657 : IsSeparated sX] [inst_658 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => colimit (F0 sX U hU)

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let sX0 : ∀ {k : Type u} [inst_659 : Field k] [inst_660 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_661 : DecidableEq ι] [inst_662 : Fintype ι] (U : ι → X.Opens) [inst_663 : IsSeparated sX] [inst_664 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), X0 sX U hU ⟶ base0 sX U hU :=
    fun {k : Type u} [inst_659 : Field k] [inst_660 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_661 : DecidableEq ι] [inst_662 : Fintype ι] (U : ι → X.Opens) [inst_663 : IsSeparated sX] [inst_664 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => colimit.desc (F0 sX U hU) (c0 sX U hU)

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  have ι_sX0 : ∀ {k : Type u} [inst_665 : Field k] [inst_666 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_667 : DecidableEq ι] [inst_668 : Fintype ι] (U : ι → X.Opens) [inst_669 : IsSeparated sX] [inst_670 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (colimit.ι (F0 sX U hU) S ≫ sX0 sX U hU) = s0 sX U hU S := by
    intro k inst_665 inst_666 X sX ι inst_667 inst_668 U inst_669 inst_670 hU S
    exact
      colimit.ι_desc _ _

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let PX : ∀ {k : Type u} [inst_671 : Field k] [inst_672 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_673 : DecidableEq ι] [inst_674 : Fintype ι] (U : ι → X.Opens) [inst_675 : IsSeparated sX] [inst_676 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Scheme.{u} :=
    fun {k : Type u} [inst_671 : Field k] [inst_672 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_673 : DecidableEq ι] [inst_674 : Fintype ι] (U : ι → X.Opens) [inst_675 : IsSeparated sX] [inst_676 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => pullback (schemeHomLift (sX0 sX U hU)) (tK sX U hU)

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  have lift_comp' : ∀ {A : Scheme.{0}} {B : Scheme.{0}} {C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C), schemeHomLift (f ≫ g) = schemeHomLift f ≫ schemeHomLift g := by
    intro A B C f g
    exact
      schemeLiftFunctor.map_comp f g

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  have lift_ι_sX0 : ∀ {k : Type u} [inst_677 : Field k] [inst_678 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_679 : DecidableEq ι] [inst_680 : Fintype ι] (U : ι → X.Opens) [inst_681 : IsSeparated sX] [inst_682 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (schemeHomLift (colimit.ι (F0 sX U hU) S) ≫ schemeHomLift (sX0 sX U hU)) =
        schemeHomLift (s0 sX U hU S) := by
    intro k inst_677 inst_678 X sX ι inst_679 inst_680 U inst_681 inst_682 hU S
    exact (schemeLiftFunctor.map_comp _ _).symm.trans (congrArg schemeHomLift (ι_sX0 sX U hU S))

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let pieceP : ∀ {k : Type u} [inst_683 : Field k] [inst_684 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_685 : DecidableEq ι] [inst_686 : Fintype ι] (U : ι → X.Opens) [inst_687 : IsSeparated sX] [inst_688 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Spec (CommRingCat.of (AS sX U S)) ⟶ PX sX U hU :=
    fun {k : Type u} [inst_683 : Field k] [inst_684 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_685 : DecidableEq ι] [inst_686 : Fintype ι] (U : ι → X.Opens) [inst_687 : IsSeparated sX] [inst_688 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) => 
      pullback.lift (jS sX U hU S ≫ schemeHomLift (colimit.ι (F0 sX U hU) S))
        (Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S)))) (by
          rw [Category.assoc, lift_ι_sX0]
          exact (isPullback_lift sX U hU S).w)

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  have isPullback_pieceP : ∀ {k : Type u} [inst_689 : Field k] [inst_690 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_691 : DecidableEq ι] [inst_692 : Fintype ι] (U : ι → X.Opens) [inst_693 : IsSeparated sX] [inst_694 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsPullback (jS sX U hU S) (pieceP sX U hU S) (schemeHomLift (colimit.ι (F0 sX U hU) S))
        (pullback.fst _ _) := by
    intro k inst_689 inst_690 X sX ι inst_691 inst_692 U inst_693 inst_694 hU S
    refine IsPullback.of_bot ?_ (by simp only [pieceP, pullback.lift_fst]) (IsPullback.of_hasPullback _ _)
    simp only [pieceP, pullback.lift_snd, lift_ι_sX0]
    exact isPullback_lift sX U hU S

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  have pieceP_fst_apply : ∀ {k : Type u} [inst_695 : Field k] [inst_696 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_697 : DecidableEq ι] [inst_698 : Fintype ι] (U : ι → X.Opens) [inst_699 : IsSeparated sX] [inst_700 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) (a : Spec (CommRingCat.of (AS sX U S))), schemeHomLift (colimit.ι (F0 sX U hU) S) (jS sX U hU S a) =
        pullback.fst (schemeHomLift (sX0 sX U hU)) (tK sX U hU) (pieceP sX U hU S a) := by
    intro k inst_695 inst_696 X sX ι inst_697 inst_698 U inst_699 inst_700 hU S a
    rw [← Scheme.Hom.comp_apply, (isPullback_pieceP sX U hU S).w, Scheme.Hom.comp_apply]

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  haveI anonInst17 : ∀ {k : Type u} [inst_701 : Field k] [inst_702 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_703 : DecidableEq ι] [inst_704 : Fintype ι] (U : ι → X.Opens) [inst_705 : IsSeparated sX] [inst_706 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsOpenImmersion (pieceP sX U hU S) := by
    intro k inst_701 inst_702 X sX ι inst_703 inst_704 U inst_705 inst_706 hU S
    exact
      MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_pieceP sX U hU S)
        inferInstance

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  have sr_pieceP : ∀ {k : Type u} [inst_707 : Field k] [inst_708 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_709 : DecidableEq ι] [inst_710 : Fintype ι] (U : ι → X.Opens) [inst_711 : IsSeparated sX] [inst_712 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), (sr sX U h ≫ pieceP sX U hU T) = pieceP sX U hU S := by
    intro k inst_707 inst_708 X sX ι inst_709 inst_710 U inst_711 inst_712 hU S T h
    apply pullback.hom_ext
    · simp only [pieceP, Category.assoc, pullback.lift_fst]
      rw [← Category.assoc, ← (isPullback_lift_trans sX U hU (homOfLE h)).w, Category.assoc,
        ← lift_comp', colimit.w]
    · simp only [pieceP, Category.assoc, pullback.lift_snd]
      exact SpecMap_res_gamma sX U h

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let isoA : ∀ {k : Type u} [inst_713 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_714 : DecidableEq ι] (U : ι → X.Opens) [inst_715 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (interOf U S).toScheme ≅ Spec (CommRingCat.of (AS sX U S)) :=
    fun {k : Type u} [inst_713 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_714 : DecidableEq ι] (U : ι → X.Opens) [inst_715 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) => 
      (isAffineOpen_interOf sX U hU S).isoSpec

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  have isoA_inv_ι : ∀ {k : Type u} [inst_716 : Field k] [inst_717 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_718 : DecidableEq ι] [inst_719 : Fintype ι] (U : ι → X.Opens) [inst_720 : IsSeparated sX] [inst_721 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), ((isoA sX U hU S).inv ≫ (interOf U S).ι) = fromSpecX sX U hU S := by
    intro k inst_716 inst_717 X sX ι inst_718 inst_719 U inst_720 inst_721 hU S
    rw [fromSpecX_eq sX U hU S]; exact IsAffineOpen.isoSpec_inv_ι _

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let isoX : ∀ {k : Type u} [inst_722 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_723 : DecidableEq ι] (U : ι → X.Opens) [inst_724 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (interDiagram U).obj S ≅ Spec (CommRingCat.of (AS sX U S)) :=
    fun {k : Type u} [inst_722 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_723 : DecidableEq ι] (U : ι → X.Opens) [inst_724 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) => 
      isoA sX U hU S

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  have interDiagram_map_iso : ∀ {k : Type u} [inst_725 : Field k] [inst_726 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_727 : DecidableEq ι] [inst_728 : Fintype ι] (U : ι → X.Opens) [inst_729 : IsSeparated sX] [inst_730 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (f : S ⟶ T), (interDiagram U).map f = (isoX sX U hU S).hom ≫ sr sX U (leOfHom f) ≫ (isoX sX U hU T).inv := by
    intro k inst_725 inst_726 X sX ι inst_727 inst_728 U inst_729 inst_730 hU S T f
    have e : X.homOfLE (interOf_mono U (leOfHom f)) =
        (isoA sX U hU S).hom ≫ sr sX U (leOfHom f) ≫ (isoA sX U hU T).inv := by
      rw [← cancel_mono (interOf U T).ι, Scheme.homOfLE_ι, Category.assoc, Category.assoc, isoA_inv_ι sX U hU T,
        SpecMap_res_fromSpecX (sX := sX) (U := U) (hU := hU) (h := leOfHom f), ← isoA_inv_ι sX U hU S,
        Iso.hom_inv_id_assoc]
    exact e

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  let coconeP : ∀ {k : Type u} [inst_731 : Field k] [inst_732 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_733 : DecidableEq ι] [inst_734 : Fintype ι] (U : ι → X.Opens) [inst_735 : IsSeparated sX] [inst_736 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Cocone (interDiagram U) :=
    fun {k : Type u} [inst_731 : Field k] [inst_732 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_733 : DecidableEq ι] [inst_734 : Fintype ι] (U : ι → X.Opens) [inst_735 : IsSeparated sX] [inst_736 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => {
      pt := PX sX U hU
      ι := { app S := (isoX sX U hU S).hom ≫ pieceP sX U hU S
             naturality S T f := by
               simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
               rw [interDiagram_map_iso sX U hU f, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
                 sr_pieceP] } }

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  haveI anonInst18 : ∀ {k : Type u} [inst_737 : Field k] [inst_738 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_739 : DecidableEq ι] [inst_740 : Fintype ι] (U : ι → X.Opens) [inst_741 : IsSeparated sX] [inst_742 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsOpenImmersion ((coconeP sX U hU).ι.app S) := by
    intro k inst_737 inst_738 X sX ι inst_739 inst_740 U inst_741 inst_742 hU S
    change IsOpenImmersion ((isoX sX U hU S).hom ≫ pieceP sX U hU S)
    infer_instance

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift in
  have isIso_coconeP : ∀ {k : Type u} [inst_743 : Field k] [inst_744 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_745 : DecidableEq ι] [inst_746 : Fintype ι] (U : ι → X.Opens) [inst_747 : IsSeparated sX] [inst_748 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), IsIso (colimit.desc (interDiagram U) (coconeP sX U hU)) := by
    intro k inst_743 inst_744 X sX ι inst_745 inst_746 U inst_747 inst_748 hU
    apply isIso_colimit_desc
    · intro p
      obtain ⟨S, x, hx⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (F0 sX U hU)
        ((pointsHomeo _).symm
          (pullback.fst (schemeHomLift (sX0 sX U hU)) (tK sX U hU) p))
      obtain ⟨z, -, hz⟩ := exists_of_isPullback (isPullback_pieceP sX U hU S)
        (pointsHomeo _ x) p (by
          rw [schemeHomLift_pointsHomeo, hx, Homeomorph.apply_symm_apply])
      refine ⟨S, (isoX sX U hU S).inv z, ?_⟩
      change ((isoX sX U hU S).hom ≫ pieceP sX U hU S) ((isoX sX U hU S).inv z) = p
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc, hz]
    · intro S T xS xT h
      change ((isoX sX U hU S).hom ≫ pieceP sX U hU S) xS =
        ((isoX sX U hU T).hom ≫ pieceP sX U hU T) xT at h
      set a := (isoX sX U hU S).hom xS with ha
      set b := (isoX sX U hU T).hom xT with hb
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ← ha, ← hb] at h
      have h1 : colimit.ι (F0 sX U hU) S ((pointsHomeo _).symm (jS sX U hU S a)) =
          colimit.ι (F0 sX U hU) T ((pointsHomeo _).symm (jS sX U hU T b)) := by
        apply (pointsHomeo _).injective
        rw [← schemeHomLift_pointsHomeo, ← schemeHomLift_pointsHomeo, Homeomorph.apply_symm_apply,
          Homeomorph.apply_symm_apply, pieceP_fst_apply, pieceP_fst_apply, h]
      obtain ⟨K, fS, fT, x, hxS, hxT⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff _).1 h1
      have hp : schemeHomLift (colimit.ι (F0 sX U hU) K) (pointsHomeo _ x) =
          pullback.fst (schemeHomLift (sX0 sX U hU)) (tK sX U hU) (pieceP sX U hU S a) := by
        rw [schemeHomLift_pointsHomeo, ← colimit.w (F0 sX U hU) fS, Scheme.Hom.comp_apply, hxS,
          ← schemeHomLift_pointsHomeo, Homeomorph.apply_symm_apply, pieceP_fst_apply]
      obtain ⟨z, -, hz⟩ := exists_of_isPullback (isPullback_pieceP sX U hU K)
        (pointsHomeo _ x) (pieceP sX U hU S a) hp
      have hzS : sr sX U (leOfHom fS) z = a := by
        apply (pieceP sX U hU S).isOpenEmbedding.injective
        rw [← Scheme.Hom.comp_apply, sr_pieceP, hz]
      have hzT : sr sX U (leOfHom fT) z = b := by
        apply (pieceP sX U hU T).isOpenEmbedding.injective
        rw [← Scheme.Hom.comp_apply, sr_pieceP, hz, h]
      refine ⟨K, fS, fT, (isoX sX U hU K).inv z, ?_, ?_⟩
      · rw [interDiagram_map_iso sX U hU fS, ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc,
          Scheme.Hom.comp_apply, hzS, ha, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
        rfl
      · rw [interDiagram_map_iso sX U hU fT, ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc,
          Scheme.Hom.comp_apply, hzT, hb, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
        rfl

  try clear_value sX0

  exact ⟨@jS, @tK, @isPullback_lift, @anonInst11, @anonInst12, @anonInst13, @anonInst14, @anonInst15, @anonInst16, @isOpenImmersion_F0_map, @isLocallyDirected_F0, @sX0, @lift_ι_sX0, @anonInst17, @sr_pieceP, @isoA_inv_ι, @interDiagram_map_iso, @anonInst18, @isIso_coconeP, trivial⟩

open Cardinal TensorProduct MvPolynomial OMASpread CategoryTheory Limits AlgebraicGeometry Opposite OMAULift OMAFpqc in
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem blockB4 :
    ∀ (L : Scheme.{0} ⥤ Scheme.{u}) (θ : ∀ X : Scheme.{0}, X ≃ₜ L.obj X) (LS : ∀ R : CommRingCat.{0}, L.obj (Spec R) ≅ Spec (CommRingCat.of (ULift.{u} R))) (LS_nat : ∀ {R R' : CommRingCat.{0}} (φ : R ⟶ R'), CategoryTheory.CategoryStruct.comp (L.map (Spec.map φ)) (LS R).hom = CategoryTheory.CategoryStruct.comp (LS R').hom (Spec.map (CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp (φ.hom.comp ULift.ringEquiv.toRingHom))))) (isIntegral_schemeLift : ∀ (X : Scheme.{0}) [IsIntegral X], IsIntegral (L.obj X)) (schemeHomLift_isOpenImmersion : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f], IsOpenImmersion (L.map f)) (hasRes_schemeHomLift : ∀ {S X : Scheme.{0}} (sX : X ⟶ S), AlgebraicGeometry.Scheme.HasResolution sX → AlgebraicGeometry.Scheme.HasResolution (L.map sX)) (isOpenImmersion_of_schemeHomLift : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion (L.map f)], IsOpenImmersion f) (isSeparated_of_schemeHomLift : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [IsSeparated (L.map f)], IsSeparated f) (locallyOfFiniteType_of_schemeHomLift : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [LocallyOfFiniteType (L.map f)], LocallyOfFiniteType f) (isIntegral_of_schemeLift : ∀ (X : Scheme.{0}) [IsIntegral (L.obj X)], IsIntegral X) (schemeHomLift_pointsHomeo : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) (x : X), L.map f (θ X x) = θ Y (f x)),
    let schemeLiftFunctor : Scheme.{0} ⥤ Scheme.{u} := L;
    let schemeLift : Scheme.{0} → Scheme.{u} := fun X => L.obj X;
    let schemeHomLift : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y), schemeLift X ⟶ schemeLift Y := fun f => L.map f;
    let pointsHomeo : ∀ X : Scheme.{0}, X ≃ₜ schemeLift X := θ;
    let ringLift : CommRingCat.{0} ⥤ CommRingCat.{u} :=
        { obj := fun R => CommRingCat.of (ULift.{u} R)
          map := fun f => CommRingCat.ofHom
            (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom)) };
    ∀ (I0 : (∀ {k0 : Type u} {A : Type u} [inst_44 : Field k0] [inst_45 : CommRing A] [inst_46 : Algebra k0 A] {σ : Type} (g : σ → A), Ideal (MvPolynomial σ k0))),
    let model : (∀ {k0 : Type u} {A : Type u} [inst_47 : Field k0] [inst_48 : CommRing A] [inst_49 : Algebra k0 A] {σ : Type} (g : σ → A), Type _) :=
        (fun {k0 : Type u} {A : Type u} [inst_47 : Field k0] [inst_48 : CommRing A] [inst_49 : Algebra k0 A] {σ : Type} (g : σ → A) => MvPolynomial σ k0 ⧸ I0 (k0 := k0) g);
    let Var : (∀ {N : Type} [inst_120 : Preorder N] (m : N → Type) (S : N), Type) :=
        (fun {N : Type} [inst_120 : Preorder N] (m : N → Type) (S : N) => Σ T : {T : N // S ≤ T}, m T.1);
    ∀ (gen : (∀ {k : Type u} [inst_121 : Field k] {N : Type} [inst_122 : Preorder N] (A : N → Type u) [inst_123 : ∀ S, CommRing (A S)] [inst_124 : ∀ S, Algebra k (A S)] (res : ∀ {S T : N}, S ≤ T → A T →ₐ[k] A S) (m : N → Type) (gg : ∀ S, m S → A S) (S : N), Var m S → A S)),
    let NS : (∀ (ι : Type), Type) :=
        (fun (ι : Type) => (({S : Finset ι // S.Nonempty}) : Type)ᵒᵈ);
    ∀ (interOf : (∀ {X : Scheme.{u}} {ι : Type} (U : ι → X.Opens) (S : NS ι), X.Opens)),
    ∀ (interOf_mono : (∀ {X : Scheme.{u}} {ι : Type} [inst_179 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} (h : S ≤ T), interOf U S ≤ interOf U T)),
    let interDiagram : (∀ {X : Scheme.{u}} {ι : Type} [inst_180 : DecidableEq ι] (U : ι → X.Opens), NS ι ⥤ Scheme.{u}) :=
        (fun {X : Scheme.{u}} {ι : Type} [inst_180 : DecidableEq ι] (U : ι → X.Opens) => {
            obj S := interOf U S
            map f := X.homOfLE (interOf_mono U (leOfHom f))
            map_id S := X.homOfLE_rfl _
            map_comp f g := (X.homOfLE_homOfLE _ _).symm });
    ∀ (anonInst1 : (∀ {X : Scheme.{u}} {ι : Type} [inst_181 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι) (T : NS ι) (f : S ⟶ T), IsOpenImmersion ((interDiagram U).map f))),
    ∀ (unionNS : (∀ {ι : Type} [inst_182 : DecidableEq ι] (S : NS ι) (T : NS ι), NS ι)),
    ∀ (unionNS_le_left : (∀ {ι : Type} [inst_183 : DecidableEq ι] (S : NS ι) (T : NS ι), unionNS S T ≤ S)),
    ∀ (unionNS_le_right : (∀ {ι : Type} [inst_184 : DecidableEq ι] (S : NS ι) (T : NS ι), unionNS S T ≤ T)),
    ∀ (mem_interOf_union : (∀ {X : Scheme.{u}} {ι : Type} [inst_185 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} {x : X} (hS : x ∈ interOf U S) (hT : x ∈ interOf U T), x ∈ interOf U (unionNS S T))),
    ∀ (anonInst2 : (∀ {X : Scheme.{u}} {ι : Type} [inst_187 : DecidableEq ι] (U : ι → X.Opens), (interDiagram U ⋙ Scheme.forget).IsLocallyDirected)),
    let interCocone : (∀ {X : Scheme.{u}} {ι : Type} [inst_188 : DecidableEq ι] (U : ι → X.Opens), Cocone (interDiagram U)) :=
        (fun {X : Scheme.{u}} {ι : Type} [inst_188 : DecidableEq ι] (U : ι → X.Opens) => {
            pt := X
            ι := { app S := (interOf U S).ι
                   naturality S T f := by simp [interDiagram] } });
    ∀ (anonInst3 : (∀ {X : Scheme.{u}} {ι : Type} [inst_189 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι), IsOpenImmersion ((interCocone U).ι.app S))),
    ∀ (anonInst4 : (∀ {ι : Type}, Small.{u} (NS ι))),
    ∀ (isIso_interCocone : (∀ {X : Scheme.{u}} {ι : Type} [inst_190 : DecidableEq ι] (U : ι → X.Opens) (hU : ∀ x : X, ∃ i, x ∈ U i), IsIso (colimit.desc (interDiagram U) (interCocone U)))),
    ∀ (isAffineOpen_interOf : (∀ {k : Type u} [inst_193 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_194 : DecidableEq ι] (U : ι → X.Opens) [inst_195 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsAffineOpen (interOf U S))),
    let AS : (∀ {k : Type u} [inst_196 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι), Type u) :=
        (fun {k : Type u} [inst_196 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι) => Function.const _ Γ(X, interOf U S) sX);
    letI anonInst5 : (∀ {k : Type u} [inst_197 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι), CommRing (AS sX U S)) :=
        (fun {k : Type u} [inst_197 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι) => (inferInstance : CommRing Γ(X, interOf U S)));
    ∀ (anonInst6 : (∀ {k : Type u} [inst_202 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_203 : DecidableEq ι] (U : ι → X.Opens) (S : NS ι), Algebra k (AS sX U S))),
    ∀ (resAS : (∀ {k : Type u} [inst_206 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_207 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} (h : S ≤ T), AS sX U T →ₐ[k] AS sX U S)),
    ∀ (resAS_comp : (∀ {k : Type u} [inst_210 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_211 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} {V : NS ι} (h1 : S ≤ T) (h2 : T ≤ V) (x : AS sX U V), resAS sX U h1 (resAS sX U h2 x) = resAS sX U (h1.trans h2) x)),
    ∀ (nGen : (∀ {k : Type u} [inst_226 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_227 : DecidableEq ι] (U : ι → X.Opens) [inst_228 : IsSeparated sX] [inst_229 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), ℕ)),
    ∀ (ggX : (∀ {k : Type u} [inst_230 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_231 : DecidableEq ι] (U : ι → X.Opens) [inst_232 : IsSeparated sX] [inst_233 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Fin (nGen sX U hU S) → AS sX U S)),
    let genX : (∀ {k : Type u} [inst_238 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_239 : DecidableEq ι] (U : ι → X.Opens) [inst_240 : IsSeparated sX] [inst_241 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Var (fun T => Fin (nGen sX U hU T)) S → AS sX U S) :=
        (fun {k : Type u} [inst_238 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_239 : DecidableEq ι] (U : ι → X.Opens) [inst_240 : IsSeparated sX] [inst_241 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) =>   gen (AS sX U) (fun h => resAS sX U h) (fun T => Fin (nGen sX U hU T)) (ggX sX U hU) S);
    let mX : (∀ {k : Type u} [inst_246 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_247 : DecidableEq ι] (U : ι → X.Opens) [inst_248 : IsSeparated sX] [inst_249 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), NS ι → Type) :=
        (fun {k : Type u} [inst_246 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_247 : DecidableEq ι] (U : ι → X.Opens) [inst_248 : IsSeparated sX] [inst_249 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => fun T => Fin (nGen sX U hU T));
    ∀ (anonInst7 : (∀ {k : Type u} [inst_250 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_251 : DecidableEq ι] (U : ι → X.Opens) [inst_252 : IsSeparated sX] [inst_253 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Finite (Var (mX sX U hU) S))),
    ∀ (coeffSet : (∀ {k : Type u} [inst_263 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_264 : DecidableEq ι] (U : ι → X.Opens) [inst_265 : IsSeparated sX] [inst_266 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Set k)),
    ∀ (anonInst8 : (∀ {k : Type u} [inst_277 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_278 : DecidableEq ι] [inst_279 : Fintype ι] (U : ι → X.Opens) [inst_280 : IsSeparated sX] [inst_281 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Small.{0} (coeffSet sX U hU))),
    ∀ (k0s : (∀ {k : Type u} [inst_282 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_283 : DecidableEq ι] [inst_284 : Fintype ι] (U : ι → X.Opens) [inst_285 : IsSeparated sX] [inst_286 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_287 : PerfectField k], Subfield k)),
    ∀ (small_k0s : (∀ {k : Type u} [inst_294 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_295 : DecidableEq ι] [inst_296 : Fintype ι] (U : ι → X.Opens) [inst_297 : IsSeparated sX] [inst_298 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_299 : PerfectField k], Small.{0} (k0s sX U hU))),
    ∀ (perfectField_k0s : (∀ {k : Type u} [inst_300 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_301 : DecidableEq ι] [inst_302 : Fintype ι] (U : ι → X.Opens) [inst_303 : IsSeparated sX] [inst_304 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_305 : PerfectField k], PerfectField (k0s sX U hU))),
    let MX : (∀ {k : Type u} [inst_312 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_313 : DecidableEq ι] [inst_314 : Fintype ι] (U : ι → X.Opens) [inst_315 : IsSeparated sX] [inst_316 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_317 : PerfectField k] (S : NS ι), Type u) :=
        (fun {k : Type u} [inst_312 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_313 : DecidableEq ι] [inst_314 : Fintype ι] (U : ι → X.Opens) [inst_315 : IsSeparated sX] [inst_316 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) [inst_317 : PerfectField k] (S : NS ι) => model (k0 := k0s sX U hU) (genX sX U hU S));
    ∀ (mmX : (∀ {k : Type u} [inst_324 : Field k] [inst_325 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_326 : DecidableEq ι] [inst_327 : Fintype ι] (U : ι → X.Opens) [inst_328 : IsSeparated sX] [inst_329 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), MX sX U hU T →ₐ[k0s sX U hU] MX sX U hU S)),
    ∀ (mmX_id : (∀ {k : Type u} [inst_330 : Field k] [inst_331 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_332 : DecidableEq ι] [inst_333 : Fintype ι] (U : ι → X.Opens) [inst_334 : IsSeparated sX] [inst_335 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) (x : MX sX U hU S), mmX sX U hU (le_refl S) x = x)),
    ∀ (mmX_comp : (∀ {k : Type u} [inst_336 : Field k] [inst_337 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_338 : DecidableEq ι] [inst_339 : Fintype ι] (U : ι → X.Opens) [inst_340 : IsSeparated sX] [inst_341 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} {V : NS ι} (h1 : S ≤ T) (h2 : T ≤ V) (x : MX sX U hU V), mmX sX U hU h1 (mmX sX U hU h2 x) = mmX sX U hU (h1.trans h2) x)),
    ∀ (deltaX : (∀ {k : Type u} [inst_342 : Field k] [inst_343 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_344 : DecidableEq ι] [inst_345 : Fintype ι] (U : ι → X.Opens) [inst_346 : IsSeparated sX] [inst_347 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), MX sX U hU S →+* AS sX U S)),
    ∀ (isPullback_X : (∀ {k : Type u} [inst_366 : Field k] [inst_367 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_368 : DecidableEq ι] [inst_369 : Fintype ι] (U : ι → X.Opens) [inst_370 : IsSeparated sX] [inst_371 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsPullback (Spec.map (CommRingCat.ofHom (deltaX sX U hU S)))
          (Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S))))
          (Spec.map (CommRingCat.ofHom (algebraMap (k0s sX U hU) (MX sX U hU S))))
          (Spec.map (CommRingCat.ofHom (algebraMap (k0s sX U hU) k))))),
    ∀ (SpecMap_res_gamma : (∀ {k : Type u} [inst_372 : Field k] [inst_373 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_374 : DecidableEq ι] [inst_375 : Fintype ι] (U : ι → X.Opens) [inst_376 : IsSeparated sX] [inst_377 : LocallyOfFiniteType sX] {S : NS ι} {T : NS ι} (h : S ≤ T), (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U T)))) =
          Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S))))),
    ∀ (isPullback_X_trans : (∀ {k : Type u} [inst_390 : Field k] [inst_391 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_392 : DecidableEq ι] [inst_393 : Fintype ι] (U : ι → X.Opens) [inst_394 : IsSeparated sX] [inst_395 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), IsPullback (Spec.map (CommRingCat.ofHom (deltaX sX U hU S)))
          (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom))
          (Spec.map (CommRingCat.ofHom (mmX sX U hU h).toRingHom))
          (Spec.map (CommRingCat.ofHom (deltaX sX U hU T))))),
    ∀ (fromSpecX : (∀ {k : Type u} [inst_396 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_397 : DecidableEq ι] (U : ι → X.Opens) [inst_398 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Spec (CommRingCat.of (AS sX U S)) ⟶ X)),
    ∀ (fromSpecX_eq : (∀ {k : Type u} [inst_399 : Field k] [inst_400 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_401 : DecidableEq ι] [inst_402 : Fintype ι] (U : ι → X.Opens) [inst_403 : IsSeparated sX] [inst_404 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), fromSpecX sX U hU S = (isAffineOpen_interOf sX U hU S).fromSpec)),
    ∀ (SpecMap_res_fromSpecX : (∀ {k : Type u} [inst_405 : Field k] [inst_406 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_407 : DecidableEq ι] [inst_408 : Fintype ι] (U : ι → X.Opens) [inst_409 : IsSeparated sX] [inst_410 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom) ≫ fromSpecX sX U hU T) =
          fromSpecX sX U hU S)),
    ∀ (range_fromSpecX : (∀ {k : Type u} [inst_411 : Field k] [inst_412 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_413 : DecidableEq ι] [inst_414 : Fintype ι] (U : ι → X.Opens) [inst_415 : IsSeparated sX] [inst_416 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Set.range (fromSpecX sX U hU S) = (interOf U S : Set X))),
    ∀ (fromSpecX_sX : (∀ {k : Type u} [inst_417 : Field k] [inst_418 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_419 : DecidableEq ι] [inst_420 : Fintype ι] (U : ι → X.Opens) [inst_421 : IsSeparated sX] [inst_422 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (fromSpecX sX U hU S ≫ sX) = Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S))))),
    ∀ (anonInst9 : (∀ {k : Type u} [inst_423 : Field k] [inst_424 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_425 : DecidableEq ι] [inst_426 : Fintype ι] (U : ι → X.Opens) [inst_427 : IsSeparated sX] [inst_428 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsOpenImmersion (fromSpecX sX U hU S))),
    ∀ (isOpenImmersion_SpecRes : (∀ {k : Type u} [inst_429 : Field k] [inst_430 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_431 : DecidableEq ι] [inst_432 : Fintype ι] (U : ι → X.Opens) [inst_433 : IsSeparated sX] [inst_434 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), IsOpenImmersion (Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom)))),
    let K0 : (∀ {k : Type u} [inst_435 : Field k] [inst_436 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_437 : DecidableEq ι] [inst_438 : Fintype ι] (U : ι → X.Opens) [inst_439 : IsSeparated sX] [inst_440 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Type) :=
        (fun {k : Type u} [inst_435 : Field k] [inst_436 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_437 : DecidableEq ι] [inst_438 : Fintype ι] (U : ι → X.Opens) [inst_439 : IsSeparated sX] [inst_440 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => Shrink.{0} (k0s sX U hU));
    ∀ (anonInst10 : (∀ {k : Type u} [inst_447 : Field k] [inst_448 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_449 : DecidableEq ι] [inst_450 : Fintype ι] (U : ι → X.Opens) [inst_451 : IsSeparated sX] [inst_452 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), PerfectField (K0 sX U hU))),
    let M0 : (∀ {k : Type u} [inst_453 : Field k] [inst_454 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_455 : DecidableEq ι] [inst_456 : Fintype ι] (U : ι → X.Opens) [inst_457 : IsSeparated sX] [inst_458 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Type) :=
        (fun {k : Type u} [inst_453 : Field k] [inst_454 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_455 : DecidableEq ι] [inst_456 : Fintype ι] (U : ι → X.Opens) [inst_457 : IsSeparated sX] [inst_458 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) => Shrink.{0} (MX sX U hU S));
    ∀ (F0 : (∀ {k : Type u} [inst_495 : Field k] [inst_496 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_497 : DecidableEq ι] [inst_498 : Fintype ι] (U : ι → X.Opens) [inst_499 : IsSeparated sX] [inst_500 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), NS ι ⥤ Scheme.{0})),
    let base0 : (∀ {k : Type u} [inst_501 : Field k] [inst_502 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_503 : DecidableEq ι] [inst_504 : Fintype ι] (U : ι → X.Opens) [inst_505 : IsSeparated sX] [inst_506 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Scheme.{0}) :=
        (fun {k : Type u} [inst_501 : Field k] [inst_502 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_503 : DecidableEq ι] [inst_504 : Fintype ι] (U : ι → X.Opens) [inst_505 : IsSeparated sX] [inst_506 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => Spec (CommRingCat.of (K0 sX U hU)));
    ∀ (s0 : (∀ {k : Type u} [inst_507 : Field k] [inst_508 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_509 : DecidableEq ι] [inst_510 : Fintype ι] (U : ι → X.Opens) [inst_511 : IsSeparated sX] [inst_512 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (F0 sX U hU).obj S ⟶ base0 sX U hU)),
    ∀ (F0_map_s0 : (∀ {k : Type u} [inst_513 : Field k] [inst_514 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_515 : DecidableEq ι] [inst_516 : Fintype ι] (U : ι → X.Opens) [inst_517 : IsSeparated sX] [inst_518 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (f : S ⟶ T), ((F0 sX U hU).map f ≫ s0 sX U hU T) = s0 sX U hU S)),
    let c0 : (∀ {k : Type u} [inst_519 : Field k] [inst_520 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_521 : DecidableEq ι] [inst_522 : Fintype ι] (U : ι → X.Opens) [inst_523 : IsSeparated sX] [inst_524 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Cocone (F0 sX U hU)) :=
        (fun {k : Type u} [inst_519 : Field k] [inst_520 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_521 : DecidableEq ι] [inst_522 : Fintype ι] (U : ι → X.Opens) [inst_523 : IsSeparated sX] [inst_524 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => {
            pt := base0 sX U hU
            ι := { app S := s0 sX U hU S
                   naturality S T f := by simp [F0_map_s0] } });
    ∀ (EM : (∀ {k : Type u} [inst_537 : Field k] [inst_538 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_539 : DecidableEq ι] [inst_540 : Fintype ι] (U : ι → X.Opens) [inst_541 : IsSeparated sX] [inst_542 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), schemeLift ((F0 sX U hU).obj S) ≅ Spec (CommRingCat.of (MX sX U hU S)))),
    ∀ (EK : (∀ {k : Type u} [inst_543 : Field k] [inst_544 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_545 : DecidableEq ι] [inst_546 : Fintype ι] (U : ι → X.Opens) [inst_547 : IsSeparated sX] [inst_548 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), schemeLift (base0 sX U hU) ≅ Spec (CommRingCat.of (k0s sX U hU)))),
    ∀ (EM_nat : (∀ {k : Type u} [inst_549 : Field k] [inst_550 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_551 : DecidableEq ι] [inst_552 : Fintype ι] (U : ι → X.Opens) [inst_553 : IsSeparated sX] [inst_554 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (f : S ⟶ T), (schemeHomLift ((F0 sX U hU).map f) ≫ (EM sX U hU T).hom) =
          (EM sX U hU S).hom ≫ Spec.map (CommRingCat.ofHom (mmX sX U hU (leOfHom f)).toRingHom))),
    ∀ (EK_nat : (∀ {k : Type u} [inst_555 : Field k] [inst_556 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_557 : DecidableEq ι] [inst_558 : Fintype ι] (U : ι → X.Opens) [inst_559 : IsSeparated sX] [inst_560 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (schemeHomLift (s0 sX U hU S) ≫ (EK sX U hU).hom) =
          (EM sX U hU S).hom ≫
            Spec.map (CommRingCat.ofHom (algebraMap (k0s sX U hU) (MX sX U hU S))))),
    ∀ (jS : (∀ {k : Type u} [inst_561 : Field k] [inst_562 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_563 : DecidableEq ι] [inst_564 : Fintype ι] (U : ι → X.Opens) [inst_565 : IsSeparated sX] [inst_566 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Spec (CommRingCat.of (AS sX U S)) ⟶ schemeLift ((F0 sX U hU).obj S))),
    ∀ (tK : (∀ {k : Type u} [inst_567 : Field k] [inst_568 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_569 : DecidableEq ι] [inst_570 : Fintype ι] (U : ι → X.Opens) [inst_571 : IsSeparated sX] [inst_572 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Spec (.of k) ⟶ schemeLift (base0 sX U hU))),
    ∀ (isPullback_lift : (∀ {k : Type u} [inst_579 : Field k] [inst_580 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_581 : DecidableEq ι] [inst_582 : Fintype ι] (U : ι → X.Opens) [inst_583 : IsSeparated sX] [inst_584 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsPullback (jS sX U hU S) (Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S))))
          (schemeHomLift (s0 sX U hU S)) (tK sX U hU))),
    ∀ (anonInst11 : (∀ {k : Type u} [inst_591 : Field k] [inst_592 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_593 : DecidableEq ι] [inst_594 : Fintype ι] (U : ι → X.Opens) [inst_595 : IsSeparated sX] [inst_596 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Flat (tK sX U hU))),
    ∀ (anonInst12 : (∀ {k : Type u} [inst_597 : Field k] [inst_598 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_599 : DecidableEq ι] [inst_600 : Fintype ι] (U : ι → X.Opens) [inst_601 : IsSeparated sX] [inst_602 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Surjective (tK sX U hU))),
    ∀ (anonInst13 : (∀ {k : Type u} [inst_603 : Field k] [inst_604 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_605 : DecidableEq ι] [inst_606 : Fintype ι] (U : ι → X.Opens) [inst_607 : IsSeparated sX] [inst_608 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), QuasiCompact (tK sX U hU))),
    ∀ (anonInst14 : (∀ {k : Type u} [inst_609 : Field k] [inst_610 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_611 : DecidableEq ι] [inst_612 : Fintype ι] (U : ι → X.Opens) [inst_613 : IsSeparated sX] [inst_614 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Surjective (jS sX U hU S))),
    ∀ (anonInst15 : (∀ {k : Type u} [inst_615 : Field k] [inst_616 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_617 : DecidableEq ι] [inst_618 : Fintype ι] (U : ι → X.Opens) [inst_619 : IsSeparated sX] [inst_620 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Flat (jS sX U hU S))),
    ∀ (anonInst16 : (∀ {k : Type u} [inst_621 : Field k] [inst_622 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_623 : DecidableEq ι] [inst_624 : Fintype ι] (U : ι → X.Opens) [inst_625 : IsSeparated sX] [inst_626 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), QuasiCompact (jS sX U hU S))),
    ∀ (isOpenImmersion_F0_map : (∀ {k : Type u} [inst_627 : Field k] [inst_628 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_629 : DecidableEq ι] [inst_630 : Fintype ι] (U : ι → X.Opens) [inst_631 : IsSeparated sX] [inst_632 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (f : S ⟶ T), IsOpenImmersion ((F0 sX U hU).map f))),
    let sr : (∀ {k : Type u} [inst_633 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_634 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} (h : S ≤ T), Spec (CommRingCat.of (AS sX U S)) ⟶ Spec (CommRingCat.of (AS sX U T))) :=
        (fun {k : Type u} [inst_633 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_634 : DecidableEq ι] (U : ι → X.Opens) {S : NS ι} {T : NS ι} (h : S ≤ T) =>   Spec.map (CommRingCat.ofHom (resAS sX U h).toRingHom));
    ∀ (isLocallyDirected_F0 : (∀ {k : Type u} [inst_647 : Field k] [inst_648 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_649 : DecidableEq ι] [inst_650 : Fintype ι] (U : ι → X.Opens) [inst_651 : IsSeparated sX] [inst_652 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), (F0 sX U hU ⋙ Scheme.forget).IsLocallyDirected)),
    let X0 : (∀ {k : Type u} [inst_653 : Field k] [inst_654 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_655 : DecidableEq ι] [inst_656 : Fintype ι] (U : ι → X.Opens) [inst_657 : IsSeparated sX] [inst_658 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Scheme.{0}) :=
        (fun {k : Type u} [inst_653 : Field k] [inst_654 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_655 : DecidableEq ι] [inst_656 : Fintype ι] (U : ι → X.Opens) [inst_657 : IsSeparated sX] [inst_658 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => colimit (F0 sX U hU));
    ∀ (sX0 : (∀ {k : Type u} [inst_659 : Field k] [inst_660 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_661 : DecidableEq ι] [inst_662 : Fintype ι] (U : ι → X.Opens) [inst_663 : IsSeparated sX] [inst_664 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), X0 sX U hU ⟶ base0 sX U hU)),
    let PX : (∀ {k : Type u} [inst_671 : Field k] [inst_672 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_673 : DecidableEq ι] [inst_674 : Fintype ι] (U : ι → X.Opens) [inst_675 : IsSeparated sX] [inst_676 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Scheme.{u}) :=
        (fun {k : Type u} [inst_671 : Field k] [inst_672 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_673 : DecidableEq ι] [inst_674 : Fintype ι] (U : ι → X.Opens) [inst_675 : IsSeparated sX] [inst_676 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => pullback (schemeHomLift (sX0 sX U hU)) (tK sX U hU));
    ∀ (lift_ι_sX0 : (∀ {k : Type u} [inst_677 : Field k] [inst_678 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_679 : DecidableEq ι] [inst_680 : Fintype ι] (U : ι → X.Opens) [inst_681 : IsSeparated sX] [inst_682 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (schemeHomLift (colimit.ι (F0 sX U hU) S) ≫ schemeHomLift (sX0 sX U hU)) =
          schemeHomLift (s0 sX U hU S))),
    let pieceP : (∀ {k : Type u} [inst_683 : Field k] [inst_684 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_685 : DecidableEq ι] [inst_686 : Fintype ι] (U : ι → X.Opens) [inst_687 : IsSeparated sX] [inst_688 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), Spec (CommRingCat.of (AS sX U S)) ⟶ PX sX U hU) :=
        (fun {k : Type u} [inst_683 : Field k] [inst_684 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_685 : DecidableEq ι] [inst_686 : Fintype ι] (U : ι → X.Opens) [inst_687 : IsSeparated sX] [inst_688 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) =>   pullback.lift (jS sX U hU S ≫ schemeHomLift (colimit.ι (F0 sX U hU) S))
              (Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S)))) (by
                rw [Category.assoc, lift_ι_sX0]
                exact (isPullback_lift sX U hU S).w));
    ∀ (anonInst17 : (∀ {k : Type u} [inst_701 : Field k] [inst_702 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_703 : DecidableEq ι] [inst_704 : Fintype ι] (U : ι → X.Opens) [inst_705 : IsSeparated sX] [inst_706 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsOpenImmersion (pieceP sX U hU S))),
    ∀ (sr_pieceP : (∀ {k : Type u} [inst_707 : Field k] [inst_708 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_709 : DecidableEq ι] [inst_710 : Fintype ι] (U : ι → X.Opens) [inst_711 : IsSeparated sX] [inst_712 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (h : S ≤ T), (sr sX U h ≫ pieceP sX U hU T) = pieceP sX U hU S)),
    let isoA : (∀ {k : Type u} [inst_713 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_714 : DecidableEq ι] (U : ι → X.Opens) [inst_715 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (interOf U S).toScheme ≅ Spec (CommRingCat.of (AS sX U S))) :=
        (fun {k : Type u} [inst_713 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_714 : DecidableEq ι] (U : ι → X.Opens) [inst_715 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) =>   (isAffineOpen_interOf sX U hU S).isoSpec);
    ∀ (isoA_inv_ι : (∀ {k : Type u} [inst_716 : Field k] [inst_717 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_718 : DecidableEq ι] [inst_719 : Fintype ι] (U : ι → X.Opens) [inst_720 : IsSeparated sX] [inst_721 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), ((isoA sX U hU S).inv ≫ (interOf U S).ι) = fromSpecX sX U hU S)),
    let isoX : (∀ {k : Type u} [inst_722 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_723 : DecidableEq ι] (U : ι → X.Opens) [inst_724 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), (interDiagram U).obj S ≅ Spec (CommRingCat.of (AS sX U S))) :=
        (fun {k : Type u} [inst_722 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_723 : DecidableEq ι] (U : ι → X.Opens) [inst_724 : IsSeparated sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι) =>   isoA sX U hU S);
    ∀ (interDiagram_map_iso : (∀ {k : Type u} [inst_725 : Field k] [inst_726 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_727 : DecidableEq ι] [inst_728 : Fintype ι] (U : ι → X.Opens) [inst_729 : IsSeparated sX] [inst_730 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) {S : NS ι} {T : NS ι} (f : S ⟶ T), (interDiagram U).map f = (isoX sX U hU S).hom ≫ sr sX U (leOfHom f) ≫ (isoX sX U hU T).inv)),
    let coconeP : (∀ {k : Type u} [inst_731 : Field k] [inst_732 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_733 : DecidableEq ι] [inst_734 : Fintype ι] (U : ι → X.Opens) [inst_735 : IsSeparated sX] [inst_736 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Cocone (interDiagram U)) :=
        (fun {k : Type u} [inst_731 : Field k] [inst_732 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_733 : DecidableEq ι] [inst_734 : Fintype ι] (U : ι → X.Opens) [inst_735 : IsSeparated sX] [inst_736 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) => {
            pt := PX sX U hU
            ι := { app S := (isoX sX U hU S).hom ≫ pieceP sX U hU S
                   naturality S T f := by
                     simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
                     rw [interDiagram_map_iso sX U hU f, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
                       sr_pieceP] } });
    ∀ (anonInst18 : (∀ {k : Type u} [inst_737 : Field k] [inst_738 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_739 : DecidableEq ι] [inst_740 : Fintype ι] (U : ι → X.Opens) [inst_741 : IsSeparated sX] [inst_742 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (S : NS ι), IsOpenImmersion ((coconeP sX U hU).ι.app S))),
    ∀ (isIso_coconeP : (∀ {k : Type u} [inst_743 : Field k] [inst_744 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_745 : DecidableEq ι] [inst_746 : Fintype ι] (U : ι → X.Opens) [inst_747 : IsSeparated sX] [inst_748 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), IsIso (colimit.desc (interDiagram U) (coconeP sX U hU)))),
    ∀ (H : ∀ (K : Type) [Field K] [PerfectField K] {Z : Scheme.{0}} (sZ : Z ⟶ Spec (.of K))
          [IsIntegral Z] [LocallyOfFiniteType sZ] [QuasiCompact sZ] [IsSeparated sZ],
          topologicalKrullDim Z ≤ 3 → AlgebraicGeometry.Scheme.HasResolution sZ)
        (k : Type u) [Field k] [PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
        [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX] [IsSeparated sX]
        (hX : topologicalKrullDim X ≤ 3), AlgebraicGeometry.Scheme.HasResolution sX := by
  intro L θ LS LS_nat isIntegral_schemeLift schemeHomLift_isOpenImmersion hasRes_schemeHomLift isOpenImmersion_of_schemeHomLift isSeparated_of_schemeHomLift locallyOfFiniteType_of_schemeHomLift isIntegral_of_schemeLift schemeHomLift_pointsHomeo schemeLiftFunctor schemeLift schemeHomLift pointsHomeo ringLift I0 model Var gen NS interOf interOf_mono interDiagram anonInst1 unionNS unionNS_le_left unionNS_le_right mem_interOf_union anonInst2 interCocone anonInst3 anonInst4 isIso_interCocone isAffineOpen_interOf AS anonInst6 resAS resAS_comp nGen ggX genX mX anonInst7 coeffSet anonInst8 k0s small_k0s perfectField_k0s MX mmX mmX_id mmX_comp deltaX isPullback_X SpecMap_res_gamma isPullback_X_trans fromSpecX fromSpecX_eq SpecMap_res_fromSpecX range_fromSpecX fromSpecX_sX anonInst9 isOpenImmersion_SpecRes K0 anonInst10 M0 F0 base0 s0 F0_map_s0 c0 EM EK EM_nat EK_nat jS tK isPullback_lift anonInst11 anonInst12 anonInst13 anonInst14 anonInst15 anonInst16 isOpenImmersion_F0_map sr isLocallyDirected_F0 X0 sX0 PX lift_ι_sX0 pieceP anonInst17 sr_pieceP isoA isoA_inv_ι isoX interDiagram_map_iso coconeP anonInst18 isIso_coconeP
  open Cardinal TensorProduct MvPolynomial CategoryTheory Limits AlgebraicGeometry OMASpread Opposite in
  letI anonInst5 : ∀ {k : Type u} [inst_197 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι), CommRing (AS sX U S) :=
    fun {k : Type u} [inst_197 : Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} (U : ι → X.Opens) (S : NS ι) => (inferInstance : CommRing Γ(X, interOf U S))

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift OMAFpqc in
  let eXP : ∀ {k : Type u} [inst_749 : Field k] [inst_750 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_751 : DecidableEq ι] [inst_752 : Fintype ι] (U : ι → X.Opens) [inst_753 : IsSeparated sX] [inst_754 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (hcov : ∀ x : X, ∃ i, x ∈ U i), X ≅ PX sX U hU :=
    fun {k : Type u} [inst_749 : Field k] [inst_750 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_751 : DecidableEq ι] [inst_752 : Fintype ι] (U : ι → X.Opens) [inst_753 : IsSeparated sX] [inst_754 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (hcov : ∀ x : X, ∃ i, x ∈ U i) => 
      (@asIso _ _ _ _ (colimit.desc (interDiagram U) (interCocone U)) (isIso_interCocone U hcov)).symm ≪≫
        @asIso _ _ _ _ (colimit.desc (interDiagram U) (coconeP sX U hU)) (isIso_coconeP sX U hU)

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift OMAFpqc in
  have pieceP_snd : ∀ {k : Type u} [inst_755 : Field k] [inst_756 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_757 : DecidableEq ι] [inst_758 : Fintype ι] (U : ι → X.Opens) [inst_759 : IsSeparated sX] [inst_760 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (hcov : ∀ x : X, ∃ i, x ∈ U i) (S : NS ι), (pieceP sX U hU S ≫ pullback.snd _ _) =
      Spec.map (CommRingCat.ofHom (algebraMap k (AS sX U S))) := by
    intro k inst_755 inst_756 X sX ι inst_757 inst_758 U inst_759 inst_760 hU hcov S
    exact pullback.lift_snd _ _ _

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift OMAFpqc in
  have descP_snd : ∀ {k : Type u} [inst_761 : Field k] [inst_762 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_763 : DecidableEq ι] [inst_764 : Fintype ι] (U : ι → X.Opens) [inst_765 : IsSeparated sX] [inst_766 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (hcov : ∀ x : X, ∃ i, x ∈ U i), (colimit.desc (interDiagram U) (coconeP sX U hU) ≫
      (pullback.snd _ _ : PX sX U hU ⟶ _)) = colimit.desc (interDiagram U) (interCocone U) ≫ sX := by
    intro k inst_761 inst_762 X sX ι inst_763 inst_764 U inst_765 inst_766 hU hcov
    apply colimit.hom_ext
    intro S
    erw [colimit.ι_desc_assoc, colimit.ι_desc_assoc]
    change ((isoX sX U hU S).hom ≫ pieceP sX U hU S ≫ pullback.snd _ _) = (interOf U S).ι ≫ sX
    rw [pieceP_snd, ← fromSpecX_sX sX U hU S]
    change ((isoA sX U hU S).hom ≫ fromSpecX sX U hU S ≫ sX) = _
    rw [← isoA_inv_ι, Category.assoc, Iso.hom_inv_id_assoc]
    all_goals exact hcov

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift OMAFpqc in
  have eXP_snd : ∀ {k : Type u} [inst_767 : Field k] [inst_768 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_769 : DecidableEq ι] [inst_770 : Fintype ι] (U : ι → X.Opens) [inst_771 : IsSeparated sX] [inst_772 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (hcov : ∀ x : X, ∃ i, x ∈ U i), ((eXP sX U hU hcov).hom ≫ pullback.snd _ _) = sX := by
    intro k inst_767 inst_768 X sX ι inst_769 inst_770 U inst_771 inst_772 hU hcov
    haveI := isIso_interCocone U hcov
    change ((inv (colimit.desc (interDiagram U) (interCocone U)) ≫
      colimit.desc (interDiagram U) (coconeP sX U hU)) ≫ pullback.snd _ _) = sX
    erw [Category.assoc, descP_snd, IsIso.inv_hom_id_assoc]
    exact hcov

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift OMAFpqc in
  have snd_eq : ∀ {k : Type u} [inst_773 : Field k] [inst_774 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_775 : DecidableEq ι] [inst_776 : Fintype ι] (U : ι → X.Opens) [inst_777 : IsSeparated sX] [inst_778 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (hcov : ∀ x : X, ∃ i, x ∈ U i), pullback.snd (schemeHomLift (sX0 sX U hU)) (tK sX U hU) =
      (eXP sX U hU hcov).inv ≫ sX := by
    intro k inst_773 inst_774 X sX ι inst_775 inst_776 U inst_777 inst_778 hU hcov
    rw [Iso.eq_inv_comp, eXP_snd sX U hU hcov]

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift OMAFpqc in
  haveI anonInst19 : ∀ {k : Type u} [inst_779 : Field k] [inst_780 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_781 : DecidableEq ι] [inst_782 : Fintype ι] (U : ι → X.Opens) [inst_783 : IsSeparated sX] [inst_784 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Surjective (pullback.fst (schemeHomLift (sX0 sX U hU)) (tK sX U hU)) := by
    intro k inst_779 inst_780 X sX ι inst_781 inst_782 U inst_783 inst_784 hU
    exact
      MorphismProperty.of_isPullback (P := @Surjective) (IsPullback.of_hasPullback _ _).flip inferInstance

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift OMAFpqc in
  haveI anonInst20 : ∀ {k : Type u} [inst_785 : Field k] [inst_786 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_787 : DecidableEq ι] [inst_788 : Fintype ι] (U : ι → X.Opens) [inst_789 : IsSeparated sX] [inst_790 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)), Flat (pullback.fst (schemeHomLift (sX0 sX U hU)) (tK sX U hU)) := by
    intro k inst_785 inst_786 X sX ι inst_787 inst_788 U inst_789 inst_790 hU
    exact
      MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback _ _).flip inferInstance

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift OMAFpqc in
  have isSeparated_sX0 : ∀ {k : Type u} [inst_791 : Field k] [inst_792 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_793 : DecidableEq ι] [inst_794 : Fintype ι] (U : ι → X.Opens) [inst_795 : IsSeparated sX] [inst_796 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (hcov : ∀ x : X, ∃ i, x ∈ U i), IsSeparated (sX0 sX U hU) := by
    intro k inst_791 inst_792 X sX ι inst_793 inst_794 U inst_795 inst_796 hU hcov
    haveI : IsSeparated (pullback.snd (schemeHomLift (sX0 sX U hU)) (tK sX U hU)) := by
      have h0 : IsSeparated ((eXP sX U hU hcov).inv ≫ sX) := inferInstance
      rw [← snd_eq sX U hU hcov] at h0
      exact h0
    haveI := isSeparated_of_pullback_snd (schemeHomLift (sX0 sX U hU)) (tK sX U hU)
    exact isSeparated_of_schemeHomLift _

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift OMAFpqc in
  have locallyOfFiniteType_sX0 : ∀ {k : Type u} [inst_797 : Field k] [inst_798 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_799 : DecidableEq ι] [inst_800 : Fintype ι] (U : ι → X.Opens) [inst_801 : IsSeparated sX] [inst_802 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (hcov : ∀ x : X, ∃ i, x ∈ U i), LocallyOfFiniteType (sX0 sX U hU) := by
    intro k inst_797 inst_798 X sX ι inst_799 inst_800 U inst_801 inst_802 hU hcov
    haveI : LocallyOfFiniteType (pullback.snd (schemeHomLift (sX0 sX U hU)) (tK sX U hU)) := by
      have h0 : LocallyOfFiniteType ((eXP sX U hU hcov).inv ≫ sX) := inferInstance
      rw [← snd_eq sX U hU hcov] at h0
      exact h0
    haveI := locallyOfFiniteType_of_pullback_snd (schemeHomLift (sX0 sX U hU)) (tK sX U hU)
    exact locallyOfFiniteType_of_schemeHomLift _

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift OMAFpqc in
  have compactSpace_X0 : ∀ {k : Type u} [inst_803 : Field k] [inst_804 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_805 : DecidableEq ι] [inst_806 : Fintype ι] (U : ι → X.Opens) [inst_807 : IsSeparated sX] [inst_808 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (hcov : ∀ x : X, ∃ i, x ∈ U i) [inst_809 : CompactSpace X], CompactSpace (X0 sX U hU) := by
    intro k inst_803 inst_804 X sX ι inst_805 inst_806 U inst_807 inst_808 hU hcov inst_809
    have hP : CompactSpace (PX sX U hU) :=
      (eXP sX U hU hcov).hom.homeomorph.compactSpace
    have hL : CompactSpace (schemeLift (X0 sX U hU)) := by
      haveI := hP
      exact ⟨(isCompact_univ.image (pullback.fst (schemeHomLift (sX0 sX U hU))
        (tK sX U hU)).continuous).of_isClosed_subset isClosed_univ (fun x _ => by
          obtain ⟨y, hy⟩ := (pullback.fst (schemeHomLift (sX0 sX U hU))
            (tK sX U hU)).surjective x
          exact ⟨y, trivial, hy⟩)⟩
    exact (pointsHomeo (X0 sX U hU)).symm.compactSpace

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift OMAFpqc in
  have quasiCompact_sX0 : ∀ {k : Type u} [inst_810 : Field k] [inst_811 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_812 : DecidableEq ι] [inst_813 : Fintype ι] (U : ι → X.Opens) [inst_814 : IsSeparated sX] [inst_815 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (hcov : ∀ x : X, ∃ i, x ∈ U i) [inst_816 : QuasiCompact sX], QuasiCompact (sX0 sX U hU) := by
    intro k inst_810 inst_811 X sX ι inst_812 inst_813 U inst_814 inst_815 hU hcov inst_816
    haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
    haveI := compactSpace_X0 sX U hU hcov
    exact (quasiCompact_iff_compactSpace _).2 inferInstance

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift OMAFpqc in
  have isIntegral_X0 : ∀ {k : Type u} [inst_817 : Field k] [inst_818 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_819 : DecidableEq ι] [inst_820 : Fintype ι] (U : ι → X.Opens) [inst_821 : IsSeparated sX] [inst_822 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (hcov : ∀ x : X, ∃ i, x ∈ U i) [inst_823 : IsIntegral X], IsIntegral (X0 sX U hU) := by
    intro k inst_817 inst_818 X sX ι inst_819 inst_820 U inst_821 inst_822 hU hcov inst_823
    haveI : IsIntegral (PX sX U hU) := IsIntegral.of_isIso (eXP sX U hU hcov).hom
    haveI := OMADescent.isIntegral_of_flat_surjective
      (pullback.fst (schemeHomLift (sX0 sX U hU)) (tK sX U hU))
    exact isIntegral_of_schemeLift _

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct MvPolynomial OMAULift OMAFpqc in
  have dim_X0_le : ∀ {k : Type u} [inst_824 : Field k] [inst_825 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {ι : Type} [inst_826 : DecidableEq ι] [inst_827 : Fintype ι] (U : ι → X.Opens) [inst_828 : IsSeparated sX] [inst_829 : LocallyOfFiniteType sX] (hU : ∀ i, IsAffineOpen (U i)) (hcov : ∀ x : X, ∃ i, x ∈ U i), topologicalKrullDim (X0 sX U hU) ≤ topologicalKrullDim X := by
    intro k inst_824 inst_825 X sX ι inst_826 inst_827 U inst_828 inst_829 hU hcov
    rw [(pointsHomeo (X0 sX U hU)).isHomeomorph.topologicalKrullDim_eq]
    refine (OMADescent.topologicalKrullDim_le_of_flat_surjective
      (pullback.fst (schemeHomLift (sX0 sX U hU)) (tK sX U hU))).trans (le_of_eq ?_)
    exact ((eXP sX U hU hcov).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq).symm

  try clear_value eXP

  open OMASpread CategoryTheory Limits AlgebraicGeometry Opposite OMAULift in
  have hasRes_of_type0 : ∀ (H : ∀ (K : Type) [Field K] [PerfectField K] {Z : Scheme.{0}} (sZ : Z ⟶ Spec (.of K))
        [IsIntegral Z] [LocallyOfFiniteType sZ] [QuasiCompact sZ] [IsSeparated sZ],
        topologicalKrullDim Z ≤ 3 → AlgebraicGeometry.Scheme.HasResolution sZ) (k : Type u) [inst_830 : Field k] [inst_831 : PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [inst_832 : IsIntegral X] [inst_833 : LocallyOfFiniteType sX] [inst_834 : QuasiCompact sX] [inst_835 : IsSeparated sX] (hX : topologicalKrullDim X ≤ 3), AlgebraicGeometry.Scheme.HasResolution sX := by
    intro H k inst_830 inst_831 X sX inst_832 inst_833 inst_834 inst_835 hX
    haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
    obtain ⟨n, U, hU, hcov⟩ := exists_fin_affine_cover X
    haveI := isSeparated_sX0 sX U hU hcov
    haveI := locallyOfFiniteType_sX0 sX U hU hcov
    haveI := quasiCompact_sX0 sX U hU hcov
    haveI := isIntegral_X0 sX U hU hcov
    have h0 : AlgebraicGeometry.Scheme.HasResolution (sX0 sX U hU) :=
      H (K0 sX U hU) (sX0 sX U hU) ((dim_X0_le sX U hU hcov).trans hX)
    have h1 : AlgebraicGeometry.Scheme.HasResolution (schemeHomLift (sX0 sX U hU)) :=
      hasRes_schemeHomLift (sX0 sX U hU) h0
    haveI : IsIntegral (PX sX U hU) := IsIntegral.of_isIso (eXP sX U hU hcov).hom
    have h2 := OMADescent.hasRes_pullback (schemeHomLift (sX0 sX U hU)) (tK sX U hU) h1
    have h3 := hasRes_iso_comp (eXP sX U hU hcov) _ h2
    rwa [eXP_snd sX U hU hcov] at h3

  exact hasRes_of_type0

theorem spread_main : ∀ (H : ∀ (K : Type) [Field K] [PerfectField K] {Z : Scheme.{0}} (sZ : Z ⟶ Spec (.of K))
      [IsIntegral Z] [LocallyOfFiniteType sZ] [QuasiCompact sZ] [IsSeparated sZ],
      topologicalKrullDim Z ≤ 3 → AlgebraicGeometry.Scheme.HasResolution sZ)
    (k : Type u) [Field k] [PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX] [IsSeparated sX]
    (hX : topologicalKrullDim X ≤ 3), AlgebraicGeometry.Scheme.HasResolution sX := by
  obtain ⟨L, θ, LS, LS_nat, isIntegral_schemeLift, schemeHomLift_isOpenImmersion, hasRes_schemeHomLift, isOpenImmersion_of_schemeHomLift, isSeparated_of_schemeHomLift, locallyOfFiniteType_of_schemeHomLift, isIntegral_of_schemeLift, schemeHomLift_pointsHomeo⟩ := blockA.{u}
  obtain ⟨I0, gen, interOf, interOf_mono, anonInst1, unionNS, unionNS_le_left, unionNS_le_right, mem_interOf_union, anonInst2, anonInst3, anonInst4, isIso_interCocone, isAffineOpen_interOf, anonInst6, resAS, resAS_comp, nGen, ggX, anonInst7, coeffSet, anonInst8, k0s, small_k0s, perfectField_k0s, mmX, mmX_id, mmX_comp, deltaX, isPullback_X, SpecMap_res_gamma, isPullback_X_trans, fromSpecX, fromSpecX_eq, SpecMap_res_fromSpecX, range_fromSpecX, fromSpecX_sX, anonInst9, isOpenImmersion_SpecRes, -⟩ := blockB1 L θ LS LS_nat isIntegral_schemeLift schemeHomLift_isOpenImmersion hasRes_schemeHomLift isOpenImmersion_of_schemeHomLift isSeparated_of_schemeHomLift locallyOfFiniteType_of_schemeHomLift isIntegral_of_schemeLift schemeHomLift_pointsHomeo
  obtain ⟨anonInst10, F0, s0, F0_map_s0, EM, EK, EM_nat, EK_nat, -⟩ := blockB2 L θ LS LS_nat isIntegral_schemeLift schemeHomLift_isOpenImmersion hasRes_schemeHomLift isOpenImmersion_of_schemeHomLift isSeparated_of_schemeHomLift locallyOfFiniteType_of_schemeHomLift isIntegral_of_schemeLift schemeHomLift_pointsHomeo I0 gen interOf interOf_mono anonInst1 unionNS unionNS_le_left unionNS_le_right mem_interOf_union anonInst2 anonInst3 anonInst4 isIso_interCocone isAffineOpen_interOf anonInst6 resAS resAS_comp nGen ggX anonInst7 coeffSet anonInst8 k0s small_k0s perfectField_k0s mmX mmX_id mmX_comp deltaX isPullback_X SpecMap_res_gamma isPullback_X_trans fromSpecX fromSpecX_eq SpecMap_res_fromSpecX range_fromSpecX fromSpecX_sX anonInst9 isOpenImmersion_SpecRes
  obtain ⟨jS, tK, isPullback_lift, anonInst11, anonInst12, anonInst13, anonInst14, anonInst15, anonInst16, isOpenImmersion_F0_map, isLocallyDirected_F0, sX0, lift_ι_sX0, anonInst17, sr_pieceP, isoA_inv_ι, interDiagram_map_iso, anonInst18, isIso_coconeP, -⟩ := blockB3 L θ LS LS_nat isIntegral_schemeLift schemeHomLift_isOpenImmersion hasRes_schemeHomLift isOpenImmersion_of_schemeHomLift isSeparated_of_schemeHomLift locallyOfFiniteType_of_schemeHomLift isIntegral_of_schemeLift schemeHomLift_pointsHomeo I0 gen interOf interOf_mono anonInst1 unionNS unionNS_le_left unionNS_le_right mem_interOf_union anonInst2 anonInst3 anonInst4 isIso_interCocone isAffineOpen_interOf anonInst6 resAS resAS_comp nGen ggX anonInst7 coeffSet anonInst8 k0s small_k0s perfectField_k0s mmX mmX_id mmX_comp deltaX isPullback_X SpecMap_res_gamma isPullback_X_trans fromSpecX fromSpecX_eq SpecMap_res_fromSpecX range_fromSpecX fromSpecX_sX anonInst9 isOpenImmersion_SpecRes anonInst10 F0 s0 F0_map_s0 EM EK EM_nat EK_nat
  exact blockB4 L θ LS LS_nat isIntegral_schemeLift schemeHomLift_isOpenImmersion hasRes_schemeHomLift isOpenImmersion_of_schemeHomLift isSeparated_of_schemeHomLift locallyOfFiniteType_of_schemeHomLift isIntegral_of_schemeLift schemeHomLift_pointsHomeo I0 gen interOf interOf_mono anonInst1 unionNS unionNS_le_left unionNS_le_right mem_interOf_union anonInst2 anonInst3 anonInst4 isIso_interCocone isAffineOpen_interOf anonInst6 resAS resAS_comp nGen ggX anonInst7 coeffSet anonInst8 k0s small_k0s perfectField_k0s mmX mmX_id mmX_comp deltaX isPullback_X SpecMap_res_gamma isPullback_X_trans fromSpecX fromSpecX_eq SpecMap_res_fromSpecX range_fromSpecX fromSpecX_sX anonInst9 isOpenImmersion_SpecRes anonInst10 F0 s0 F0_map_s0 EM EK EM_nat EK_nat jS tK isPullback_lift anonInst11 anonInst12 anonInst13 anonInst14 anonInst15 anonInst16 isOpenImmersion_F0_map isLocallyDirected_F0 sX0 lift_ι_sX0 anonInst17 sr_pieceP isoA_inv_ι interDiagram_map_iso anonInst18 isIso_coconeP

end OMABlock

namespace OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1

open AlgebraicGeometry CategoryTheory

/-- Dimension at most zero, for schemes in the smallest universe. -/
def H1 : Prop := ∀ (k : Type) [Field k] [PerfectField k] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsSeparated sX], topologicalKrullDim X ≤ 0 → Scheme.HasResolution sX

/-- Curves: dimension exactly one, for schemes in the smallest universe. -/
def H2 : Prop := ∀ (k : Type) [Field k] [PerfectField k] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsSeparated sX], topologicalKrullDim X = 1 → Scheme.HasResolution sX

/-- Surfaces: dimension exactly two (Lipman 1978), for schemes in the smallest universe. -/
def H3 : Prop := ∀ (k : Type) [Field k] [PerfectField k] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsSeparated sX], topologicalKrullDim X = 2 → Scheme.HasResolution sX

/-- Threefolds: dimension exactly three (Cossart-Piltant), for schemes in the smallest universe. -/
def H4 : Prop := ∀ (k : Type) [Field k] [PerfectField k] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsSeparated sX], topologicalKrullDim X = 3 → Scheme.HasResolution sX

theorem dim_cases (a : WithBot ℕ∞) (h : a ≤ 3) : a ≤ 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  induction a using WithBot.recBotCoe with
  | bot => exact Or.inl bot_le
  | coe n =>
    induction n using ENat.recTopCoe with
    | top => exact absurd h (by decide)
    | coe m =>
      have hm : m ≤ 3 := by
        have : ((m : ℕ∞) : WithBot ℕ∞) ≤ ((3 : ℕ∞) : WithBot ℕ∞) := h
        exact_mod_cast WithBot.coe_le_coe.mp this
      interval_cases m
      · exact Or.inl le_rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))

theorem main : H1 → H2 → H3 → H4 → type_of% @AlgebraicGeometry.resolution_of_singularities_of_topologicalKrullDim_le_three := by
  intro h1 h2 h3 h4 k _ _ X sX _ _ _ _ hX
  refine OMABlock.spread_main (fun K _ _ Z sZ _ _ _ _ hZ => ?_) k sX hX
  rcases dim_cases _ hZ with h | h | h | h
  · exact h1 K sZ h
  · exact h2 K sZ h
  · exact h3 K sZ h
  · exact h4 K sZ h

end OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1
