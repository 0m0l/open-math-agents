import OMAStatements.S_mo_392872

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Algebra IsLocalRing OMA.S_mo_392872

namespace OMA.P_mo_392872


noncomputable def constDesc {C : Type*} [Category C] {J : GrothendieckTopology C}
    (p : J.Point.{0}) {A : Type} [Ring A] (M : ModuleCat A) :
    p.presheafFiber.obj ((Functor.const Cᵒᵖ).obj M) ⟶ M :=
  p.presheafFiberDesc (fun _ _ => 𝟙 M)

lemma constDesc_iso {C : Type*} [Category C] {J : GrothendieckTopology C}
    (p : J.Point.{0}) {A : Type} [Ring A] (M : ModuleCat A) :
    IsIso (constDesc p M) := by
  let := IsFiltered.isConnected (C := p.fiber.Elementsᵒᵖ)
  exact (IsColimit.coconePointUniqueUpToIso
    (p.isColimitPresheafFiberCocone ((Functor.const Cᵒᵖ).obj M))
    (isColimitConstCocone _ M)).isIso_hom

lemma comparison_leg {C : Type*} [Category C] {J : GrothendieckTopology C}
    {p q : J.Point.{0}} (s : q ⟶ p) {A : Type} [Ring A]
    (P : Cᵒᵖ ⥤ ModuleCat A) (U : C) (u : p.fiber.obj U) :
    p.toPresheafFiber U u P ≫ s.presheafFiber.app P =
      q.toPresheafFiber U (s.hom.app U u) P := by
  let lift (V : C) (v : p.fiber.obj V) := q.toPresheafFiber V (s.hom.app V v) P
  have hl {V W : C} (f : V ⟶ W) (v : p.fiber.obj V) :
      P.map f.op ≫ lift V v = lift W (p.fiber.map f v) := by
    dsimp only [lift]
    rw [q.toPresheafFiber_w, NatTrans.naturality_apply]
  exact p.toPresheafFiber_presheafFiberDesc lift (fun _ _ f v => hl f v) U u

lemma identityULA (X : Scheme) : IdentityULA X := by
  intro Y g K _ _ x n hn hu L _ _ t s
  let p := Scheme.pointSmallEtale x
  let q := Scheme.pointSmallEtale t
  let M := ModuleCat.of (ZMod n) (ZMod n)
  let P := (Functor.const Y.Etaleᵒᵖ).obj M
  have := constDesc_iso p M
  have := constDesc_iso q M
  have hc : s.presheafFiber.app P ≫ constDesc q M = constDesc p M := by
    apply p.presheafFiber_hom_ext
    intro U u
    rw [← Category.assoc, comparison_leg]
    have key (z : GrothendieckTopology.Point.{0} Y.smallEtaleTopology)
        (v : z.fiber.obj U) : z.toPresheafFiber U v P ≫ constDesc z M = 𝟙 M :=
      z.toPresheafFiber_presheafFiberDesc (P := P) (fun _ _ => 𝟙 M) (by
        intros
        simp [P]) U v
    rw [key, key]
  have : IsIso (s.presheafFiber.app P) := by
    have : IsIso (s.presheafFiber.app P ≫ constDesc q M) := hc ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (constDesc q M)
  let e := toSheafify Y.smallEtaleTopology P
  have h := s.presheafFiber.naturality e
  change IsIso (s.presheafFiber.app (sheafify Y.smallEtaleTopology P))
  have : IsIso (p.presheafFiber.map e ≫
      s.presheafFiber.app (sheafify Y.smallEtaleTopology P)) := h.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_left (p.presheafFiber.map e) _

open Polynomial in
/-- Étale lifting over a henselian local ring, from the proof of mo-404972. -/
lemma lift_etale {A T k : Type} [CommRing A] [HenselianLocalRing A] [CommRing T]
    [Algebra A T] [Etale A T] [Field k] [Algebra A k]
    (hs : Function.Surjective (algebraMap A k)) (r : T →ₐ[A] k) :
    ∃ s : T →ₐ[A] A, (Algebra.ofId A k).comp s = r := by
  let P := RingHom.ker r.toRingHom
  have hp : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨x, hx, hstd⟩ := IsEtaleAt.exists_isStandardEtale (R := A) P
  have hrx : IsUnit (r x) := isUnit_iff_ne_zero.mpr hx
  let r' : Localization.Away x →ₐ[A] k := IsLocalization.Away.liftAlgHom x hrx
  let D : StandardEtalePresentation A (Localization.Away x) :=
    IsStandardEtale.nonempty_standardEtalePresentation.some
  let t := r'.comp D.equivRing.symm.toAlgHom
  have h := D.P.hasMap_X.map t
  have hl : IsLocalHom (algebraMap A k) := IsLocalHom.of_surjective _ hs
  obtain ⟨a₀, ha₀⟩ := hs (t D.P.X)
  have h0 : D.f.eval a₀ ∈ maximalIdeal A := by
    rw [← IsLocalRing.ker_eq_maximalIdeal (algebraMap A k) hs, RingHom.mem_ker,
      ← eval₂_at_apply, ha₀]
    exact h.1
  have hd : IsUnit (D.f.derivative.eval a₀) := by
    apply IsUnit.of_map (algebraMap A k) _
    rw [← eval₂_at_apply, ha₀]
    exact h.isUnit_derivative_f
  obtain ⟨a, ha, ham⟩ := HenselianLocalRing.is_henselian D.f D.monic_f a₀ h0 hd
  have ha' : algebraMap A k a = t D.P.X := by
    rw [← IsLocalRing.ker_eq_maximalIdeal (algebraMap A k) hs, RingHom.mem_ker,
      map_sub, sub_eq_zero, ha₀] at ham
    exact ham
  have hh : D.P.HasMap a := by
    refine ⟨by simpa [Polynomial.aeval_def] using ha, ?_⟩
    have hg := h.2
    have heq : algebraMap A k (aeval a D.g) = aeval (t D.P.X) D.g := by
      rw [← ha', aeval_algebraMap_apply]
    exact IsUnit.of_map (algebraMap A k) _ (by rw [heq]; exact hg)
  let s' := D.P.lift a hh
  have hr : (Algebra.ofId A k).comp s' = t := by
    apply D.P.hom_ext
    simpa [s'] using ha'
  let s := (s'.comp D.equivRing.toAlgHom).comp (IsScalarTower.toAlgHom A T (Localization.Away x))
  refine ⟨s, ?_⟩
  ext z
  have hz := DFunLike.congr_fun hr (D.equivRing (algebraMap T (Localization.Away x) z))
  simpa [s, t, r', IsLocalization.Away.liftAlgHom_apply] using hz

abbrev R := PowerSeries ℂ
noncomputable abbrev S := Spec (CommRingCat.of R)

noncomputable def r : Spec (CommRingCat.of ℂ) ⟶ S :=
  Spec.map (CommRingCat.ofHom PowerSeries.constantCoeff)

noncomputable def genericMap : R →+* AlgebraicClosure (FractionRing R) :=
  (algebraMap (FractionRing R) _).comp (algebraMap R (FractionRing R))

noncomputable def a : Spec (CommRingCat.of (AlgebraicClosure (FractionRing R))) ⟶ S :=
  Spec.map (CommRingCat.ofHom genericMap)

lemma henselianR : HenselianLocalRing R := by
  have : IsAdicComplete (maximalIdeal R) R := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  let h : HenselianRing R (maximalIdeal R) := inferInstance
  refine ⟨fun f hf z hz hd => h.is_henselian f hf z hz (hd.map _)⟩

lemma r_closed : r (default : Spec (CommRingCat.of ℂ)) = IsLocalRing.closedPoint R := by
  erw [r, Spec.map_apply, PrimeSpectrum.ext_iff, PrimeSpectrum.comap_asIdeal]
  change Ideal.comap PowerSeries.constantCoeff (default : Spec (.of ℂ)).asIdeal =
    maximalIdeal R
  rw [Scheme.default_asIdeal]
  exact IsLocalRing.ker_eq_maximalIdeal (PowerSeries.constantCoeff (R := ℂ))
    (PowerSeries.constantCoeff_surj (R := ℂ))

lemma contains_range_of_closed {Y : Scheme} (k : S ⟶ Y) (U : Y.Opens)
    (h : k (IsLocalRing.closedPoint R) ∈ U) : Set.range k ⊆ U := by
  rintro _ ⟨y, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint y).map k.continuous).mem_open U.isOpen h

lemma uniqueLift {Y : Scheme} (f : Y ⟶ S) [Etale f] (j k : S ⟶ Y)
    (hj : j ≫ f = 𝟙 S) (hk : k ≫ f = 𝟙 S) (hr : r ≫ j = r ≫ k) : j = k := by
  let v := pullback.lift j k (hj.trans hk.symm)
  let d := pullback.diagonal f
  have hv : r ≫ v = (r ≫ j) ≫ d := by
    apply pullback.hom_ext
    · simp only [Category.assoc, v, d, pullback.lift_fst, pullback.diagonal_fst,
        Category.comp_id]
    · simp only [Category.assoc, v, d, pullback.lift_snd, pullback.diagonal_snd,
        Category.comp_id, hr]
  let U : (pullback f f).Opens := ⟨Set.range d, d.isOpenMap.isOpen_range⟩
  have hc : v (IsLocalRing.closedPoint R) ∈ U := by
    rw [← r_closed]
    exact ⟨(r ≫ j) default, (congrArg (fun g : Spec (CommRingCat.of ℂ) ⟶ pullback f f => g default) hv).symm⟩
  let w := IsOpenImmersion.lift d v (contains_range_of_closed v U hc)
  have hw : w ≫ d = v := IsOpenImmersion.lift_fac _ _ _
  calc
    j = v ≫ pullback.fst _ _ := by simp only [v, pullback.lift_fst]
    _ = v ≫ pullback.snd _ _ := by rw [← hw]; simp [d]
    _ = k := by simp only [v, pullback.lift_snd]

lemma existsLift {Y : Scheme} (f : Y ⟶ S) [Etale f]
    (y : Spec (CommRingCat.of ℂ) ⟶ Y) (hy : y ≫ f = r) :
    ∃ j : S ⟶ Y, j ≫ f = 𝟙 S ∧ r ≫ j = y := by
  have := henselianR
  obtain ⟨T, i, hi, hyr, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := y default) (U := ⊤) (by simp)
  let y' := IsOpenImmersion.lift i y (by
    rintro _ ⟨p, rfl⟩
    rwa [Subsingleton.elim p default])
  have hi' : y' ≫ i = y := IsOpenImmersion.lift_fac _ _ _
  let b := Spec.preimage (i ≫ f)
  let c := Spec.preimage y'
  have eb : b.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    (show Etale (Spec.map b) from by simp [b]; infer_instance)
  have hc : b ≫ c = CommRingCat.ofHom PowerSeries.constantCoeff := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    simp only [b, c, Spec.map_preimage]
    rw [← Category.assoc, hi']
    exact hy
  let : Algebra R T := b.hom.toAlgebra
  let : Algebra R ℂ := (PowerSeries.constantCoeff (R := ℂ)).toAlgebra
  have : Algebra.Etale R T := eb
  let u : T →ₐ[R] ℂ := ⟨c.hom, fun z => congrArg (fun k : CommRingCat.of R ⟶
    CommRingCat.of ℂ => k.hom z) hc⟩
  obtain ⟨s, hs⟩ := lift_etale PowerSeries.constantCoeff_surj u
  let j := Spec.map (CommRingCat.ofHom s.toRingHom)
  refine ⟨j ≫ i, ?_, ?_⟩
  · rw [Category.assoc, ← Spec.map_preimage (i ≫ f), ← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun z => s.commutes z)
  · rw [← Category.assoc, ← hi']
    congr 1
    change Spec.map (CommRingCat.ofHom PowerSeries.constantCoeff) ≫
        Spec.map (CommRingCat.ofHom s.toRingHom) = y'
    rw [← Spec.map_comp, ← Spec.map_preimage y']
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact DFunLike.congr_fun hs z

noncomputable def extendPoint (U : S.Etale) (y : (Scheme.pointSmallEtale r).fiber.obj U) :
    S ⟶ U.left :=
  (existsLift U.hom y.left (Over.w y)).choose

lemma extendPoint_over (U : S.Etale) (y : (Scheme.pointSmallEtale r).fiber.obj U) :
    extendPoint U y ≫ U.hom = 𝟙 S :=
  (existsLift U.hom y.left (Over.w y)).choose_spec.1

lemma extendPoint_closed (U : S.Etale) (y : (Scheme.pointSmallEtale r).fiber.obj U) :
    r ≫ extendPoint U y = y.left :=
  (existsLift U.hom y.left (Over.w y)).choose_spec.2

noncomputable def comparison : Scheme.pointSmallEtale a ⟶ Scheme.pointSmallEtale r where
  hom :=
    { app := fun U => ↾fun y => Over.homMk (a ≫ extendPoint U y) (by
        change (a ≫ extendPoint U y) ≫ U.hom = a
        rw [Category.assoc, extendPoint_over, Category.comp_id])
      naturality := by
        intro U V f
        apply ConcreteCategory.hom_ext
        intro y
        apply Over.OverMorphism.ext
        change a ≫ extendPoint V ((Scheme.pointSmallEtale r).fiber.map f y) =
          (a ≫ extendPoint U y) ≫ f.left
        rw [Category.assoc]
        congr 1
        apply uniqueLift V.hom
        · exact extendPoint_over _ _
        · rw [Category.assoc, MorphismProperty.Over.w f, extendPoint_over]
        · rw [extendPoint_closed, ← Category.assoc, extendPoint_closed]
          rfl }

noncomputable def D : S.Opens := PrimeSpectrum.basicOpen (PowerSeries.X : R)

lemma a_in_D : a default ∈ D := by
  rw [a, Spec.map_apply]
  change (PowerSeries.X : R) ∉ (PrimeSpectrum.comap _ _).asIdeal
  erw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  change genericMap PowerSeries.X ∉
    (default : Spec (.of (AlgebraicClosure (FractionRing R)))).asIdeal
  rw [Scheme.default_asIdeal, Ideal.mem_bot]
  have hinj : Function.Injective genericMap :=
    (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).injective.comp
      (IsFractionRing.injective R (FractionRing R))
  exact fun h => PowerSeries.X_ne_zero (hinj (h.trans (map_zero _).symm))

lemma r_notin_D : r default ∉ D := by
  rw [r_closed]
  change ¬ ((PowerSeries.X : R) ∉ maximalIdeal R)
  rw [PowerSeries.maximalIdeal_eq_span_X]
  exact fun h => h (Ideal.mem_span_singleton_self _)

lemma two_unit (p : S) : IsUnit (2 : S.residueField p) := by
  have h : IsUnit (2 : R) := by
    rw [show (2 : R) = PowerSeries.C (2 : ℂ) by simp only [map_ofNat]]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0)).map PowerSeries.C
  let k := (S.presheaf.germ ⊤ p (by simp)).hom
  have h' := (h.map ((Scheme.ΓSpecIso (.of R)).inv.hom)).map k
  simpa only [map_ofNat] using h'.map (S.residue p).hom

lemma stalkObstruction : ∃ F : Sheaf S.smallEtaleTopology (ModuleCat (ZMod 2)),
    ¬ AtPoint F r := by
  let p := Scheme.pointSmallEtale r
  let q := Scheme.pointSmallEtale a
  let T := Scheme.Etale.mk (𝟙 S)
  let i := Scheme.Opens.ι (X := S) D
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (Scheme.Opens.ι D))
  let U := Scheme.Etale.mk i
  let f : U ⟶ T := MorphismProperty.Over.homMk i
  let x : p.fiber.obj T := Over.homMk r
  have hD : Set.range a ⊆ Set.range D.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z default]
    exact a_in_D
  let j := IsOpenImmersion.lift i a hD
  have hj : j ≫ i = a := IsOpenImmersion.lift_fac i a hD
  let y : q.fiber.obj U := Over.homMk j hj
  have hy : q.fiber.map f y = comparison.hom.app T x := by
    apply Over.OverMorphism.ext
    have h₁ := Over.w (q.fiber.map f y)
    have h₂ := Over.w (comparison.hom.app T x)
    change _ ≫ 𝟙 S = a at h₁ h₂
    exact (cancel_mono (𝟙 S)).mp (h₁.trans h₂.symm)
  have hu : IsEmpty (p.fiber.obj U) := ⟨fun z => by
    have h := Over.w z
    change z.left ≫ D.ι = r at h
    apply r_notin_D
    rw [← h]
    exact (z.left (default : Spec (CommRingCat.of ℂ))).2⟩
  let M := ModuleCat.of (ZMod 2) (ZMod 2)
  let F := p.skyscraperSheaf M
  let m : M ⟶ F.obj.obj (op T) := Pi.lift (fun _ => 𝟙 M)
  let e : F.obj ⟶ p.skyscraperPresheaf M := 𝟙 _
  let c : p.presheafFiber.obj F.obj ⟶ M := p.skyscraperPresheafHomEquiv.symm e
  have hxc : m ≫ p.toPresheafFiber T x F.obj ≫ c = 𝟙 M := by
    rw [p.toPresheafFiber_skyscraperPresheafHomEquiv_symm e T x]
    change m ≫ 𝟙 (∏ᶜ fun (_ : p.fiber.obj T) => M) ≫
      Pi.π (fun (_ : p.fiber.obj T) => M) x = 𝟙 M
    exact (congrArg (fun v => m ≫ v) (Category.id_comp (Pi.π (fun _ : p.fiber.obj T => M) x))).trans
      (Pi.lift_π _ _)
  refine ⟨F, ?_⟩
  intro h
  let k : p.presheafFiber.obj F.obj ⟶ q.presheafFiber.obj F.obj :=
    comparison.presheafFiber.app F.obj
  have : IsIso k := h _ a comparison
  have hz : m ≫ p.toPresheafFiber T x F.obj ≫ k = 0 := by
    change m ≫ p.toPresheafFiber T x F.obj ≫ comparison.presheafFiber.app F.obj = 0
    rw [comparison_leg]
    rw [← hy, ← q.toPresheafFiber_w f y F.obj, ← Category.assoc]
    have hzero : m ≫ F.obj.map f.op = 0 := Pi.hom_ext _ _ (fun i => (hu.false i).elim)
    rw [hzero, zero_comp]
  have hx : m ≫ p.toPresheafFiber T x F.obj = 0 := by
    apply (cancel_mono k).mp
    rw [zero_comp, Category.assoc]
    exact hz
  rw [← Category.assoc, hx, zero_comp] at hxc
  exact zero_ne_one (congrArg (fun f : M ⟶ M => f (1 : ZMod 2)) hxc)

end OMA.P_mo_392872

open OMA.P_mo_392872

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392872.main) := by
  intro h
  obtain ⟨F, hF⟩ := stalkObstruction
  exact hF (h S (identityULA S) two_unit F ℂ r)
