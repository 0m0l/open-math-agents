import OMAStatements.S_mo_125519
import Mathlib
-- Credit: @pankajarm

/-!
The pullback of the line bundle of a divisor along a blow-up is the line bundle of the pulled back
divisor.  The bundle is the pullback module, its section is the pulled back section.  A pulled back
trivialisation has the pulled back equation up to a unit, by naturality alone.  The pulled back
equations are nonzero divisors because the blow-up is an isomorphism off the center (from the
universal property) and the exceptional divisor is Cartier.
-/

open AlgebraicGeometry CategoryTheory Limits
open scoped AlgebraicGeometry

namespace OMA.S_mo_125519.Aux

universe u

open OMA.S_mo_125519

variable {X Y : Scheme.{u}}

/-- value at one of an endomorphism of the structure module -/
noncomputable def val (h : structureModule X ⟶ structureModule X) : Γ(X, ⊤) :=
  (h.app ⊤) (1 : Γ(X, ⊤))

lemma unit_one_eq (h : structureModule X ⟶ structureModule X) (x : Γ(X, ⊤)) :
    ((h.app ⊤) x : Γ(X, ⊤)) = x * val h := by
  have := Scheme.Modules.Hom.app_smul h (U := ⊤) x (1 : Γ(X, ⊤))
  have h1 : (x • (1 : Γ(X, ⊤)) : Γ(X, ⊤)) = x := mul_one x
  erw [h1] at this
  exact this

lemma val_comp (h k : structureModule X ⟶ structureModule X) :
    val (h ≫ k) = val h * val k :=
  unit_one_eq k _

lemma val_id : val (𝟙 (structureModule X)) = 1 := rfl

lemma isUnit_val (h : structureModule X ⟶ structureModule X) [IsIso h] : IsUnit (val h) := by
  refine IsUnit.of_mul_eq_one (val (inv h)) ?_
  rw [← val_comp, IsIso.hom_inv_id, val_id]

/-- the comparison map to the pushforward of the structure module -/
noncomputable def unitPush (f : Y ⟶ X) :
    structureModule X ⟶ (Scheme.Modules.pushforward f).obj (structureModule Y) :=
  SheafOfModules.unitToPushforwardObjUnit (J := Opens.grothendieckTopology X)
    (K := Opens.grothendieckTopology Y) (F := TopologicalSpace.Opens.map f.base)
    f.toRingCatSheafHom

lemma unitPush_app (f : Y ⟶ X) (x : Γ(X, ⊤)) :
    ((unitPush f).app ⊤ x : Γ(Y, ⊤)) = f.appTop x := rfl

noncomputable def unitPullHom (f : Y ⟶ X) :
    (Scheme.Modules.pullback f).obj (structureModule X) ⟶ structureModule Y :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm (unitPush f)

lemma final_map (f : Y ⟶ X) : (TopologicalSpace.Opens.map f.base).Final := by
  refine Functor.final_of_exists_of_isFiltered _ (fun d => ⟨⊤, ⟨homOfLE le_top⟩⟩) ?_
  intro d c s s'
  exact ⟨c, 𝟙 _, Subsingleton.elim _ _⟩

instance (f : Y ⟶ X) : IsIso (unitPullHom f) := by
  have h1 : (TopologicalSpace.Opens.map f.base).Final := final_map f
  have h2 : (SheafOfModules.pushforward.{u} (J := Opens.grothendieckTopology X)
      (K := Opens.grothendieckTopology Y) (F := TopologicalSpace.Opens.map f.base)
      f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward f).IsRightAdjoint
  have h3 : IsIso (SheafOfModules.pullbackObjUnitToUnit.{u}
      (J := Opens.grothendieckTopology X)
      (K := Opens.grothendieckTopology Y) (F := TopologicalSpace.Opens.map f.base)
      f.toRingCatSheafHom) := by
    exact SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal _
  exact h3

lemma val_pullback (f : Y ⟶ X) (h : structureModule X ⟶ structureModule X) :
    val (inv (unitPullHom f) ≫ (Scheme.Modules.pullback f).map h ≫ unitPullHom f) =
      f.appTop (val h) := by
  set k := inv (unitPullHom f) ≫ (Scheme.Modules.pullback f).map h ≫ unitPullHom f with hk
  have h1 : unitPullHom f ≫ k = (Scheme.Modules.pullback f).map h ≫ unitPullHom f := by
    simp [hk]
  have h2 := congrArg ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _) h1
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left] at h2
  unfold unitPullHom at h2
  rw [Equiv.apply_symm_apply] at h2
  have h3 := congrArg (fun g : structureModule X ⟶ (Scheme.Modules.pushforward f).obj (structureModule Y) =>
    (Scheme.Modules.Hom.app g ⊤) (1 : Γ(X, ⊤))) h2
  have h4 : f.appTop (1 : Γ(X, ⊤)) = (1 : Γ(Y, ⊤)) := map_one _
  change (k.app ⊤) (f.appTop (1 : Γ(X, ⊤))) = f.appTop (val h) at h3
  rw [h4] at h3
  exact h3


/-- the natural comparison between restricting a pullback and pulling back a restriction -/
noncomputable def baseChange {φ : Y ⟶ X} {U V : Scheme.{u}} (i : U ⟶ X) (j : V ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j] (f : V ⟶ U) (h : j ≫ φ = f ≫ i) :
    Scheme.Modules.pullback φ ⋙ Scheme.Modules.restrictFunctor j ≅
      Scheme.Modules.restrictFunctor i ⋙ Scheme.Modules.pullback f :=
  Functor.isoWhiskerLeft _ (Scheme.Modules.restrictFunctorIsoPullback j) ≪≫
    Scheme.Modules.pullbackComp j φ ≪≫ Scheme.Modules.pullbackCongr h ≪≫
    (Scheme.Modules.pullbackComp f i).symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback i).symm _

/-- the pulled back section -/
noncomputable def pullSection (φ : Y ⟶ X) {L : X.Modules} (s : structureModule X ⟶ L) :
    structureModule Y ⟶ (Scheme.Modules.pullback φ).obj L :=
  inv (unitPullHom φ) ≫ (Scheme.Modules.pullback φ).map s

/-- the pulled back trivialisation -/
noncomputable def pullTriv {φ : Y ⟶ X} {U : X.Opens} {V : Y.Opens}
    (f : V.toScheme ⟶ U.toScheme) (h : V.ι ≫ φ = f ≫ U.ι) {L : X.Modules}
    (e : L.restrict U.ι ≅ structureModule U.toScheme) :
    ((Scheme.Modules.pullback φ).obj L).restrict V.ι ≅ structureModule V.toScheme :=
  (baseChange U.ι V.ι f h).app L ≪≫ (Scheme.Modules.pullback f).mapIso e ≪≫
    asIso (unitPullHom f)

lemma sectionEquation_pull {φ : Y ⟶ X} {U : X.Opens} {V : Y.Opens}
    (f : V.toScheme ⟶ U.toScheme) (h : V.ι ≫ φ = f ≫ U.ι) {L : X.Modules}
    (s : structureModule X ⟶ L)
    (e : L.restrict U.ι ≅ structureModule U.toScheme) :
    ∃ c : Γ(V.toScheme, ⊤), IsUnit c ∧
      sectionEquation (pullSection φ s) V (pullTriv f h e) =
        c * f.appTop (sectionEquation s U e) := by
  let ruU : (structureModule X).restrict U.ι ≅ structureModule U.toScheme :=
    Scheme.Modules.restrictUnitIso U.ι
  let ruV : (structureModule Y).restrict V.ι ≅ structureModule V.toScheme :=
    Scheme.Modules.restrictUnitIso V.ι
  let sU : structureModule U.toScheme ⟶ structureModule U.toScheme :=
    ruU.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map s ≫ e.hom
  let a : structureModule V.toScheme ⟶ structureModule V.toScheme :=
    ruV.inv ≫ (Scheme.Modules.restrictFunctor V.ι).map (inv (unitPullHom φ)) ≫
      (baseChange U.ι V.ι f h).hom.app (structureModule X) ≫
      (Scheme.Modules.pullback f).map ruU.hom ≫ unitPullHom f
  have ha : IsIso a := by
    dsimp only [a]
    infer_instance
  refine ⟨val a, isUnit_val a, ?_⟩
  have h1 : sectionEquation s U e = val sU := rfl
  have h2 : sectionEquation (pullSection φ s) V (pullTriv f h e) =
      val (ruV.inv ≫ (Scheme.Modules.restrictFunctor V.ι).map (pullSection φ s) ≫
        (pullTriv f h e).hom) := rfl
  rw [h1, h2, ← val_pullback, ← val_comp]
  congr 1
  have hn := (baseChange U.ι V.ι f h).hom.naturality s
  simp only [Functor.comp_map] at hn
  simp only [a, sU, pullSection, pullTriv, Functor.map_comp, Category.assoc, Iso.trans_hom,
    Functor.mapIso_hom, asIso_hom, Iso.app_hom, IsIso.hom_inv_id_assoc, reassoc_of% hn]
  have h3 : (Scheme.Modules.pullback f).map ruU.hom ≫ (Scheme.Modules.pullback f).map ruU.inv =
      𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  rw [reassoc_of% h3]

/-- comap of an ideal sheaf along a morphism of affine schemes, on global sections -/
lemma ideal_comap_top {A B : Scheme.{u}} [IsAffine A] [IsAffine B] (f : A ⟶ B)
    (J : B.IdealSheafData) :
    (J.comap f).ideal ⟨⊤, isAffineOpen_top A⟩ =
      (J.ideal ⟨⊤, isAffineOpen_top B⟩).map f.appTop.hom := by
  have key : ∀ K : A.IdealSheafData, (J.comap f).ideal ⟨⊤, isAffineOpen_top A⟩ ≤
      K.ideal ⟨⊤, isAffineOpen_top A⟩ ↔
      (J.ideal ⟨⊤, isAffineOpen_top B⟩).map f.appTop.hom ≤ K.ideal ⟨⊤, isAffineOpen_top A⟩ := by
    intro K
    have aux : ∀ {T : Scheme.{u}} [IsAffine T] (P Q : T.IdealSheafData),
        P.ideal ⟨⊤, isAffineOpen_top T⟩ ≤ Q.ideal ⟨⊤, isAffineOpen_top T⟩ ↔ P ≤ Q := by
      intro T _ P Q
      refine ⟨fun h => ?_, fun h => h _⟩
      exact Scheme.IdealSheafData.le_of_iSup_eq_top (fun _ : Unit => ⟨⊤, isAffineOpen_top T⟩)
        (by simp) (fun _ => h)
    rw [aux, ← Scheme.IdealSheafData.le_map_iff_comap_le, ← aux,
      Scheme.IdealSheafData.ideal_map_of_isAffineHom, Ideal.map_le_iff_le_comap]
    rfl
  apply le_antisymm
  · have := key (Scheme.IdealSheafData.ofIdealTop
      ((J.ideal ⟨⊤, isAffineOpen_top B⟩).map f.appTop.hom))
    have h2 : (Scheme.IdealSheafData.ofIdealTop
      ((J.ideal ⟨⊤, isAffineOpen_top B⟩).map f.appTop.hom)).ideal ⟨⊤, isAffineOpen_top A⟩ =
        (J.ideal ⟨⊤, isAffineOpen_top B⟩).map f.appTop.hom := by
      simp
    rw [h2] at this
    exact this.2 le_rfl
  · exact (key _).1 le_rfl

lemma ideal_ι {X : Scheme.{u}} (D : X.IdealSheafData) (U : X.Opens) (hU : IsAffineOpen U) :
    haveI : IsAffine U.toScheme := hU
    D.ideal ⟨U, hU⟩ = ((D.comap U.ι).ideal ⟨⊤, isAffineOpen_top U.toScheme⟩).map
      U.topIso.hom.hom := by
  have : IsAffine U.toScheme := hU
  have h1 : (D.comap U.ι).ideal ⟨⊤, isAffineOpen_top U.toScheme⟩ =
      D.ideal ⟨U.ι ''ᵁ ⊤, (isAffineOpen_top U.toScheme).image_of_isOpenImmersion U.ι⟩ := by
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.Opens.ι_appIso]
    exact Ideal.comap_id _
  rw [h1]
  exact (D.map_ideal' (U := ⟨U, hU⟩) (V := ⟨U.ι ''ᵁ ⊤,
    (isAffineOpen_top U.toScheme).image_of_isOpenImmersion U.ι⟩) _).symm

lemma isCartier_top (X : Scheme.{u}) : IsCartier (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  refine ⟨⟨U, hU⟩, 1, hxU, one_mem _, ?_⟩
  rw [Ideal.span_singleton_one]
  rfl

/-- sections vanishing off the support of a Cartier divisor vanish -/
lemma eq_zero_of_cartier {Y : Scheme.{u}} (E : Y.IdealSheafData) (hE : IsCartier E)
    (O O' : Y.Opens) (hO : O' ≤ O) (hO' : ∀ y ∈ O, y ∉ E.support → y ∈ O')
    (s : Γ(Y, O)) (hs : Y.presheaf.map (homOfLE hO).op s = 0) : s = 0 := by
  have loc : ∀ y : O, ∃ (B : Y.Opens) (hB : B ≤ O), y.1 ∈ B ∧
      Y.presheaf.map (homOfLE hB).op s = 0 := by
    rintro ⟨y, hy⟩
    obtain ⟨⟨U, hU⟩, t, hyU, ht, hEt⟩ := hE y
    obtain ⟨g, hgO, hyg⟩ := hU.exists_basicOpen_le ⟨y, hy⟩ hyU
    refine ⟨Y.basicOpen g, hgO, hyg, ?_⟩
    have hB : IsAffineOpen (Y.basicOpen g) := hU.basicOpen g
    set t' := Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op t with ht'
    set s' := Y.presheaf.map (homOfLE hgO).op s with hs'
    have ht'm : t' ∈ nonZeroDivisors Γ(Y, Y.basicOpen g) := by
      have inst := hU.isLocalization_basicOpen g
      exact IsLocalization.map_nonZeroDivisors_le (.powers g) _ ⟨t, ht, rfl⟩
    have hle : Y.basicOpen t' ≤ O' := by
      intro z hz
      rw [Scheme.basicOpen_res] at hz
      refine hO' z (hgO hz.1) ?_
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) (Y.basicOpen_le g hz.1), hEt]
      intro hz'
      rw [Scheme.mem_zeroLocus_iff] at hz'
      exact hz' t (Ideal.mem_span_singleton_self t) hz.2
    have hz : Y.presheaf.map (homOfLE (Y.basicOpen_le t')).op s' = 0 := by
      have h1 : Y.presheaf.map (homOfLE hle).op (Y.presheaf.map (homOfLE hO).op s) = 0 := by
        rw [hs, map_zero]
      rw [hs']
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] at h1 ⊢
      exact h1
    obtain ⟨n, hn⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact Y
      hB.isCompact s' t' hz
    exact (mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem ht'm n)).1 hn
  choose B hB hyB hz using loc
  refine TopCat.Sheaf.eq_of_locally_eq' Y.sheaf B O (fun y => homOfLE (hB y)) ?_ s 0 ?_
  · intro y hy
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, hy⟩, hyB ⟨y, hy⟩⟩
  · intro y
    refine (hz y).trans ?_
    exact (map_zero _).symm

/-- the complement of the center -/
def compl {X : Scheme.{u}} (Z : X.IdealSheafData) : X.Opens :=
  ⟨(Z.support : Set X)ᶜ, Z.support.isClosed.isOpen_compl⟩

lemma comap_eq_top {X T : Scheme.{u}} (Z : X.IdealSheafData) (f : T ⟶ X)
    (h : ∀ t, f t ∉ Z.support) : Z.comap f = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
  ext t
  simpa using h t

lemma isIso_blowup {X Y : Scheme.{u}} (Z : X.IdealSheafData) (φ : Y ⟶ X) (h : IsBlowup Z φ) :
    IsIso (φ ∣_ (compl Z)) := by
  obtain ⟨hc, hu⟩ := h
  have h1 : IsCartier (Z.comap (compl Z).ι) := by
    rw [comap_eq_top Z (compl Z).ι (fun t => t.2)]
    exact isCartier_top _
  obtain ⟨g, hg, -⟩ := hu _ _ h1
  have h2 : (φ ∣_ (compl Z)) ≫ g = (φ ⁻¹ᵁ (compl Z)).ι := by
    have h3 : IsCartier (Z.comap ((φ ⁻¹ᵁ (compl Z)).ι ≫ φ)) := by
      rw [comap_eq_top Z ((φ ⁻¹ᵁ (compl Z)).ι ≫ φ) (fun t => t.2)]
      exact isCartier_top _
    refine (hu _ _ h3).unique ?_ rfl
    rw [Category.assoc, hg, morphismRestrict_ι]
  have hr : Set.range g ⊆ Set.range (φ ⁻¹ᵁ (compl Z)).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    change φ (g w) ∈ compl Z
    rw [← Scheme.Hom.comp_apply, hg]
    exact w.2
  let g' := IsOpenImmersion.lift (φ ⁻¹ᵁ (compl Z)).ι g hr
  have hg' : g' ≫ (φ ⁻¹ᵁ (compl Z)).ι = g := IsOpenImmersion.lift_fac _ _ _
  refine ⟨g', ?_, ?_⟩
  · rw [← cancel_mono (φ ⁻¹ᵁ (compl Z)).ι, Category.assoc, hg', h2, Category.id_comp]
  · rw [← cancel_mono (compl Z).ι, Category.assoc, morphismRestrict_ι, reassoc_of% hg', hg,
      Category.id_comp]

lemma appTop_ne_zero {A B : Scheme.{u}} [IsIntegral B] [Nonempty A] (q : A ⟶ B)
    [IsOpenImmersion q] (r : Γ(B, ⊤)) (hr : r ≠ 0) : q.appTop r ≠ 0 := by
  intro h
  have h1 : B.presheaf.map (homOfLE (le_top : q ''ᵁ ⊤ ≤ ⊤)).op ≫ (q.appIso ⊤).hom = q.appTop := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    exact Scheme.Hom.appLE_eq_app q
  rw [← h1, ConcreteCategory.comp_apply] at h
  have h2 : B.presheaf.map (homOfLE (le_top : q ''ᵁ ⊤ ≤ ⊤)).op r = 0 := by
    have h3 := congrArg (q.appIso ⊤).inv h
    rw [map_zero, ← ConcreteCategory.comp_apply, Iso.hom_inv_id] at h3
    exact h3
  have hne : Nonempty (q ''ᵁ ⊤ : B.Opens) := by
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨⟨q a, ⟨a, trivial, rfl⟩⟩⟩
  exact hr (map_injective_of_isIntegral B _ (h2.trans (map_zero _).symm))

/-- pulled back equations are nonzero divisors -/
lemma pull_nonZeroDivisor {X Y : Scheme.{u}} [IsIntegral X] (Z : X.IdealSheafData) (φ : Y ⟶ X)
    (hb : IsBlowup Z φ) {U : X.Opens} {V : Y.Opens}
    (f : V.toScheme ⟶ U.toScheme) (h : V.ι ≫ φ = f ≫ U.ι) (r : Γ(U.toScheme, ⊤)) (hr : r ≠ 0) :
    f.appTop r ∈ nonZeroDivisors Γ(V.toScheme, ⊤) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro s hs
  let T : V.toScheme.Opens := (V.ι ≫ φ) ⁻¹ᵁ (compl Z)
  have hiso := isIso_blowup Z φ hb
  let q : T.toScheme ⟶ U.toScheme := T.ι ≫ f
  have h1 : IsOpenImmersion ((V.ι ≫ φ) ∣_ (compl Z)) := by
    rw [morphismRestrict_comp]
    have h2 : IsOpenImmersion (V.ι ∣_ (φ ⁻¹ᵁ (compl Z))) := by
      have : IsOpenImmersion ((V.ι ∣_ (φ ⁻¹ᵁ (compl Z))) ≫ (φ ⁻¹ᵁ (compl Z)).ι) := by
        rw [morphismRestrict_ι]
        exact IsOpenImmersion.comp _ _
      exact @IsOpenImmersion.of_comp _ _ _ (V.ι ∣_ (φ ⁻¹ᵁ (compl Z))) (φ ⁻¹ᵁ (compl Z)).ι _ this
    have h3 : IsOpenImmersion (φ ∣_ (compl Z)) := inferInstance
    exact @IsOpenImmersion.comp _ _ _ (V.ι ∣_ (φ ⁻¹ᵁ (compl Z))) (φ ∣_ (compl Z)) h2 h3
  have hq : q ≫ U.ι = ((V.ι ≫ φ) ∣_ (compl Z)) ≫ (compl Z).ι := by
    rw [morphismRestrict_ι]
    simp only [q, T, Category.assoc, h]
  have hq' : IsOpenImmersion q := by
    have : IsOpenImmersion (q ≫ U.ι) := by
      rw [hq]
      exact IsOpenImmersion.comp _ _
    exact IsOpenImmersion.of_comp q U.ι
  have hT : T.ι.appTop s = 0 := by
    have h0 : T.ι.appTop s * q.appTop r = 0 := by
      have h1 : q.appTop r = T.ι.appTop (f.appTop r) := by
        simp only [q, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
      rw [h1, ← map_mul, hs, map_zero]
    rcases isEmpty_or_nonempty T.toScheme with hE | hN
    · have : Subsingleton Γ(T.toScheme, ⊤) := by
        infer_instance
      exact Subsingleton.elim _ _
    · have hU : IsIntegral U.toScheme := by
        obtain ⟨t⟩ := hN
        have : Nonempty U.toScheme := ⟨q t⟩
        exact isIntegral_of_isOpenImmersion U.ι
      have hTi : IsIntegral T.toScheme := isIntegral_of_isOpenImmersion q
      exact (mul_eq_zero.1 h0).resolve_right (appTop_ne_zero q r hr)
  refine eq_zero_of_cartier (Z.comap φ) hb.1 (V.ι ''ᵁ ⊤) (V.ι ''ᵁ (T.ι ''ᵁ ⊤))
    (V.ι.image_mono le_top) ?_ s hT
  rintro _ ⟨y, -, rfl⟩ hy
  refine ⟨y, ⟨⟨y, ?_⟩, trivial, rfl⟩, rfl⟩
  intro hy'
  apply hy
  rw [Scheme.IdealSheafData.support_comap]
  exact hy'

lemma ideal_ι_top {X : Scheme.{u}} (D : X.IdealSheafData) (U : X.Opens) (hU : IsAffineOpen U)
    (hU' : IsAffine U.toScheme) (r : Γ(U.toScheme, ⊤))
    (h : D.ideal ⟨U, hU⟩ = Ideal.span {U.topIso.hom r}) :
    (D.comap U.ι).ideal ⟨⊤, isAffineOpen_top U.toScheme⟩ = Ideal.span {r} := by
  rw [ideal_ι D U hU] at h
  have h1 := congrArg (Ideal.map U.topIso.inv.hom) h
  rw [Ideal.map_map, Ideal.map_span, Set.image_singleton, ← CommRingCat.hom_comp,
    Iso.hom_inv_id] at h1
  have h2 : U.topIso.inv.hom (U.topIso.hom r) = r := by
    rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id]
    rfl
  rw [h2] at h1
  exact (Ideal.map_id _).symm.trans h1

/-- the line bundle of the pulled back divisor -/
noncomputable def pullLineBundle {X Y : Scheme.{u}} [IsIntegral X] (Z : X.IdealSheafData)
    (φ : Y ⟶ X) (hb : IsBlowup Z φ) (D : X.IdealSheafData) (L : DivisorLineBundle D) :
    DivisorLineBundle (D.comap φ) where
  bundle := (Scheme.Modules.pullback φ).obj L.bundle
  sectionMap := pullSection φ L.sectionMap
  localEquation := by
    intro y
    obtain ⟨U, hU, e, hyU, hr, hD⟩ := L.localEquation (φ y)
    obtain ⟨_, ⟨(V : Y.Opens), hV, rfl⟩, hyV, hVU⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (show y ∈ (φ ⁻¹ᵁ U : Set Y) from hyU)
        (φ ⁻¹ᵁ U).isOpen
    have hU' : IsAffine U.toScheme := hU
    have hV' : IsAffine V.toScheme := hV
    let f : V.toScheme ⟶ U.toScheme := φ.resLE U V hVU
    have h : V.ι ≫ φ = f ≫ U.ι := (Scheme.Hom.resLE_comp_ι φ hVU).symm
    obtain ⟨c, hc, heq⟩ := sectionEquation_pull f h L.sectionMap e
    refine ⟨V, hV, pullTriv f h e, hyV, ?_⟩
    have hne : Nonempty U.toScheme := ⟨⟨φ y, hyU⟩⟩
    have hUi : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
    dsimp only at hr hD ⊢
    set r := sectionEquation L.sectionMap U e with hrdef
    rw [heq]
    refine ⟨mul_mem hc.mem_nonZeroDivisors
      (pull_nonZeroDivisor Z φ hb f h r (nonZeroDivisors.ne_zero hr)), ?_⟩
    have h1 : (D.comap φ).comap V.ι = (D.comap U.ι).comap f := by
      rw [← Scheme.IdealSheafData.comap_comp, h, Scheme.IdealSheafData.comap_comp]
    rw [ideal_ι (D.comap φ) V hV, h1, ideal_comap_top, ideal_ι_top D U hU hU' r hD,
      Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton, map_mul]
    exact (Ideal.span_singleton_mul_left_unit (hc.map V.topIso.hom.hom) _).symm

theorem result : ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) [IsIntegral X]
    (p : X ⟶ Spec (.of k)) (_ : IsProjectiveOver p) (_ : Smooth p)
    (D Z : X.IdealSheafData) (_ : IsNormalCrossings p D)
    (_ : Smooth (Z.subschemeι ≫ p)) (_ : HasCodimensionTwo Z)
    (I : Type u) [Finite I] (C : I → X.IdealSheafData) (_ : IsComponentFamily D C)
    (_ : MeetsTransversally p Z C)
    (Y : Scheme.{u}) (φ : Y ⟶ X) (_ : IsBlowup Z φ)
    (L : DivisorLineBundle D),
    ∃ M : DivisorLineBundle (D.comap φ),
      Nonempty (M.bundle ≅ (Scheme.Modules.pullback φ).obj L.bundle) := by
  intro k _ _ X _ p _ _ D Z _ _ _ I _ C _ _ Y φ hφ L
  exact ⟨pullLineBundle Z φ hφ D L, ⟨Iso.refl _⟩⟩

end OMA.S_mo_125519.Aux

theorem OMA.solution : type_of% @OMA.S_mo_125519.main := @OMA.S_mo_125519.Aux.result
