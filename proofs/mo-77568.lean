import OMAStatements.S_mo_77568

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_77568

namespace ChartLift

universe u

variable {Y : Scheme.{u}} {F : Scheme.{u}ᵒᵖ ⥤ Type u} (π : yoneda.obj Y ⟶ F)

lemma lift_of_epi [Epi π] {T : Scheme.{u}} (h : yoneda.obj T ⟶ F) :
    ∃ s : T ⟶ Y, yoneda.map s ≫ π = h := by
  obtain ⟨s, hs⟩ := (epi_iff_surjective (π.app (op T))).mp inferInstance (yonedaEquiv h)
  exact ⟨s, yonedaEquiv.injective (by rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]; exact hs)⟩

lemma section_of_epi [Epi π] {T P : Scheme.{u}} (h : yoneda.obj T ⟶ F)
    (e : yoneda.obj P ≅ pullback π h) :
    ∃ s : T ⟶ P, s ≫ schemeHomOfYoneda (e.hom ≫ pullback.snd π h) = 𝟙 T := by
  obtain ⟨s, hs⟩ := lift_of_epi π h
  let l := pullback.lift (yoneda.map s) (𝟙 _) (hs.trans (Category.id_comp h).symm)
  refine ⟨schemeHomOfYoneda (l ≫ e.inv), ?_⟩
  apply yoneda.map_injective
  simp only [Functor.map_comp, schemeHomOfYoneda, Functor.FullyFaithful.map_preimage,
    Category.assoc, Iso.inv_hom_id_assoc, l, pullback.lift_snd]
  exact (yoneda.map_id T).symm

lemma etale_of_iso [IsIso π] : HasEtaleSchemeCover F := by
  refine ⟨Y, π, inferInstance, ?_⟩
  intro T h P e
  let f := schemeHomOfYoneda (e.hom ≫ pullback.snd π h)
  have : IsIso (yoneda.map f) := by
    rw [show yoneda.map f = _ from Yoneda.fullyFaithful.map_preimage (e.hom ≫ pullback.snd π h)]
    infer_instance
  have : IsIso f := isIso_of_reflects_iso f yoneda
  exact inferInstanceAs (Etale f)

lemma etale_of_invariant [Epi π] (p : Y ⟶ Y) (hp : yoneda.map p ≫ π = π)
    (inv : ∀ (T : Scheme.{u}) (a b : T ⟶ Y), yoneda.map a ≫ π = yoneda.map b ≫ π →
      a ≫ p = b ≫ p) : HasEtaleSchemeCover F := by
  have idem : p ≫ p = p := by
    simpa using inv Y p (𝟙 _) (by simpa using hp)
  let i := equalizer.ι p (𝟙 Y)
  let r := equalizer.lift p (idem.trans (Category.comp_id p).symm)
  have hi : i ≫ p = i := (equalizer.condition p (𝟙 Y)).trans (Category.comp_id _)
  have hr : r ≫ i = p := equalizer.lift_ι _ _
  let q := yoneda.map i ≫ π
  have hq : yoneda.map r ≫ q = π := by
    unfold q
    rw [← Category.assoc, ← Functor.map_comp, hr, hp]
  have : Epi q := epi_of_epi_fac hq
  have : Mono q := by
    rw [NatTrans.mono_iff_mono_app]
    intro X
    rw [mono_iff_injective]
    intro a b e
    change X.unop ⟶ equalizer p (𝟙 Y) at a b
    have hab : yoneda.map (a ≫ i) ≫ π = yoneda.map (b ≫ i) ≫ π := by
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
      apply yonedaEquiv.injective
      change yonedaEquiv (yoneda.map a ≫ q) = yonedaEquiv (yoneda.map b ≫ q)
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
      exact e
    apply (cancel_mono i).mp
    simpa only [Category.assoc, hi] using inv _ _ _ hab
  have : IsIso q := isIso_of_mono_of_epi q
  exact etale_of_iso q

end ChartLift

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Filter Cardinal

namespace ChartLift

universe u

noncomputable section

variable {I : Type u} {L : Filter I} {κ : Cardinal.{u}} [CardinalInterFilter L κ]
  {C B A : CommRingCat.{u}}

abbrev loc {C : CommRingCat.{u}} (f : C) : C ⟶ CommRingCat.of (Localization.Away f) :=
  CommRingCat.ofHom (algebraMap C (Localization.Away f))

lemma loc_lift (f : C) (q : C ⟶ B) (h : IsUnit (q.hom f)) :
    ∃ l : CommRingCat.of (Localization.Away f) ⟶ B, loc f ≫ l = q := by
  refine ⟨CommRingCat.ofHom (IsLocalization.Away.lift f h), ?_⟩
  apply CommRingCat.hom_ext
  exact IsLocalization.Away.lift_comp f h

lemma local_agree (f : C) (a : A ⟶ CommRingCat.of (Localization.Away f))
    (hA : #A < κ) (q : I → (C ⟶ B)) (r : C ⟶ B)
    (h : ∀ c, ∀ᶠ i in L, (q i).hom c = r.hom c) (hr : IsUnit (r.hom f)) :
    ∀ᶠ i in L, ∃ l m : CommRingCat.of (Localization.Away f) ⟶ B,
      loc f ≫ l = q i ∧ loc f ≫ m = r ∧ a ≫ l = a ≫ m := by
  choose n b hb using fun x : A ↦ IsLocalization.Away.surj f (a.hom x)
  have H : ∀ᶠ i in L, ∀ x : A, (q i).hom (b x) = r.hom (b x) :=
    (eventually_cardinal_forall hA).mpr fun x ↦ h (b x)
  filter_upwards [h f, H] with i hi hi'
  obtain ⟨l, hl⟩ := loc_lift f (q i) (hi.symm ▸ hr)
  obtain ⟨m, hm⟩ := loc_lift f r hr
  refine ⟨l, m, hl, hm, ?_⟩
  have el (c : C) : l.hom (algebraMap C (Localization.Away f) c) = (q i).hom c :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hl) c
  have em (c : C) : m.hom (algebraMap C (Localization.Away f) c) = r.hom c :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hm) c
  apply CommRingCat.hom_ext
  ext x
  apply (hr.pow (n x)).mul_left_inj.mp
  have hl' := congrArg l.hom (hb x)
  have hm' := congrArg m.hom (hb x)
  rw [map_mul, map_pow, el, el, hi, hi'] at hl'
  rw [map_mul, map_pow, em, em] at hm'
  exact hl'.trans hm'.symm

lemma convergence {Y : Scheme.{u}} (g : Spec C ⟶ Y)
    (hY : ∀ j, #(Y.affineOpenCover.X j) < κ) (hB : #(PrimeSpectrum B) < κ)
    (q : I → (C ⟶ B)) (r : C ⟶ B)
    (h : ∀ c, ∀ᶠ i in L, (q i).hom c = r.hom c) :
    ∀ᶠ i in L, Spec.map (q i) ≫ g = Spec.map r ≫ g := by
  suffices H : ∀ᶠ i in L, ∀ x : PrimeSpectrum B, ∃ U : (Spec B).Opens, x ∈ U ∧
      U.ι ≫ Spec.map (q i) ≫ g = U.ι ≫ Spec.map r ≫ g from
    H.mono fun i hi ↦ Scheme.hom_ext_of_forall _ _ hi
  rw [eventually_cardinal_forall hB]
  intro x
  let j := Y.affineOpenCover.idx (g (Spec.map r x))
  let v := Y.affineOpenCover.f j
  have hx : Spec.map r x ∈ g ⁻¹ᵁ v.opensRange := Y.affineOpenCover.covers _
  obtain ⟨_, ⟨f, rfl⟩, hxf, hf⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
      (g ⁻¹ᵁ v.opensRange).isOpen _ hx
  have sub : Set.range (Spec.map (loc f) ≫ g) ⊆ Set.range v := by
    rintro _ ⟨z, rfl⟩
    apply hf
    change (Spec.map (loc f)) z ∈ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum C))
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
    exact ⟨z, rfl⟩
  let a := Spec.preimage (IsOpenImmersion.lift v _ sub)
  have ha : Spec.map a ≫ v = Spec.map (loc f) ≫ g := by
    rw [show Spec.map a = _ from Spec.map_preimage _, IsOpenImmersion.lift_fac]
  let k := loc (r.hom f)
  have hu : IsUnit ((r ≫ k).hom f) := IsLocalization.Away.algebraMap_isUnit (r.hom f)
  have H := local_agree f a (hY j) (fun i ↦ q i ≫ k) (r ≫ k)
    (fun c ↦ (h c).mono fun i hi ↦ congrArg k.hom hi) hu
  filter_upwards [H] with i hi
  obtain ⟨l, m, hl, hm, he⟩ := hi
  let w := Spec.map k
  have hw : w ≫ Spec.map (q i) ≫ g = w ≫ Spec.map r ≫ g := by
    change Spec.map k ≫ _ = Spec.map k ≫ _
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← hl, ← hm, Spec.map_comp_assoc,
      Spec.map_comp_assoc, ← ha, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, he]
  refine ⟨w.opensRange, ?_, ?_⟩
  · change x ∈ (Spec.map (loc (r.hom f))).opensRange
    exact (show (Spec.map (loc (r.hom f))).opensRange = PrimeSpectrum.basicOpen (r.hom f) from Scheme.Hom.opensRange_localizationAway _).symm ▸ hxf
  · rw [← cancel_epi w.isoOpensRange.hom, Scheme.Hom.isoOpensRange_hom_ι_assoc,
      Scheme.Hom.isoOpensRange_hom_ι_assoc, hw]

end

end ChartLift

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Filter

namespace ChartLift

universe u

noncomputable section

variable {E I : Type u} {A : CommRingCat.{u}} {B : E → CommRingCat.{u}}
  (L : Filter I) (f : ∀ e, A ⟶ B e)

def tails : Subring (A × ((j : E × I) → B j.1)) where
  carrier := {p | ∀ e, ∀ᶠ i in L, p.2 (e, i) = (f e).hom p.1}
  zero_mem' := fun e ↦ Eventually.of_forall fun _ ↦ (map_zero (f e).hom).symm
  one_mem' := fun e ↦ Eventually.of_forall fun _ ↦ (map_one (f e).hom).symm
  add_mem' := by
    intro x y hx hy e
    filter_upwards [hx e, hy e] with i hi hj
    exact (congrArg₂ (· + ·) hi hj).trans (map_add (f e).hom _ _).symm
  mul_mem' := by
    intro x y hx hy e
    filter_upwards [hx e, hy e] with i hi hj
    exact (congrArg₂ (· * ·) hi hj).trans (map_mul (f e).hom _ _).symm
  neg_mem' := by
    intro x hx e
    filter_upwards [hx e] with i hi
    exact (congrArg Neg.neg hi).trans (map_neg (f e).hom _).symm

def diag : A ⟶ CommRingCat.of (tails L f) :=
  CommRingCat.ofHom (((RingHom.id A).prod (RingHom.pi fun j : E × I ↦ (f j.1).hom)).codRestrict
    (tails L f) fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl)

def center : CommRingCat.of (tails L f) ⟶ A :=
  CommRingCat.ofHom ((RingHom.fst _ _).comp (tails L f).subtype)

def ev (j : E × I) : CommRingCat.of (tails L f) ⟶ B j.1 :=
  CommRingCat.ofHom ((Pi.evalRingHom (fun k : E × I ↦ B k.1) j).comp
    ((RingHom.snd _ _).comp (tails L f).subtype))

lemma diag_center : diag L f ≫ center L f = 𝟙 A := by
  apply CommRingCat.hom_ext
  ext
  rfl

lemma diag_ev (j : E × I) : diag L f ≫ ev L f j = f j.1 := by
  apply CommRingCat.hom_ext
  ext
  rfl

variable (hL : ∀ i : I, ∀ᶠ t in L, t ≠ i)

open scoped Classical in
def spike (hL : ∀ i : I, ∀ᶠ t in L, t ≠ i) (j : E × I) (b : B j.1) : tails L f :=
  ⟨(0, Function.update (β := fun k : E × I ↦ B k.1) 0 j b), by
    intro e
    filter_upwards [hL j.2] with i hi
    have ne : (e,i) ≠ j := fun he ↦ hi (congrArg Prod.snd he)
    exact (Function.update_of_ne ne _ _).trans (map_zero (f e).hom).symm⟩

open scoped Classical in
lemma spike_same (j : E × I) (b : B j.1) : (spike L f hL j b).val.2 j = b :=
  Function.update_self _ _ _

open scoped Classical in
lemma spike_other (j k : E × I) (b : B j.1) (hne : k ≠ j) :
    (spike L f hL j b).val.2 k = 0 := Function.update_of_ne hne _ _

include hL in
lemma ev_open (j : E × I) : IsOpenImmersion (Spec.map (ev L f j)) := by
  let := (ev L f j).hom.toAlgebra
  let d := spike L f hL j 1
  have hd : d.val.2 j = 1 := spike_same L f hL j 1
  have hz (k : E × I) (hk : k ≠ j) : d.val.2 k = 0 := spike_other L f hL j k 1 hk
  have H (x y : tails L f) : x.val.2 j = y.val.2 j ↔ d * x = d * y := by
    constructor
    · intro e
      apply Subtype.ext
      apply Prod.ext
      · change (0 : A) * _ = 0 * _
        rw [zero_mul, zero_mul]
      · funext k
        change d.val.2 k * x.val.2 k = d.val.2 k * y.val.2 k
        by_cases hk : k = j
        · subst k
          rw [e]
        · rw [hz k hk, zero_mul, zero_mul]
    · intro e
      have h := congrArg (fun z : tails L f ↦ z.val.2 j) e
      change d.val.2 j * x.val.2 j = d.val.2 j * y.val.2 j at h
      rwa [hd, one_mul, one_mul] at h
  have he : IsIdempotentElem d := by
    simpa only [IsIdempotentElem, mul_one] using (H d 1).mp hd
  have : IsLocalization.Away d (B j.1) :=
    IsLocalization.away_of_isIdempotentElem_of_mul he H fun b ↦
      ⟨spike L f hL j b, spike_same L f hL j b⟩
  exact IsOpenImmersion.of_isLocalization (R := ↥(tails L f)) (S := B j.1) d

include hL in
lemma ev_disjoint (j k : E × I) (hne : j ≠ k) :
    Disjoint (Set.range (Spec.map (ev L f j))) (Set.range (Spec.map (ev L f k))) := by
  apply Set.disjoint_iff_forall_ne.mpr
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
  let d := spike L f hL k 1
  have hx : d.val.2 j ∈ x.asIdeal := by rw [spike_other L f hL k j 1 hne]; exact zero_mem _
  have hy : d.val.2 k ∈ y.asIdeal := (PrimeSpectrum.ext_iff.mp e).le (x := d) hx
  rw [spike_same L f hL k 1] at hy
  exact y.2.ne_top ((Ideal.eq_top_iff_one _).mpr hy)

end

end ChartLift

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ChartLift

universe u

variable {Y X : Scheme.{u}} {F : Scheme.{u}ᵒᵖ ⥤ Type u}
  (hF : Presieve.IsSheaf Scheme.zariskiTopology F)

include hF

lemma cover_ext (U : X.OpenCover) {a b : yoneda.obj X ⟶ F}
    (h : ∀ i, yoneda.map (U.f i) ≫ a = yoneda.map (U.f i) ≫ b) : a = b := by
  apply yonedaEquiv.injective
  apply (hF.isSheafFor (Presieve.ofArrows U.X U.f) U.mem_grothendieckTopology).isSeparatedFor.ext
  rintro _ _ ⟨i⟩
  rw [yonedaEquiv_naturality, yonedaEquiv_naturality, h]

lemma local_ext {a b : yoneda.obj X ⟶ F}
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ yoneda.map U.ι ≫ a = yoneda.map U.ι ≫ b) :
    a = b := by
  choose V hx hv using h
  let U : X.OpenCover := {
    I₀ := X, X i := (V i), f i := (V i).ι,
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun x ↦ ⟨x, by simpa using hx x⟩, inferInstance⟩ }
  exact cover_ext hF U hv

lemma diagram_glue {J : Type*} [Category J] [Small.{u} J] [Quiver.IsThin J]
    (D : J ⥤ Scheme.{u}) [∀ {i j} (f : i ⟶ j), IsOpenImmersion (D.map f)]
    [(D ⋙ Scheme.forget).IsLocallyDirected]
    (t : ∀ i, yoneda.obj (D.obj i) ⟶ F)
    (ht : ∀ {i j} (f : i ⟶ j), yoneda.map (D.map f) ≫ t j = t i) :
    ∃ a : yoneda.obj (colimit D) ⟶ F, ∀ i, yoneda.map (colimit.ι D i) ≫ a = t i := by
  have hc : Presieve.Arrows.Compatible F (colimit.ι D) (fun i ↦ yonedaEquiv (t i)) := by
    intro i j Z r s e
    rw [yonedaEquiv_naturality, yonedaEquiv_naturality]
    apply congrArg yonedaEquiv
    apply local_ext hF
    intro x
    have ex : colimit.ι D i (r x) = colimit.ι D j (s x) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, e]
    obtain ⟨k, fi, fj, z, hi, hj⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff D).mp ex
    let U := r ⁻¹ᵁ (D.map fi).opensRange
    have sub : Set.range (U.ι ≫ r) ⊆ Set.range (D.map fi) := by
      rintro _ ⟨y, rfl⟩
      exact y.2
    let l := IsOpenImmersion.lift (D.map fi) _ sub
    have li : l ≫ D.map fi = U.ι ≫ r := IsOpenImmersion.lift_fac _ _ _
    have lj : l ≫ D.map fj = U.ι ≫ s := by
      rw [← cancel_mono (colimit.ι D j), Category.assoc, colimit.w, Category.assoc, ← e,
        ← Category.assoc, ← li, Category.assoc, colimit.w]
    refine ⟨U, ⟨z, hi⟩, ?_⟩
    rw [← Category.assoc, ← Category.assoc, ← yoneda.map_comp, ← yoneda.map_comp,
      ← li, ← lj, yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc, ht, ht]
  have hs := hF.isSheafFor _ (ofArrows_ι_mem_zariskiTopology_of_isColimit D _ (colimit.isColimit D))
  obtain ⟨x, hx, _⟩ := (Presieve.isSheafFor_arrows_iff F _).mp hs _ hc
  refine ⟨yonedaEquiv.symm x, fun i ↦ yonedaEquiv.injective ?_⟩
  rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply]
  exact hx i

lemma span_lift (π : yoneda.obj Y ⟶ F) [Epi π]
    {U V W : Scheme.{u}} (f : W ⟶ U) (g : W ⟶ V) [IsOpenImmersion f] [IsOpenImmersion g]
    (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ F)
    (h : yoneda.map f ≫ a = yoneda.map g ≫ b) :
    ∃ (p : U ⟶ Y) (q : V ⟶ Y), yoneda.map p ≫ π = a ∧ yoneda.map q ≫ π = b ∧ f ≫ p = g ≫ q := by
  let t : ∀ i, yoneda.obj ((span f g).obj i) ⟶ F := by
    rintro (_ | (_ | _))
    · exact yoneda.map f ≫ a
    · exact a
    · exact b
  have ht : ∀ {i j} (k : i ⟶ j), yoneda.map ((span f g).map k) ≫ t j = t i := by
    rintro i j (k | (_ | _))
    · rw [WidePushoutShape.hom_id, (span f g).map_id, yoneda.map_id, Category.id_comp]
    · rfl
    · exact h.symm
  obtain ⟨m, hm⟩ := diagram_glue hF (span f g) t ht
  obtain ⟨s, hs⟩ := lift_of_epi π m
  refine ⟨pushout.inl f g ≫ s, pushout.inr f g ≫ s, ?_, ?_, pushout.condition_assoc s⟩
  · rw [yoneda.map_comp, Category.assoc, hs]
    exact hm WalkingSpan.left
  · rw [yoneda.map_comp, Category.assoc, hs]
    exact hm WalkingSpan.right

end ChartLift

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Filter Cardinal

namespace ChartLift

universe u

noncomputable section

variable {I V E : Type u} {L : Filter I} {κ : Cardinal.{u}} [CardinalInterFilter L κ]
  {A : V → CommRingCat.{u}} {B : E → CommRingCat.{u}} {Y : Scheme.{u}}

abbrev copies (B : E → CommRingCat.{u}) (I : Type u) (j : E × I) : Scheme.{u} := Spec (B j.1)

lemma make_side (hL : ∀ i : I, ∀ᶠ t in L, t ≠ i)
    (hY : ∀ j, #(Y.affineOpenCover.X j) < κ) (hB : ∀ e, #(PrimeSpectrum (B e)) < κ)
    (a : ∀ v, Spec (A v) ⟶ Y) (v : E → V) (p : ∀ e, Spec (B e) ⟶ Spec (A (v e))) :
    ∃ (W : Scheme.{u}) (m : (∐ copies B I) ⟶ W) (o : ∀ t, Spec (A t) ⟶ W) (b : W ⟶ Y),
      IsOpenImmersion m ∧ (∀ t, o t ≫ b = a t) ∧
      (∀ j : E × I, Sigma.ι (copies B I) j ≫ m ≫ b = p j.1 ≫ a (v j.1)) ∧
      ∀ (g : W ⟶ Y) (e : E), ∀ᶠ i in L,
        Sigma.ι (copies B I) (e,i) ≫ m ≫ g = p e ≫ o (v e) ≫ g := by
  let J (t : V) := { e : E // v e = t }
  let f (t : V) (e : J t) : A t ⟶ B e.val :=
    eqToHom (congrArg A e.property.symm) ≫ Spec.preimage (p e.val)
  let X (t : V) := Spec (CommRingCat.of (tails L (f t)))
  let m (t : V) (j : J t × I) : Spec (B j.1.val) ⟶ X t := Spec.map (ev L (f t) j)
  let inc (j : E × I) : copies B I j ⟶ ∐ X :=
    m (v j.1) (⟨j.1, rfl⟩, j.2) ≫ Sigma.ι X (v j.1)
  have hi (j : E × I) : IsOpenImmersion (inc j) := by
    have : IsOpenImmersion (m (v j.1) (⟨j.1, rfl⟩, j.2)) := ev_open L (f _) hL _
    unfold inc
    infer_instance
  have dis (t s : V) (j : J t × I) (k : J s × I)
      (hne : (j.1.val,j.2) ≠ (k.1.val,k.2)) :
      Disjoint (Set.range (m t j ≫ Sigma.ι X t)) (Set.range (m s k ≫ Sigma.ι X s)) := by
    apply Set.disjoint_iff_forall_ne.mpr
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ he
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at he
    have hh := (sigmaι_eq_iff X t s _ _).mp he
    obtain rfl : t = s := congrArg Sigma.fst hh
    have hne' : j ≠ k := by rintro rfl; exact hne rfl
    exact Set.disjoint_iff_forall_ne.mp (ev_disjoint L (f t) hL j k hne')
      ⟨x, rfl⟩ ⟨y, rfl⟩ ((Sigma.ι X t).isOpenEmbedding.injective he)
  let o (t : V) := Spec.map (center L (f t)) ≫ Sigma.ι X t
  let b := Sigma.desc (f := X) (fun t ↦ Spec.map (diag L (f t)) ≫ a t)
  refine ⟨∐ X, Sigma.desc inc, o, b, isOpenImmersion_sigmaDesc _ inc
    (fun j k hj ↦ dis _ _ (⟨j.1,rfl⟩,j.2) (⟨k.1,rfl⟩,k.2) hj), ?_, ?_, ?_⟩
  · intro t
    dsimp only [o, b]
    rw [Category.assoc, Sigma.ι_desc, ← Spec.map_comp_assoc, diag_center, Spec.map_id,
      Category.id_comp]
  · rintro ⟨e,i⟩
    rw [Sigma.ι_desc_assoc]
    dsimp only [inc, m, b]
    rw [Category.assoc, Sigma.ι_desc, ← Spec.map_comp_assoc, diag_ev]
    simp [f]
  · intro g e
    let j : J (v e) := ⟨e,rfl⟩
    have H := convergence (Sigma.ι X (v e) ≫ g) hY (hB e)
      (fun i ↦ ev L (f (v e)) (j,i)) (center L (f (v e)) ≫ f (v e) j)
      (fun c ↦ c.property j)
    filter_upwards [H] with i hi'
    rw [Sigma.ι_desc_assoc]
    dsimp only [inc, m, o]
    rw [Category.assoc, Category.assoc, hi', Spec.map_comp, Category.assoc]
    simp [f, j]

end

end ChartLift

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Filter Cardinal

namespace ChartLift

universe u

variable {V E : Type u} {A : V → CommRingCat.{u}} {B : E → CommRingCat.{u}}
  {Y : Scheme.{u}} {F : Scheme.{u}ᵒᵖ ⥤ Type u}

lemma family_lifts (hF : Presieve.IsSheaf Scheme.zariskiTopology F)
    (π : yoneda.obj Y ⟶ F) [Epi π]
    (a : ∀ v, Spec (A v) ⟶ Y) (v w : E → V)
    (p : ∀ e, Spec (B e) ⟶ Spec (A (v e))) (q : ∀ e, Spec (B e) ⟶ Spec (A (w e)))
    (hpq : ∀ e, yoneda.map (p e ≫ a (v e)) ≫ π = yoneda.map (q e ≫ a (w e)) ≫ π) :
    ∃ l r : ∀ t, Spec (A t) ⟶ Y, (∀ t, yoneda.map (l t) ≫ π = yoneda.map (a t) ≫ π) ∧
      ∀ e, p e ≫ l (v e) = q e ≫ r (w e) := by
  let K : E ⊕ Y.affineOpenCover.I₀ → Type u :=
    Sum.elim (fun e ↦ PrimeSpectrum (B e)) (fun j ↦ Y.affineOpenCover.X j)
  obtain ⟨κ, hκ, hk⟩ : ∃ κ : Cardinal.{u}, κ.IsRegular ∧ ∀ i, HasCardinalLT (K i) κ :=
    HasCardinalLT.exists_regular_cardinal_forall K
  simp only [hasCardinalLT_iff_cardinal_mk_lt] at hk
  let L := cocardinal κ.out hκ
  have hL (i : κ.out) : ∀ᶠ t in L, t ≠ i := eventually_cocardinal_ne i
  have : L.NeBot := by
    rw [← Filter.frequently_true_iff_neBot]
    exact frequently_cocardinal.mpr (by simp)
  have hY (j) : #(Y.affineOpenCover.X j) < κ := hk (.inr j)
  have hB (e) : #(PrimeSpectrum (B e)) < κ := hk (.inl e)
  obtain ⟨U, m, o, b, hm, ho, hb, hu⟩ := make_side hL hY hB a v p
  obtain ⟨V', n, s, c, hn, hs, hc, hv⟩ := make_side hL hY hB a w q
  have h : yoneda.map m ≫ yoneda.map b ≫ π = yoneda.map n ≫ yoneda.map c ≫ π := by
    apply cover_ext hF (sigmaOpenCover (copies B κ.out))
    intro j
    change yoneda.map (Sigma.ι _ j) ≫ _ = yoneda.map (Sigma.ι _ j) ≫ _
    have hh := (congrArg (fun z ↦ yoneda.map z ≫ π) (hb j)).trans
      ((hpq j.1).trans (congrArg (fun z ↦ yoneda.map z ≫ π) (hc j)).symm)
    simp only [yoneda.map_comp, Category.assoc] at hh
    exact hh
  obtain ⟨g, k, hg, _, hgk⟩ := span_lift hF π m n _ _ h
  refine ⟨fun t ↦ o t ≫ g, fun t ↦ s t ≫ k, ?_, ?_⟩
  · intro t
    rw [yoneda.map_comp, Category.assoc, hg, ← Category.assoc, ← yoneda.map_comp, ho]
  · intro e
    obtain ⟨i, hi, hj⟩ := ((hu g e).and (hv k e)).exists
    rw [← hi, ← hj, hgk]

end ChartLift

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_77568

namespace ChartLift

universe u

variable {Y : Scheme.{u}} {F : Scheme.{u}ᵒᵖ ⥤ Type u}
  (hF : Presieve.IsSheaf Scheme.zariskiTopology F)
  (π : yoneda.obj Y ⟶ F) [Epi π]

omit [Epi π] in
lemma relation (hd : HasQuasiCompactRepresentableDiagonal F)
    {A B : Scheme.{u}} (a : A ⟶ Y) (b : B ⟶ Y) :
    ∃ (R : Scheme.{u}) (p : R ⟶ A) (q : R ⟶ B),
      yoneda.map (p ≫ a) ≫ π = yoneda.map (q ≫ b) ≫ π ∧
      ∀ (T : Scheme.{u}) (s : T ⟶ A) (t : T ⟶ B),
        yoneda.map (s ≫ a) ≫ π = yoneda.map (t ≫ b) ≫ π →
        ∃ z : T ⟶ R, z ≫ p = s ∧ z ≫ q = t := by
  let f := yoneda.map a ≫ π
  let g := yoneda.map b ≫ π
  obtain ⟨R, e, _⟩ := hd A B f g
  refine ⟨R, schemeHomOfYoneda (e.hom ≫ pullback.fst f g),
    schemeHomOfYoneda (e.hom ≫ pullback.snd f g), ?_, ?_⟩
  · simp only [yoneda.map_comp, schemeHomOfYoneda, Functor.FullyFaithful.map_preimage,
      Category.assoc]
    exact congrArg (e.hom ≫ ·) (pullback.condition (f := f) (g := g))
  · intro T s t h
    simp only [yoneda.map_comp, Category.assoc] at h
    let l := pullback.lift (yoneda.map s) (yoneda.map t) (show yoneda.map s ≫ f = yoneda.map t ≫ g from h)
    refine ⟨schemeHomOfYoneda (l ≫ e.inv), ?_, ?_⟩ <;>
      apply yoneda.map_injective <;>
      simp only [yoneda.map_comp, schemeHomOfYoneda, Functor.FullyFaithful.map_preimage,
        Category.assoc, Iso.inv_hom_id_assoc, l, pullback.lift_fst, pullback.lift_snd]

include hF

lemma compatible (hd : HasQuasiCompactRepresentableDiagonal F)
    {V : Type u} {A : V → CommRingCat.{u}} (a : ∀ v, Spec (A v) ⟶ Y) :
    ∃ l : ∀ t, Spec (A t) ⟶ Y, (∀ t, yoneda.map (l t) ≫ π = yoneda.map (a t) ≫ π) ∧
      ∀ i j (T : Scheme.{u}) (s : T ⟶ Spec (A i)) (t : T ⟶ Spec (A j)),
        yoneda.map (s ≫ a i) ≫ π = yoneda.map (t ≫ a j) ≫ π → s ≫ l i = t ≫ l j := by
  choose R p q hpq using fun i j ↦ relation π hd (a i) (a j)
  let E := Σ i j, (R i j).affineOpenCover.I₀
  let B (e : E) := (R e.1 e.2.1).affineOpenCover.X e.2.2
  let u (e : E) : Spec (B e) ⟶ R e.1 e.2.1 := (R e.1 e.2.1).affineOpenCover.f e.2.2
  obtain ⟨l,r,hl,hr⟩ := family_lifts (B := B) hF π a (fun e ↦ e.1) (fun e ↦ e.2.1)
    (fun e ↦ u e ≫ p _ _) (fun e ↦ u e ≫ q _ _) (by
      intro e
      have H := congrArg (yoneda.map (u e) ≫ ·) (hpq e.1 e.2.1).1
      simpa only [yoneda.map_comp, Category.assoc] using H)
  have H (i j : V) (T : Scheme.{u}) (s : T ⟶ Spec (A i)) (t : T ⟶ Spec (A j))
      (h : yoneda.map (s ≫ a i) ≫ π = yoneda.map (t ≫ a j) ≫ π) : s ≫ l i = t ≫ r j := by
    obtain ⟨z,hz,hz'⟩ := (hpq i j).2 T s t h
    have eq : p i j ≫ l i = q i j ≫ r j := by
      apply (R i j).affineOpenCover.openCover.hom_ext
      intro k
      simpa only [Category.assoc] using! hr ⟨i,j,k⟩
    rw [← hz, ← hz', Category.assoc, Category.assoc, eq]
  refine ⟨l, hl, ?_⟩
  intro i j T s t h
  exact (H i j T s t h).trans (H j j T t t rfl).symm

end ChartLift

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_77568

namespace ChartLift

universe u

lemma finish {Y : Scheme.{u}} {F : Scheme.{u}ᵒᵖ ⥤ Type u}
    (hF : Presieve.IsSheaf Scheme.zariskiTopology F)
    (π : yoneda.obj Y ⟶ F) [Epi π]
    (hd : HasQuasiCompactRepresentableDiagonal F) : HasEtaleSchemeCover F := by
  let U := Y.affineOpenCover
  obtain ⟨l, hl, H⟩ := compatible hF π hd U.f
  have hc : ∀ i j, pullback.fst (U.f i) (U.f j) ≫ l i =
      pullback.snd (U.f i) (U.f j) ≫ l j := by
    intro i j
    apply H
    rw [pullback.condition]
  let p := U.openCover.glueMorphisms l hc
  have hp (i) : U.f i ≫ p = l i := U.openCover.ι_glueMorphisms l hc i
  apply etale_of_invariant π p
  · apply cover_ext hF U.openCover
    intro i
    change yoneda.map (U.f i) ≫ yoneda.map p ≫ π = yoneda.map (U.f i) ≫ π
    have eq := congrArg (fun z ↦ yoneda.map z ≫ π) (hp i)
    simp only [yoneda.map_comp, Category.assoc] at eq
    exact eq.trans (hl i)
  · intro T a b hab
    apply Scheme.hom_ext_of_forall
    intro x
    let i := U.idx (a x)
    let j := U.idx (b x)
    let W := (a ⁻¹ᵁ (U.f i).opensRange) ⊓ (b ⁻¹ᵁ (U.f j).opensRange)
    have ha : Set.range (W.ι ≫ a) ⊆ Set.range (U.f i) := by
      rintro _ ⟨z, rfl⟩
      exact z.2.1
    have hb : Set.range (W.ι ≫ b) ⊆ Set.range (U.f j) := by
      rintro _ ⟨z, rfl⟩
      exact z.2.2
    let s := IsOpenImmersion.lift (U.f i) _ ha
    let t := IsOpenImmersion.lift (U.f j) _ hb
    have hs : s ≫ U.f i = W.ι ≫ a := IsOpenImmersion.lift_fac _ _ _
    have ht : t ≫ U.f j = W.ι ≫ b := IsOpenImmersion.lift_fac _ _ _
    refine ⟨W, ⟨U.covers _, U.covers _⟩, ?_⟩
    rw [← Category.assoc, ← Category.assoc, ← hs, ← ht, Category.assoc, Category.assoc, hp, hp]
    apply H
    rw [hs, ht, yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc, hab]

end ChartLift

theorem OMA.solution : type_of% @OMA.S_mo_77568.main := by
  intro F _ hF hd h
  obtain ⟨Y, π, hπ, _⟩ := h
  exact ChartLift.finish ((isSheaf_iff_isSheaf_of_type _ _).mp
    (hF.of_le Scheme.zariskiTopology_le_fpqcTopology)) π hd
