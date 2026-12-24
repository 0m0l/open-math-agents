import OMAStatements.S_mo_362232

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace OMA.P_mo_362232

noncomputable section

/- The counterexample is the sheaf of open subsets, with restriction by inverse image.
A small presentation would give a small family of local generators. We test this family
on an affine space with more variables than it can account for. -/

abbrev opensPresheaf : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj X := X.unop.Opens
  map f := ↾fun U => f.unop ⁻¹ᵁ U
  map_id X := by
    rfl
  map_comp f g := by
    rfl

lemma opens_isSheaf : Presieve.IsSheaf Scheme.fppfTopology.{u} opensPresheaf := by
  rw [Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  intro X R hR
  obtain ⟨I, Y, f, rfl⟩ := R.exists_eq_ofArrows
  have hf := (Scheme.ofArrows_mem_precoverage_iff
    (P := (@Flat ⊓ @LocallyOfFinitePresentation))).mp hR
  have hfopen (i : I) : IsOpenMap (f i) := by
    have : Flat (f i) := (hf.2 i).1
    have : LocallyOfFinitePresentation (f i) := (hf.2 i).2
    exact (f i).isOpenMap
  rw [Presieve.isSheafFor_arrows_iff_pullbacks]
  intro U hU
  change (i : I) → (Y i).Opens at U
  let W : X.Opens := ⟨⋃ i, f i '' (U i : Set (Y i)),
    isOpen_iUnion fun i => hfopen i _ (U i).isOpen⟩
  have hW (i : I) : (f i) ⁻¹ᵁ W = U i := by
    ext y
    change f i y ∈ (⋃ j, f j '' (U j : Set (Y j))) ↔ y ∈ U i
    constructor
    · intro hy
      obtain ⟨j, z, hz, hzy⟩ := Set.mem_iUnion.mp hy
      obtain ⟨p, hp, hq⟩ :=
        Scheme.Pullback.exists_preimage_pullback (f := f i) (g := f j) y z hzy.symm
      have he := SetLike.ext_iff.mp (hU i j) p
      change (pullback.fst (f i) (f j)) p ∈ U i ↔
        (pullback.snd (f i) (f j)) p ∈ U j at he
      exact he.mpr (hq ▸ hz) |> fun h => hp ▸ h
    · intro hy
      exact Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩
  refine ⟨W, hW, ?_⟩
  intro V hV
  change X.Opens at V
  ext x
  obtain ⟨i, y, rfl⟩ := hf.1 x
  have hv := SetLike.ext_iff.mp (hV i) y
  have hw := SetLike.ext_iff.mp (hW i) y
  exact hv.trans hw.symm

def opensSheaf (S : Scheme.{u}) :
    Sheaf (Scheme.fppfTopology.over S) (Type u) :=
  (Scheme.fppfTopology.overPullback (Type u) S).obj
    ⟨opensPresheaf, (isSheaf_iff_isSheaf_of_type _ _).mpr opens_isSheaf⟩

/-- The sections in the union of the images of the cocone legs cover every section locally. -/
lemma covering_of_colimit {C : Type (u + 1)} [Category.{u} C]
    (J : GrothendieckTopology C) [J.Subcanonical]
    {I : Type u} [SmallCategory I] (D : I ⥤ C) (c : Cocone (D ⋙ J.yoneda))
    (hc : IsColimit c) {X : C} (x : c.pt.obj.obj (op X)) :
    let G : Subfunctor c.pt.obj := ⨆ i, Subfunctor.range (c.ι.app i).hom
    G.sieveOfSection x ∈ J X := by
  dsimp only
  let G : Subfunctor c.pt.obj := ⨆ i, Subfunctor.range (c.ι.app i).hom
  let H := G.sheafify J
  let F' : Sheaf J (Type u) :=
    ⟨H.toFunctor, (isSheaf_iff_isSheaf_of_type _ _).mpr
      (G.sheafify_isSheaf ((isSheaf_iff_isSheaf_of_type _ _).mp c.pt.property))⟩
  let inclusion : F' ⟶ c.pt := ⟨H.ι⟩
  have : Mono inclusion :=
    (sheafToPresheaf J (Type u)).mono_of_mono_map (inferInstanceAs (Mono H.ι))
  let leg (i : I) : (D ⋙ J.yoneda).obj i ⟶ F' :=
    ⟨Subfunctor.lift (c.ι.app i).hom ((le_iSup _ i).trans (G.le_sheafify J))⟩
  have hleg (i : I) : leg i ≫ inclusion = c.ι.app i := by
    rfl
  let c' : Cocone (D ⋙ J.yoneda) :=
    ⟨F', ⟨leg, fun i j f => by
      apply (cancel_mono inclusion).mp
      change ((D ⋙ J.yoneda).map f ≫ leg j) ≫ inclusion = (leg i ≫ 𝟙 F') ≫ inclusion
      simpa only [Category.assoc, Category.id_comp, hleg] using c.w f⟩⟩
  have he : hc.desc c' ≫ inclusion = 𝟙 c.pt := by
    apply hc.hom_ext
    intro i
    rw [Category.comp_id, ← Category.assoc, hc.fac]
    exact hleg i
  have hx := congrArg (fun m : c.pt ⟶ c.pt => m.hom.app (op X) x) he
  change ((hc.desc c').hom.app (op X) x).1 = x at hx
  exact hx ▸ ((hc.desc c').hom.app (op X) x).2

abbrev testRing (A : Type u) : CommRingCat.{u} :=
  CommRingCat.of (MvPolynomial A ℚ)

/-- The origin and the points with exactly one coordinate set to one. -/
def testPoint {A : Type u} (a : Option A) : PrimeSpectrum (testRing A) := by
  classical
  exact PrimeSpectrum.comap (MvPolynomial.eval fun i : A => if some i = a then 1 else 0)
    ⟨⊥, Ideal.isPrime_bot⟩

open Classical in
lemma testPoint_basic {A : Type u} (a : Option A) (r : MvPolynomial A ℚ) :
    testPoint a ∈ PrimeSpectrum.basicOpen (R := testRing A) r ↔
      MvPolynomial.eval (fun i : A => if some i = a then 1 else 0) r ≠ 0 := by
  classical
  change (_ ∉ (Ideal.comap _ (⊥ : Ideal ℚ))) ↔ _
  simp

lemma testPoint_agree {A : Type u} {i : A} {r : MvPolynomial A ℚ} (hi : i ∉ r.vars) :
    testPoint (some i) ∈ PrimeSpectrum.basicOpen (R := testRing A) r ↔
      testPoint none ∈ PrimeSpectrum.basicOpen (R := testRing A) r := by
  classical
  rw [testPoint_basic, testPoint_basic]
  change MvPolynomial.eval₂Hom (RingHom.id ℚ) _ r ≠ 0 ↔
    MvPolynomial.eval₂Hom (RingHom.id ℚ) _ r ≠ 0
  have h₁ : ∀ j ∈ r.vars, (if some j = some i then (1 : ℚ) else 0) = 0 := by
    intro j hj
    have hj' : j ≠ i := fun e => hi (e ▸ hj)
    simp [hj']
  have h₂ : ∀ j ∈ r.vars, (if some j = none then (1 : ℚ) else 0) = 0 := by
    simp
  rw [MvPolynomial.eval₂Hom_eq_constantCoeff_of_vars _ h₁,
    MvPolynomial.eval₂Hom_eq_constantCoeff_of_vars _ h₂]

def testOpen (A : Type u) : Opens (PrimeSpectrum (testRing A)) :=
  ⨆ i : A, PrimeSpectrum.basicOpen (MvPolynomial.X i)

lemma testPoint_in_open {A : Type u} (i : A) :
    testPoint (some i) ∈ testOpen A := by
  classical
  apply (le_iSup (fun j : A => PrimeSpectrum.basicOpen (MvPolynomial.X j)) i)
  rw [testPoint_basic]
  simp

lemma testPoint_not_in_open (A : Type u) : testPoint (A := A) none ∉ testOpen A := by
  classical
  change testPoint (A := A) none ∉ (⨆ i : A, PrimeSpectrum.basicOpen (MvPolynomial.X i))
  rw [Opens.mem_iSup]
  rintro ⟨i, hi⟩
  rw [testPoint_basic] at hi
  simp at hi

lemma eventually_in_open {A : Type u} {V : Opens (PrimeSpectrum (testRing A))}
    (hV : testPoint none ∈ V) :
    {i | testPoint (some i) ∉ V}.Finite := by
  classical
  obtain ⟨_, ⟨r, rfl⟩, hr, hrV⟩ :=
    Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hV
  exact r.vars.finite_toSet.subset fun i hi => by
    by_contra hn
    exact hi (hrV ((testPoint_agree hn).mpr hr))

lemma finite_in_compact_open {A : Type u} {V : Opens (PrimeSpectrum (testRing A))}
    (hV : IsCompact (V : Set (PrimeSpectrum (testRing A))))
    (hV₀ : testPoint none ∉ V) :
    {i | testPoint (some i) ∈ V}.Finite := by
  classical
  obtain ⟨s, hs, hEq⟩ := (PrimeSpectrum.isBasis_basic_opens.isCompact_open_iff_eq_finite_iUnion
    PrimeSpectrum.basicOpen PrimeSpectrum.isCompact_basicOpen (V : Set (PrimeSpectrum (testRing A)))).mp
    ⟨hV, V.isOpen⟩
  have hfin (r : testRing A) (hr : r ∈ s) :
      {i | testPoint (some i) ∈ PrimeSpectrum.basicOpen r}.Finite := by
    apply r.vars.finite_toSet.subset
    intro i hi
    by_contra hn
    apply hV₀
    change testPoint none ∈ (V : Set (PrimeSpectrum (testRing A)))
    rw [hEq]
    exact Set.mem_iUnion₂.mpr ⟨r, hr, (testPoint_agree hn).mp hi⟩
  rw [show {i | testPoint (some i) ∈ V} =
    ⋃ r ∈ s, {i | testPoint (some i) ∈ PrimeSpectrum.basicOpen r} by
      ext i
      change testPoint (some i) ∈ (V : Set (PrimeSpectrum (testRing A))) ↔ _
      rw [hEq]
      rw [Set.mem_iUnion₂, Set.mem_iUnion₂]
      rfl]
  exact hs.biUnion hfin

lemma no_finite_cover {B T : Type u} (label : B ↪ T)
    (s : B → Set (Set (T × ℕ))) (hfin : ∀ b, (s b).Finite)
    (hcover : ∀ a, ∃ b, a ∈ s b) : False := by
  classical
  have henumerate (b : B) : ∃ g : ℕ → Set (T × ℕ), s b ⊆ Set.range g := by
    have : Finite (insert ∅ (s b) : Set (Set (T × ℕ))) := ((hfin b).insert _).to_subtype
    have : Nonempty (insert ∅ (s b) : Set (Set (T × ℕ))) := ⟨⟨∅, Set.mem_insert _ _⟩⟩
    obtain ⟨g, hg⟩ := exists_surjective_nat (insert ∅ (s b) : Set (Set (T × ℕ)))
    refine ⟨fun n => (g n).1, fun a ha => ?_⟩
    obtain ⟨n, hn⟩ := hg ⟨a, Set.mem_insert_of_mem _ ha⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  choose g hg using henumerate
  let j : B × ℕ → T × ℕ := fun p => (label p.1, p.2)
  have hj : Function.Injective j := by
    intro p q hpq
    exact Prod.ext (label.injective (congrArg Prod.fst hpq))
      (congrArg (fun t : T × ℕ => t.2) hpq)
  let f : T × ℕ → Set (T × ℕ) :=
    Function.extend j (fun p => g p.1 p.2) (fun _ => ∅)
  apply Function.cantor_surjective f
  intro a
  obtain ⟨b, hb⟩ := hcover a
  obtain ⟨n, hn⟩ := hg b hb
  exact ⟨j (b, n), (hj.extend_apply _ _ _).trans hn⟩

/-- A local generator near the origin can cover only a bounded family of coordinate points:
each basic open from the generator gives a compact open missing the origin. -/
lemma no_local_presentation {B : Type u} {V Y : Scheme.{u}}
    (f : V ⟶ Spec (testRing (Set (Option B × ℕ)))) (g : V ⟶ Y)
    (hopen : IsOpenMap f) {y : V} (hy : f y = testPoint none)
    (U W : Y.Opens) (hW : IsAffineOpen W) (hyW : g y ∈ W)
    (label : Γ(Y, W) ↪ B)
    (h : g ⁻¹ᵁ U = f ⁻¹ᵁ testOpen (Set (Option B × ℕ))) : False := by
  classical
  let A := Set (Option B × ℕ)
  let X := Spec (testRing A)
  obtain ⟨R, v, hv, ⟨z, hz⟩, hsub⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (U := g ⁻¹ᵁ W) hyW
  let b : Spec R ⟶ X := v ≫ f
  let k : Spec R ⟶ Y := v ≫ g
  have hb : IsOpenMap b := hopen.comp (v.isOpenMap)
  have hbz : b z = testPoint none := by
    change f (v z) = _
    rw [hz, hy]
  let V₀ : X.Opens := ⟨Set.range b, hb.isOpen_range⟩
  have h₀ : testPoint none ∈ V₀ := ⟨z, hbz⟩
  have hkW : k ⁻¹ᵁ W = ⊤ := by
    apply top_unique
    intro w _
    exact hsub ⟨w, rfl⟩
  have he (w : Spec R) : k w ∈ U ↔ b w ∈ testOpen A :=
    SetLike.ext_iff.mp h (v w)
  let Vᵣ (r : Γ(Y, W)) : X.Opens :=
    ⟨b '' (k ⁻¹ᵁ Y.basicOpen r : Set (Spec R)), hb _ (k ⁻¹ᵁ Y.basicOpen r).isOpen⟩
  have hcompact (r : Γ(Y, W)) : IsCompact (Vᵣ r : Set X) := by
    apply IsCompact.image _ b.continuous
    rw [Scheme.preimage_basicOpen]
    apply AlgebraicGeometry.isCompact_basicOpen
    rw [hkW]
    exact isCompact_univ
  let T := {r : Γ(Y, W) // Y.basicOpen r ≤ U}
  have hfinite (r : T) : {i : A | testPoint (some i) ∈ Vᵣ r.1}.Finite := by
    apply finite_in_compact_open (hcompact r.1)
    rintro ⟨w, hw, hp⟩
    exact testPoint_not_in_open A (hp ▸ (he w).mp (r.2 hw))
  let s : Option T → Set A := fun r =>
    match r with
    | none => {i | testPoint (some i) ∉ V₀}
    | some r => {i | testPoint (some i) ∈ Vᵣ r.1}
  let j : Option T ↪ Option B :=
    ⟨Option.map (fun r => label r.1), Option.map_injective
      (label.injective.comp Subtype.val_injective)⟩
  apply no_finite_cover j s
  · rintro (_ | r)
    · exact eventually_in_open h₀
    · exact hfinite r
  · intro i
    by_cases hi : testPoint (some i) ∈ V₀
    · obtain ⟨w, hw⟩ := hi
      have hmem : k w ∈ U := (he w).mpr (hw.symm ▸ testPoint_in_open i)
      have hmemW : k w ∈ W := hsub ⟨w, rfl⟩
      obtain ⟨r, hrU, hr⟩ := hW.exists_basicOpen_le ⟨k w, hmem⟩ hmemW
      exact ⟨some ⟨r, hrU⟩, w, hr, hw⟩
    · exact ⟨none, hi⟩

theorem opensSheaf_not_small (S : Scheme.{u}) (hS : IsTerminal S) :
    ¬ OMA.S_mo_362232.IsSmallSheaf (opensSheaf S) := by
  intro h
  obtain ⟨I, hI, D, c₀, hpt, ⟨hc₀⟩⟩ := h
  let J := Scheme.fppfTopology.over S
  let e : c₀.pt ≅ opensSheaf S := eqToIso hpt
  let c := c₀.extend e.hom
  have hc : IsColimit c := hc₀.extendIso e.hom
  let Y (j : I) : Scheme.{u} := (D.obj j).left
  let B : Type u := Σ j : I, Σ W : (Y j).Opens, Γ(Y j, W)
  let A := Set (Option B × ℕ)
  let X := Spec (testRing A)
  let Z : Over S := Over.mk (hS.from X)
  let G : Subfunctor (opensSheaf S).obj := ⨆ j, Subfunctor.range (c.ι.app j).hom
  let U : (opensSheaf S).obj.obj (op Z) := testOpen A
  have hcover : G.sieveOfSection U ∈ J Z := covering_of_colimit J D c hc U
  have hcover' := (Scheme.fppfTopology.mem_over_iff _).mp hcover
  have : Scheme.fppfPrecoverage.{u}.HasIsos := by
    constructor
    intro V W f hf
    exact Scheme.Hom.singleton_mem_fppfPrecoverage f
  obtain ⟨R, hR, hcover₀⟩ :=
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.mp hcover'
  obtain ⟨cover, rfl⟩ := Precoverage.mem_iff_exists_zeroHypercover.mp hR
  have hfamily := (Scheme.ofArrows_mem_precoverage_iff
    (P := (@Flat ⊓ @LocallyOfFinitePresentation))).mp cover.mem₀
  obtain ⟨i, y, hy⟩ := hfamily.1 (testPoint none)
  let f := cover.f i
  have hf := hfamily.2 i
  have : Flat f := hf.1
  have : LocallyOfFinitePresentation f := hf.2
  let Z' : Over S := Over.mk (f ≫ Z.hom)
  let a : Z' ⟶ Z := Over.homMk f
  have ha : G.sieveOfSection U a := (Sieve.overEquiv_iff _ _).mp (hcover₀ _ _ ⟨i⟩)
  change (opensSheaf S).obj.map a.op U ∈ G.obj (op Z') at ha
  dsimp only [G] at ha
  rw [Subfunctor.iSup_obj, Set.mem_iUnion] at ha
  obtain ⟨j, g, hg⟩ := ha
  let Wj : (Y j).Opens := J.yonedaEquiv (c.ι.app j)
  have he : g.left ⁻¹ᵁ Wj = f ⁻¹ᵁ testOpen A := by
    change (opensSheaf S).obj.map g.op Wj = _
    rw [← J.yonedaEquiv_symm_app_apply, show J.yonedaEquiv.symm Wj = c.ι.app j from
      J.yonedaEquiv.symm_apply_apply _]
    exact hg
  obtain ⟨W, hW, hgy, _⟩ := Opens.isBasis_iff_nbhd.mp (Y j).isBasis_affineOpens
    (show g.left y ∈ (⊤ : (Y j).Opens) from trivial)
  let label : Γ(Y j, W) ↪ B :=
    ⟨fun r => ⟨j, W, r⟩, fun r s h => by
      have h' : (⟨W, r⟩ : Σ V : (Y j).Opens, Γ(Y j, V)) = ⟨W, s⟩ :=
        @sigma_mk_injective I (fun k => Σ V : (Y k).Opens, Γ(Y k, V)) j _ _ h
      exact @sigma_mk_injective ((Y j).Opens) (fun V => Γ(Y j, V)) W _ _ h'⟩
  exact no_local_presentation f g.left f.isOpenMap hy Wj W hW hgy label he

/-- The small sheaves are exactly the sheafifications of small presheaves.
The presheaf colimit is computed objectwise. The universal arrow to the sheaf
formulates sheafification without requiring a choice of sheafification functor. -/
theorem small_iff_sheafification_of_small_presheaf {S : Scheme.{u}}
    (F : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    OMA.S_mo_362232.IsSmallSheaf F ↔
      ∃ (I : Type u) (_ : SmallCategory I) (D : I ⥤ Over S),
        let J := Scheme.fppfTopology.over S
        let K := (D ⋙ J.yoneda) ⋙ sheafToPresheaf J (Type u)
        ∃ η : colimit K ⟶ F.obj,
          ∀ G : Sheaf J (Type u),
            Function.Bijective (fun g : F ⟶ G => η ≫ g.hom) := by
  classical
  let J := Scheme.fppfTopology.over S
  let U := sheafToPresheaf J (Type u)
  constructor
  · rintro ⟨I, hI, D, c₀, hpt, ⟨hc₀⟩⟩
    let E := D ⋙ J.yoneda
    let K := E ⋙ U
    let e : c₀.pt ≅ F := eqToIso hpt
    let c : Cocone E := c₀.extend e.hom
    have hc : IsColimit c := hc₀.extendIso e.hom
    let η : colimit K ⟶ F.obj := colimit.desc K (U.mapCocone c)
    have hη (i : I) : colimit.ι K i ≫ η = (c.ι.app i).hom :=
      colimit.ι_desc (U.mapCocone c) i
    refine ⟨I, hI, D, η, fun G => ⟨?_, ?_⟩⟩
    · intro f g h
      apply hc.hom_ext
      intro i
      apply U.map_injective
      change (c.ι.app i).hom ≫ f.hom = (c.ι.app i).hom ≫ g.hom
      change η ≫ f.hom = η ≫ g.hom at h
      rw [← hη, Category.assoc, Category.assoc, h]
    · intro α
      let t := (colimit.cocone K).extend α
      let s : Cocone E := ⟨G, ⟨fun i => ⟨t.ι.app i⟩, fun i j f => by
        apply U.map_injective
        exact t.ι.naturality f⟩⟩
      refine ⟨hc.desc s, ?_⟩
      apply colimit.hom_ext
      intro i
      rw [← Category.assoc, hη]
      exact U.congr_map (hc.fac s i)
  · rintro ⟨I, hI, D, η, hη⟩
    let E := D ⋙ J.yoneda
    let K := E ⋙ U
    let t := (colimit.cocone K).extend η
    let c : Cocone E := ⟨F, ⟨fun i => ⟨t.ι.app i⟩, fun i j f => by
      apply U.map_injective
      exact t.ι.naturality f⟩⟩
    let desc (s : Cocone E) : F ⟶ s.pt :=
      ((hη s.pt).2 (colimit.desc K (U.mapCocone s))).choose
    have hdesc (s : Cocone E) :
        η ≫ (desc s).hom = colimit.desc K (U.mapCocone s) :=
      ((hη s.pt).2 (colimit.desc K (U.mapCocone s))).choose_spec
    refine ⟨I, hI, D, c, rfl, ⟨⟨desc, ?_, ?_⟩⟩⟩
    · intro s i
      apply U.map_injective
      change (colimit.ι K i ≫ η) ≫ (desc s).hom = (s.ι.app i).hom
      rw [Category.assoc, hdesc, colimit.ι_desc]
      rfl
    · intro s m hm
      apply (hη s.pt).1
      change η ≫ m.hom = η ≫ (desc s).hom
      rw [hdesc]
      apply colimit.hom_ext
      intro i
      rw [← Category.assoc, colimit.ι_desc]
      exact U.congr_map (hm i)

end

end OMA.P_mo_362232

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362232.main) := by
  intro h
  exact OMA.P_mo_362232.opensSheaf_not_small (⊤_ Scheme) terminalIsTerminal (h _ _)
