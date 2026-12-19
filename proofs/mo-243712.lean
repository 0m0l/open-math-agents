import OMAStatements.S_mo_243712

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
universe u
namespace OMA.S_mo_243712

lemma reflectFactor {X Y : Scheme} (f : Y ⟶ X) (hf : Smooth f)
    (h : (inclusion X).IsRightAdjoint) :
    ∃ (P : Scheme) (p : P ⟶ X) (q : Y ⟶ P), Etale p ∧ q ≫ p = f ∧
      ∀ (E : Scheme) (e : E ⟶ X), Etale e → ∀ (g : Y ⟶ E), g ≫ e = f →
        ∃ u : P ⟶ E, q ≫ u = g := by
  let A : (smoothObjects X).FullSubcategory := ⟨Over.mk f, hf⟩
  let L := Functor.leftAdjoint (inclusion X)
  let adj : L ⊣ inclusion X := Adjunction.ofIsRightAdjoint (inclusion X)
  let B := (Scheme.Etale.forget X).obj (L.obj A)
  refine ⟨B.left, B.hom, (adj.unit.app A).hom.left, (L.obj A).prop, ?_, ?_⟩
  · exact Over.w (adj.unit.app A).hom
  · intro E e he g hg
    let C : X.Etale := ⟨Over.mk e, he⟩
    let m : A ⟶ (inclusion X).obj C := ⟨Over.homMk g hg⟩
    let u : L.obj A ⟶ C := (adj.homEquiv A C).symm m
    refine ⟨((Scheme.Etale.forget X).map u).left, ?_⟩
    have H := adj.homEquiv_unit A C u
    have H' : adj.homEquiv A C u = m := Equiv.apply_symm_apply _ _
    rw [H'] at H
    exact congrArg (fun k => k.hom.left) H.symm

lemma diagonalAux {X Y P Z : Scheme} (p : P ⟶ X) [Etale p]
    (f g : Y ⟶ P) (h : f ≫ p = g ≫ p) (z : Z ⟶ Y)
    (hz : z ≫ f = z ≫ g) (x : Z) :
    ∃ (k : Scheme) (u : k ⟶ Y), IsOpenImmersion u ∧ (Set.range u).Nonempty ∧ u ≫ f = u ≫ g := by
  let fg := pullback.lift f g h
  let D := pullback.diagonal p
  have : IsOpenImmersion D := by dsimp [D]; infer_instance
  let k : pullback fg D ⟶ Y := pullback.fst fg D
  let j : Z ⟶ pullback fg D := pullback.lift z (z ≫ f) (by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]
      simp only [fg, D, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc]
      simp only [fg, D, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id, hz])
  have e := pullback.condition (f := fg) (g := D)
  have e1 := congrArg (fun l => l ≫ pullback.fst p p) e
  have e2 := congrArg (fun l => l ≫ pullback.snd p p) e
  simp only [Category.assoc, fg, D, pullback.lift_fst, pullback.lift_snd,
    pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id] at e1 e2
  exact ⟨_, k, inferInstance, ⟨k (j x), j x, rfl⟩, e1.trans e2.symm⟩

lemma localAgreement {Y P Z : Scheme} [IrreducibleSpace Y] [IsReduced Y]
    (f g : Y ⟶ P) (z : Z ⟶ Y) [IsOpenImmersion z] (hz : (Set.range z).Nonempty)
    (heq : z ≫ f = z ≫ g) (y : Y) (hy : f y = g y) :
    ∃ V : Y.Opens, y ∈ V ∧ V.ι ≫ f = V.ι ≫ g := by
  obtain ⟨_, ⟨U₀, hU, rfl⟩, hUy, _⟩ := P.isBasis_affineOpens.exists_subset_of_mem_open (show f y ∈ (Set.univ : Set P) from trivial) isOpen_univ
  let U : P.Opens := U₀
  let V : Y.Opens := f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ U
  have hVy : y ∈ V := ⟨hUy, show g y ∈ U from hy ▸ hUy⟩
  have hf : Set.range (V.ι ≫ f) ⊆ Set.range U.ι := by
    rintro _ ⟨⟨v,hv⟩,rfl⟩
    exact ⟨⟨f v, hv.1⟩, rfl⟩
  have hg : Set.range (V.ι ≫ g) ⊆ Set.range U.ι := by
    rintro _ ⟨⟨v,hv⟩,rfl⟩
    exact ⟨⟨g v, hv.2⟩, rfl⟩
  let F := IsOpenImmersion.lift U.ι (V.ι ≫ f) hf
  let G := IsOpenImmersion.lift U.ι (V.ι ≫ g) hg
  let W := pullback.fst V.ι z
  have hW : IsDominant W := by
    constructor
    change Dense (Set.range (pullback.fst V.ι z))
    rw [IsOpenImmersion.range_pullbackFst z V.ι]
    exact (IsOpenImmersion.isOpen_range z).dense hz |>.preimage V.ι.isOpenEmbedding.isOpenMap
  have hAff : IsAffine U.toScheme := hU
  have eq : F = G := by
    apply ext_of_isDominant W
    apply (cancel_mono U.ι).mp
    change (pullback.fst V.ι z ≫ F) ≫ U.ι = (pullback.fst V.ι z ≫ G) ≫ U.ι
    simp only [Category.assoc, F, G, IsOpenImmersion.lift_fac]
    simp only [← Category.assoc]
    rw [pullback.condition, Category.assoc, Category.assoc, heq]
  refine ⟨V, hVy, ?_⟩
  calc
    V.ι ≫ f = F ≫ U.ι := (IsOpenImmersion.lift_fac _ _ _).symm
    _ = G ≫ U.ι := congrArg (· ≫ U.ι) eq
    _ = V.ι ≫ g := IsOpenImmersion.lift_fac _ _ _

lemma doubledAux {X : Scheme} (U : X.Opens) : ∃ (E : Scheme) (e : E ⟶ X) (l r : X ⟶ E),
    Etale e ∧ l ≫ e = 𝟙 X ∧ r ≫ e = 𝟙 X ∧ U.ι ≫ l = U.ι ≫ r ∧
    ∀ x : X, x ∉ U → l x ≠ r x := by
  let F := WidePushoutShape.wideSpan U.toScheme (fun _ : Bool => X) (fun _ => U.ι)
  letI : ∀ {i j : WidePushoutShape Bool} (f : i ⟶ j), IsOpenImmersion (F.map f) := by
    intro i j f
    change WidePushoutShape.Hom i j at f
    cases f with
    | id i => change IsOpenImmersion (F.map (𝟙 i)); rw [F.map_id]; infer_instance
    | init b => change IsOpenImmersion U.ι; infer_instance
  let E := colimit F
  let l : X ⟶ E := WidePushout.ι (fun _ : Bool => U.ι) false
  let r : X ⟶ E := WidePushout.ι (fun _ : Bool => U.ι) true
  let e : E ⟶ X := WidePushout.desc U.ι (fun _ : Bool => 𝟙 X) (fun _ => Category.comp_id _)
  have he (b : Bool) : colimit.ι F (some b) ≫ e = 𝟙 X := WidePushout.ι_desc _ _ _ _ b
  have he0 : colimit.ι F none ≫ e = U.ι := WidePushout.head_desc (B := U.toScheme) (fun _ : Bool => U.ι) _ _ _
  have hU0 : Etale U.ι := Etale.instOfIsOpenImmersion _
  have hid : Etale (𝟙 X) := Etale.instOfIsOpenImmersion _
  have hE : Etale e := by
    letI : IsZariskiLocalAtSource (fun {_ _} f => Etale f : MorphismProperty Scheme) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale) (Q := @RingHom.Etale)
    apply IsZariskiLocalAtSource.of_openCover (P := @Etale) (f := e) (Scheme.IsLocallyDirected.openCover F)
    intro i
    change Etale (colimit.ι F i ≫ e)
    cases i with
    | none => rw [he0]; exact hU0
    | some b => rw [he b]; exact hid
  refine ⟨E, e, l, r, hE, he false, he true, ?_, ?_⟩
  · exact (WidePushout.arrow_ι (fun _ : Bool => U.ι) false).trans (WidePushout.arrow_ι (fun _ : Bool => U.ι) true).symm
  · intro x hx h
    obtain ⟨k, f, g, z, hf, hg⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff F).1 h
    cases k with
    | none =>
      change WidePushoutShape.Hom none (some false) at f
      cases f
      change U.ι z = x at hf
      exact hx (hf ▸ (show U.ι z ∈ U from z.2))
    | some s =>
      change WidePushoutShape.Hom (some s) (some false) at f
      change WidePushoutShape.Hom (some s) (some true) at g
      cases f
      cases g

lemma doubledMapAux {X Y : Scheme} (f : Y ⟶ X) (U : X.Opens) (V : Bool → Y.Opens)
    (hV : ∀ y : Y, ∃ b, y ∈ V b)
    (hI : ∀ y : Y, y ∈ V false → y ∈ V true → f y ∈ U)
    (x y : Y) (hx : x ∈ V false) (hy : y ∈ V true)
    (hxy : f x = f y) (hxu : f x ∉ U) :
    ∃ (E : Scheme) (e : E ⟶ X) (g : Y ⟶ E), Etale e ∧ g ≫ e = f ∧ g x ≠ g y := by
  obtain ⟨E, e, l, r, he, hl, hr, hU, hsep⟩ := doubledAux U
  let cov : Y.OpenCover := {
    I₀ := Bool
    X := fun b => (V b).toScheme
    f := fun b => (V b).ι
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨?_, inferInstance⟩
      intro z
      obtain ⟨b, hb⟩ := hV z
      exact ⟨b, ⟨⟨z, hb⟩, rfl⟩⟩ }
  let s : Bool → (X ⟶ E) := fun b => if b then r else l
  let m (b : Bool) : cov.X b ⟶ E := (V b).ι ≫ f ≫ s b
  have compat (a b : Bool) : pullback.fst (cov.f a) (cov.f b) ≫ m a = pullback.snd (cov.f a) (cov.f b) ≫ m b := by
    let F := pullback.fst (V a).ι (V b).ι ≫ (V a).ι
    have hh : F = pullback.snd (V a).ι (V b).ι ≫ (V b).ι := pullback.condition
    change (pullback.fst (V a).ι (V b).ι) ≫ (V a).ι ≫ f ≫ s a = (pullback.snd (V a).ι (V b).ι) ≫ (V b).ι ≫ f ≫ s b
    rw [← Category.assoc, ← Category.assoc]
    change F ≫ f ≫ s a = (pullback.snd (V a).ι (V b).ι ≫ (V b).ι) ≫ f ≫ s b
    rw [← hh]
    by_cases hab : a = b
    · exact congrArg (fun k : X ⟶ E => F ≫ f ≫ k) (congrArg s hab)
    have hF : Set.range (F ≫ f) ⊆ Set.range U.ι := by
      rintro _ ⟨z, rfl⟩
      have h1 : F z ∈ V a := (pullback.fst (V a).ι (V b).ι z).2
      have h2 : F z ∈ V b := by rw [hh]; exact (pullback.snd (V a).ι (V b).ι z).2
      have h : f (F z) ∈ U := by cases a <;> cases b <;> simp_all
      exact ⟨⟨_, h⟩, rfl⟩
    rw [← Category.assoc, ← Category.assoc, ← IsOpenImmersion.lift_fac U.ι (F ≫ f) hF]
    simp only [Category.assoc]
    cases a <;> cases b <;> simp [s, hU]
  let g := cov.glueMorphisms m compat
  refine ⟨E, e, g, he, ?_, ?_⟩
  · apply cov.hom_ext
    intro b
    rw [Scheme.Cover.ι_glueMorphisms_assoc]
    cases b <;> simp [m, s, hl, hr, cov]
  · have H1 := congrArg (fun k : cov.X false ⟶ E => k ⟨x,hx⟩) (cov.ι_glueMorphisms m compat false)
    have H2 := congrArg (fun k : cov.X true ⟶ E => k ⟨y,hy⟩) (cov.ι_glueMorphisms m compat true)
    change g x = l (f x) at H1
    change g y = r (f y) at H2
    rw [H1, H2, ← hxy]
    exact hsep _ hxu

variable (K : Type*) [Field K]
abbrev R := MvPolynomial (Fin 2) K
abbrev B := MvPolynomial (Fin 3) K
noncomputable def d : B K := X 0 ^ 2 + X 1 * X 2
abbrev A := Localization.Away (d K)
noncomputable abbrev j : B K →+* A K := algebraMap _ _
noncomputable def fAlg : R K →ₐ[K] A K := aeval ![j K (d K), j K (X 1)]
noncomputable def family : Spec (CommRingCat.of (A K)) ⟶ Spec (CommRingCat.of (R K)) :=
  Spec.map (CommRingCat.ofHom (fAlg K).toRingHom)
lemma fX0 : fAlg K (X 0) = j K (d K) := by simp [fAlg]
lemma fX1 : fAlg K (X 1) = j K (X 1) := by simp [fAlg]
lemma fC (k : K) : fAlg K (C k) = j K (C k) := by simp [fAlg, IsScalarTower.algebraMap_apply K (B K) (A K)]

lemma finPres : (fAlg K).toRingHom.FinitePresentation := by
  apply RingHom.FinitePresentation.of_finiteType.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K (R K))
  have H : (fAlg K).toRingHom.comp (algebraMap K (R K)) = algebraMap K (A K) :=
    RingHom.ext (fun k => (fAlg K).commutes k)
  rw [H, RingHom.finiteType_algebraMap]
  have : Algebra.FinitePresentation (B K) (A K) := (Algebra.Smooth.of_isLocalization_Away (d K)).finitePresentation
  exact Algebra.FiniteType.trans (S := B K) inferInstance inferInstance

set_option maxHeartbeats 800000 in
lemma formallySmoothFamily [CharZero K] : (fAlg K).toRingHom.FormallySmooth := by
  letI : Algebra (R K) (A K) := (fAlg K).toRingHom.toAlgebra
  change Algebra.FormallySmooth (R K) (A K)
  apply Algebra.FormallySmooth.of_comp_surjective
  intro D _ _ I hI g
  let m := Ideal.Quotient.mk I
  let a := algebraMap (R K) D (X 0)
  let t := algebraMap (R K) D (X 1)
  let c := (algebraMap (R K) D).comp (C : K →+* R K)
  have hn (r : R K) : m (algebraMap (R K) D r) = g (fAlg K r) := (g.commutes r).symm
  have ha : m a = g (j K (d K)) := (hn _).trans (congrArg g (fX0 K))
  have ht : m t = g (j K (X 1)) := (hn _).trans (congrArg g (fX1 K))
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (g (j K (X 0)))
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (g (j K (X 2)))
  change m x = _ at hx
  change m y = _ at hy
  let w := x ^ 2 + t * y
  have hw : m w = m a := by
    rw [map_add, map_pow, map_mul, hx, ht, hy, ha]
    simp [d]
  have hwa : IsUnit w := by
    apply (IsNilpotent.isUnit_quotient_mk_iff (show IsNilpotent I from ⟨2,hI⟩)).mp
    rw [show m w = m a from hw, ha]
    exact (IsLocalization.Away.algebraMap_isUnit (d K)).map g
  let e := w - a
  have he : e ∈ I := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    rw [show m e = m w - m a from map_sub m _ _, hw, sub_self]
  have he2 : e * e = 0 := by
    have h : e * e ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul he he
    simpa [hI] using h
  obtain ⟨u, hu⟩ := hwa
  let h := c ((2 : K)⁻¹)
  have hh : h + h = 1 := by
    change c _ + c _ = 1
    rw [← map_add, ← map_one c]
    congr 1
    field_simp
    ring
  let ze := e * (↑u⁻¹ : D)
  let x' := x - x * h * ze
  let y' := y - y * ze
  have hze : ze * ze = 0 := by
    calc
      ze * ze = (↑u⁻¹ : D)^2 * (e * e) := by dsimp [ze]; ring
      _ = 0 := by rw [he2, mul_zero]
  have hzew : ze * w = e := by
    rw [← hu]
    simp [ze, mul_assoc]
  have hcorr : x'^2 + t * y' = a := by
    calc
      x'^2 + t * y' = w - ze * w + x^2 * h^2 * (ze * ze) := by
        dsimp [x', y', w]
        linear_combination (-(x^2 * ze)) * hh
      _ = a := by rw [hze, hzew]; simp [e]
  let b : B K →+* D := eval₂Hom c ![x',t,y']
  have hb : b (d K) = a := by simpa [b,d] using hcorr
  have hua : IsUnit a := by
    apply (IsNilpotent.isUnit_quotient_mk_iff (show IsNilpotent I from ⟨2,hI⟩)).mp
    rw [ha]
    exact (IsLocalization.Away.algebraMap_isUnit (d K)).map g
  let lift : A K →+* D := IsLocalization.Away.lift (d K) (hb ▸ hua)
  have hl (r : B K) : lift (j K r) = b r := IsLocalization.Away.lift_eq _ _ _
  have hcomm : lift.comp (fAlg K).toRingHom = algebraMap (R K) D := by
    apply MvPolynomial.ringHom_ext
    · intro k
      change lift (fAlg K (C k)) = algebraMap (R K) D (C k)
      rw [fC, hl]; simp [b, c]
    · intro i
      change lift (fAlg K (X i)) = algebraMap (R K) D (X i)
      fin_cases i <;> simp [fAlg, hl, b, hb, t, a]
  let G : A K →ₐ[R K] D := ⟨lift, fun r => RingHom.congr_fun hcomm r⟩
  refine ⟨G, ?_⟩
  suffices H : m.comp lift = g.toRingHom by ext r; exact RingHom.congr_fun H r
  apply IsLocalization.ringHom_ext (Submonoid.powers (d K))
  apply MvPolynomial.ringHom_ext
  · intro k
    change m (lift (j K (C k))) = g (j K (C k))
    rw [hl]
    have H := hn (C k)
    rw [fC] at H
    simpa [b, c] using H
  · intro i
    change m (lift (j K (X i))) = g (j K (X i))
    rw [hl]
    have hmz : m ze = 0 := by simp [ze, e, hw]
    fin_cases i <;> simp [b, x', y', hmz, hx, ht, hy]

lemma familySmooth [CharZero K] : Smooth (family K) :=
  (HasRingHomProperty.Spec_iff (P := @Smooth)).2
    (RingHom.smooth_def.2 ⟨formallySmoothFamily K, finPres K⟩)

lemma localizationDomainAux {R : Type*} [CommRing R] [IsDomain R] (r : R) (hr : r ≠ 0) : IsDomain (Localization.Away r) := by
  apply IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers r)
  rintro _ ⟨n,rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ hr)

lemma d_ne_zero : d K ≠ 0 := by
  intro h
  have H := congrArg (eval (![0,1,1] : Fin 3 → K)) h
  simp [d] at H

instance YDom : IsDomain (A K) := localizationDomainAux _ (d_ne_zero K)

noncomputable def involB : B K →ₐ[K] B K := aeval ![-X 0, X 1, X 2]
@[simp] lemma involB_d : involB K (d K) = d K := by simp [d,involB]
noncomputable def involA : A K →+* A K :=
  IsLocalization.Away.lift (d K) (g := (j K).comp (involB K).toRingHom)
    (by simpa using IsLocalization.Away.algebraMap_isUnit (S := A K) (d K))
@[simp] lemma involA_j (r : B K) : involA K (j K r) = j K (involB K r) := IsLocalization.Away.lift_eq _ _ _
noncomputable def invol : Spec (CommRingCat.of (A K)) ⟶ Spec (CommRingCat.of (A K)) :=
  Spec.map (CommRingCat.ofHom (involA K))
lemma invol_over : invol K ≫ family K = family K := by
  rw [invol, family, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro k
    change involA K (fAlg K (C k)) = fAlg K (C k)
    rw [fC, involA_j]; simp [involB]
  · intro i
    change involA K (fAlg K (X i)) = fAlg K (X i)
    fin_cases i
    · change involA K (fAlg K (X 0)) = fAlg K (X 0)
      rw [fX0, involA_j, involB_d]
    · change involA K (fAlg K (X 1)) = fAlg K (X 1)
      rw [fX1, involA_j]; simp [involB]

noncomputable def fixA : A K →+* K :=
  IsLocalization.Away.lift (d K) (g := eval ![0, 1, 1]) (by simp [d])
noncomputable def fixedMap : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (A K)) :=
  Spec.map (CommRingCat.ofHom (fixA K))
lemma fixed_eq : fixedMap K ≫ invol K = fixedMap K := by
  rw [fixedMap, invol, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (d K))
  apply MvPolynomial.ringHom_ext
  · intro k
    change fixA K (involA K (j K (C k))) = fixA K (j K (C k))
    simp [involB]
  · intro i
    change fixA K (involA K (j K (X i))) = fixA K (j K (X i))
    fin_cases i <;> simp [involB, fixA]

abbrev T := Localization.Away (Polynomial.X : Polynomial K)
noncomputable abbrev jt : Polynomial K →+* T K := algebraMap _ _
noncomputable def genA : A K →+* T K := IsLocalization.Away.lift (d K)
  (g := eval₂Hom ((jt K).comp Polynomial.C) ![jt K Polynomial.X, 0, 0])
  (by simpa [d] using (IsLocalization.Away.algebraMap_isUnit (S := T K) (Polynomial.X : Polynomial K)).pow 2)
noncomputable def genMap : Spec (CommRingCat.of (T K)) ⟶ Spec (CommRingCat.of (A K)) := Spec.map (CommRingCat.ofHom (genA K))
noncomputable def sigT : T K →+* T K := IsLocalization.Away.lift (Polynomial.X : Polynomial K)
  (g := Polynomial.eval₂RingHom ((jt K).comp Polynomial.C) (-jt K Polynomial.X))
  (by simpa using (IsLocalization.Away.algebraMap_isUnit (S := T K) (Polynomial.X : Polynomial K)).neg)

instance tDomain : IsDomain (T K) := localizationDomainAux _ Polynomial.X_ne_zero

lemma genA_comm : (genA K).comp (involA K) = (sigT K).comp (genA K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (d K))
  apply MvPolynomial.ringHom_ext
  · intro k
    change genA K (involA K (j K (C k))) = sigT K (genA K (j K (C k)))
    simp [genA, involB, sigT]
  · intro i
    change genA K (involA K (j K (X i))) = sigT K (genA K (j K (X i)))
    fin_cases i <;> simp [genA, involB, sigT]

lemma sigT_sq : (sigT K).comp (sigT K) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial K))
  apply Polynomial.ringHom_ext
  · intro k
    change sigT K (sigT K (jt K (Polynomial.C k))) = jt K (Polynomial.C k)
    simp [sigT]
  · change sigT K (sigT K (jt K Polynomial.X)) = jt K Polynomial.X
    simp [sigT]

noncomputable def botT : ↥(Spec (CommRingCat.of (T K))) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (T K))
lemma gen_fixed : invol K (genMap K (botT K)) = genMap K (botT K) := by
  change PrimeSpectrum.comap ((genA K).comp (involA K)) (botT K) = _
  rw [genA_comm]
  change PrimeSpectrum.comap (genA K) (PrimeSpectrum.comap (sigT K) (botT K)) = _
  congr 1
  ext r
  change sigT K r = 0 ↔ r = 0
  constructor
  · intro h
    have H := RingHom.congr_fun (sigT_sq K) r
    change sigT K (sigT K r) = r at H
    rw [h, map_zero] at H
    exact H.symm
  · intro h; rw [h,map_zero]

noncomputable def specA (b : K) (hb : b ≠ 0) : A K →+* K := IsLocalization.Away.lift (d K)
  (g := eval ![b, 0, 0]) (by simp [d, hb])
noncomputable def specPoint (b : K) (hb : b ≠ 0) : ↥(Spec (CommRingCat.of (A K))) :=
  (⟨RingHom.ker (specA K b hb), RingHom.ker_isPrime _⟩ : PrimeSpectrum (A K))
lemma specA_invol (b : K) (hb : b ≠ 0) : (specA K b hb).comp (involA K) = specA K (-b) (neg_ne_zero.mpr hb) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (d K))
  apply MvPolynomial.ringHom_ext
  · intro k
    change specA K b hb (involA K (j K (C k))) = specA K (-b) (neg_ne_zero.mpr hb) (j K (C k))
    simp [involB, specA]
  · intro i
    change specA K b hb (involA K (j K (X i))) = specA K (-b) (neg_ne_zero.mpr hb) (j K (X i))
    fin_cases i <;> simp [involB, specA]
lemma invol_specPoint (b : K) (hb : b ≠ 0) : invol K (specPoint K b hb) = specPoint K (-b) (neg_ne_zero.mpr hb) := by
  apply PrimeSpectrum.ext
  change RingHom.ker ((specA K b hb).comp (involA K)) = _
  rw [specA_invol]; rfl

noncomputable def specT (b : K) (hb : b ≠ 0) : T K →+* K := IsLocalization.Away.lift (Polynomial.X : Polynomial K)
  (g := Polynomial.evalRingHom b) (by simpa using isUnit_iff_ne_zero.mpr hb)

lemma genA_spec (b : K) (hb : b ≠ 0) : (specT K b hb).comp (genA K) = specA K b hb := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (d K))
  apply MvPolynomial.ringHom_ext
  · intro k
    change specT K b hb (genA K (j K (C k))) = specA K b hb (j K (C k))
    simp [genA, specA, specT]
  · intro i
    change specT K b hb (genA K (j K (X i))) = specA K b hb (j K (X i))
    fin_cases i <;> simp [genA, specA, specT]

lemma exists_eval_nonzero [Infinite K] (p : Polynomial K) (hp : p ≠ 0) : ∃ b : K, p.eval b ≠ 0 := by
  classical
  obtain ⟨b,hb⟩ := p.roots.toFinset.exists_notMem
  exact ⟨b, fun h => hb (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (show p.IsRoot b from h)))⟩

lemma near_gen [Infinite K] (W : (Spec (CommRingCat.of (A K))).Opens)
    (hW : genMap K (botT K) ∈ W) : ∃ (b : K) (hb : b ≠ 0), specPoint K b hb ∈ W := by
  have hh : botT K ∈ genMap K ⁻¹ᵁ W := hW
  obtain ⟨_, ⟨r,rfl⟩, hr, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hh (genMap K ⁻¹ᵁ W).2
  change r ≠ 0 at hr
  obtain ⟨⟨num,den⟩, H⟩ := IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial K)) r
  have hn : num ≠ 0 := by
    intro hz
    rw [hz,map_zero] at H
    exact hr ((mul_eq_zero.mp H).resolve_right (IsLocalization.map_units (T K) den).ne_zero)
  obtain ⟨b, hb'⟩ := exists_eval_nonzero K _ (mul_ne_zero Polynomial.X_ne_zero hn)
  rw [Polynomial.eval_mul, Polynomial.eval_X, mul_ne_zero_iff] at hb'
  refine ⟨b, hb'.1, ?_⟩
  have hm := congrArg (specT K b hb'.1) H
  have hr' : specT K b hb'.1 r ≠ 0 := by
    intro hz
    rw [map_mul, hz, zero_mul] at hm
    exact hb'.2 (by simpa [specT] using hm.symm)
  let t : ↥(Spec (CommRingCat.of (T K))) := (⟨RingHom.ker (specT K b hb'.1), RingHom.ker_isPrime _⟩ : PrimeSpectrum (T K))
  have hp : t ∈ PrimeSpectrum.basicOpen r := hr'
  have hk := hsub hp
  change genMap K t ∈ W at hk
  have Ht : genMap K t = specPoint K b hb'.1 := by
    apply PrimeSpectrum.ext
    change RingHom.ker ((specT K b hb'.1).comp (genA K)) = RingHom.ker (specA K b hb'.1)
    rw [genA_spec]
  exact Ht ▸ hk

lemma fieldHelper [CharZero K] (b : K) (hb : b ≠ 0) :
    ∃ (U : (Spec (CommRingCat.of (R K))).Opens) (V : Bool → (Spec (CommRingCat.of (A K))).Opens),
      (∀ y : ↥(Spec (CommRingCat.of (A K))), ∃ e, y ∈ V e) ∧
      (∀ y, y ∈ V false → y ∈ V true → family K y ∈ U) ∧
      specPoint K b hb ∈ V false ∧ specPoint K (-b) (neg_ne_zero.mpr hb) ∈ V true ∧
      family K (specPoint K b hb) = family K (specPoint K (-b) (neg_ne_zero.mpr hb)) ∧
      family K (specPoint K b hb) ∉ U := by
  let a : R K := X 0 - C (b^2)
  let t : R K := X 1
  let v : B K := X 0
  let s : B K := X 1
  let w : B K := X 2
  let U : (Spec (CommRingCat.of (R K))).Opens := PrimeSpectrum.basicOpen t ⊔ PrimeSpectrum.basicOpen a
  let V : Bool → (Spec (CommRingCat.of (A K))).Opens := fun e =>
    PrimeSpectrum.basicOpen (j K s) ⊔ PrimeSpectrum.basicOpen (j K (if e then v - C b else v + C b))
  refine ⟨U,V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ V false
    · exact ⟨false, hy⟩
    refine ⟨true, ?_⟩
    by_contra hz
    change ¬ (j K s ∉ y.asIdeal ∨ j K (v + C b) ∉ y.asIdeal) at hy
    change ¬ (j K s ∉ y.asIdeal ∨ j K (v - C b) ∉ y.asIdeal) at hz
    push Not at hy hz
    have H := y.asIdeal.sub_mem hy.2 hz.2
    rw [← map_sub, show v + C b - (v - C b) = C (2*b) by rw [map_mul,map_ofNat]; ring] at H
    have hu : IsUnit (j K (C (2*b))) := ((isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) hb)).map C).map (j K)
    exact y.isPrime.ne_top (y.asIdeal.eq_top_of_isUnit_mem H hu)
  · intro y hp hm
    change j K s ∉ y.asIdeal ∨ j K (v + C b) ∉ y.asIdeal at hp
    change j K s ∉ y.asIdeal ∨ j K (v - C b) ∉ y.asIdeal at hm
    change fAlg K t ∉ y.asIdeal ∨ fAlg K a ∉ y.asIdeal
    have ht : fAlg K t = j K s := fX1 K
    rw [ht]
    by_cases H : j K s ∈ y.asIdeal
    · right
      intro ha
      have ha' : fAlg K a = j K (d K - C (b^2)) := by
        change fAlg K (X 0 - C (b^2)) = _
        rw [map_sub, fX0, fC, map_sub]
      rw [ha'] at ha
      have hh := y.asIdeal.sub_mem ha (y.asIdeal.mul_mem_right (j K w) H)
      rw [← map_mul, ← map_sub, show d K - C (b^2) - s * w = (v + C b) * (v - C b) by simp [d,v,s,w]; ring, map_mul] at hh
      exact (y.isPrime.mem_or_mem hh).elim (hp.resolve_left (not_not_intro H)) (hm.resolve_left (not_not_intro H))
    · exact Or.inl H
  · right
    change specA K b hb (j K (v + C b)) ≠ 0
    simpa [specA,v, ← two_mul] using mul_ne_zero (show (2:K) ≠ 0 by norm_num) hb
  · right
    change specA K (-b) (neg_ne_zero.mpr hb) (j K (v - C b)) ≠ 0
    simp only [specA, IsLocalization.Away.lift_eq, v, map_sub, eval_X, eval_C, Matrix.cons_val_zero]
    intro h
    apply hb
    linear_combination -(1 / 2 : K) * h
  · have hn : -b ≠ 0 := neg_ne_zero.mpr hb
    have h : (specA K b hb).comp (fAlg K).toRingHom = (specA K (-b) hn).comp (fAlg K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change specA K b hb (fAlg K (C c)) = specA K (-b) hn (fAlg K (C c))
        rw [fC]; simp [specA]
      · intro i
        change specA K b hb (fAlg K (X i)) = specA K (-b) hn (fAlg K (X i))
        fin_cases i
        · change specA K b hb (fAlg K (X 0)) = specA K (-b) hn (fAlg K (X 0))
          rw [fX0]; simp only [specA, IsLocalization.Away.lift_eq]; simp [d]
        · change specA K b hb (fAlg K (X 1)) = specA K (-b) hn (fAlg K (X 1))
          rw [fX1]; simp [specA]
    apply PrimeSpectrum.ext
    show RingHom.ker ((specA K b hb).comp (fAlg K).toRingHom) = RingHom.ker ((specA K (-b) hn).comp (fAlg K).toRingHom)
    rw [h]
  · change ¬ (specA K b hb (fAlg K (X 1)) ≠ 0 ∨ specA K b hb (fAlg K (X 0 - C (b^2))) ≠ 0)
    rw [fX1, map_sub, fX0, fC]
    simp only [specA, map_sub, IsLocalization.Away.lift_eq]
    simp [d]

lemma noReflect [CharZero K] [Infinite K] : ¬ (inclusion (Spec (CommRingCat.of (R K)))).IsRightAdjoint := by
  intro H
  obtain ⟨P, p, q, hp, hpq, fac⟩ := reflectFactor (family K) (familySmooth K) H
  have hg : (invol K ≫ q) ≫ p = q ≫ p := by rw [Category.assoc, hpq, invol_over]
  have hz : fixedMap K ≫ q = fixedMap K ≫ (invol K ≫ q) := by rw [← Category.assoc, fixed_eq]
  let k : ↥(Spec (CommRingCat.of K)) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)
  obtain ⟨L, l, hl, hln, hlq⟩ := diagonalAux p q (invol K ≫ q) hg.symm (fixedMap K) hz k
  have hIrred : IrreducibleSpace ↥(Spec (CommRingCat.of (A K))) := by
    change IrreducibleSpace (PrimeSpectrum (A K))
    infer_instance
  have hRed : IsReduced (Spec (CommRingCat.of (A K))) := inferInstance
  have hy : q (genMap K (botT K)) = (invol K ≫ q) (genMap K (botT K)) :=
    congrArg q (gen_fixed K).symm
  obtain ⟨W, hW, eqW⟩ := localAgreement q (invol K ≫ q) l hln hlq _ hy
  obtain ⟨b, hb, hbw⟩ := near_gen K W hW
  have hEq := congrArg (fun m : W.toScheme ⟶ P => m ⟨specPoint K b hb, hbw⟩) eqW
  change q (specPoint K b hb) = q (invol K (specPoint K b hb)) at hEq
  rw [invol_specPoint] at hEq
  obtain ⟨U, V, hV, hI, hx, hy', hxy, hxu⟩ := fieldHelper K b hb
  obtain ⟨E, e, g, he, hg', hne⟩ := doubledMapAux (family K) U V hV hI _ _ hx hy' hxy hxu
  obtain ⟨u, hu⟩ := fac E e he g hg'
  apply hne
  rw [← hu]
  exact congrArg u hEq

instance liftedRatCharZero : CharZero (ULift.{u} ℚ) where
  cast_injective := by
    intro a b h
    exact Nat.cast_injective (R := ℚ) (congrArg ULift.down h)

end OMA.S_mo_243712

open OMA.S_mo_243712

theorem OMA.solution : type_of% @OMA.S_mo_243712.main := by
  intro h
  exact noReflect (ULift ℚ) (h _)
