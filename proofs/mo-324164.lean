import OMAStatements.S_mo_324164

-- Credit: @AgenticEdge-CA
-- Work over an affine étale cover of X. Its diagonal gives a point after
-- base change, so vanishing at the point can be tested on residue fields.

open AlgebraicGeometry CategoryTheory Limits TensorProduct

universe u

namespace GlobalDescent

-- Flat base change preserves the injection A/(I : a) → A/I given by multiplication by a.
private theorem dropFactor {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : f.Flat) (I : Ideal A) (a : A) (b : B)
    (h : f a * b ∈ I.map f) : b ∈ (I.colon {a}).map f := by
  let := f.toAlgebra
  let : Module.Flat A B := hf
  let J := I.colon {a}
  let g : (A ⧸ J) →ₗ[A] (A ⧸ I) :=
    Submodule.liftQ J ((LinearMap.lsmul A (A ⧸ I)).flip (Ideal.Quotient.mk I a)) (by
      intro r hr
      change Ideal.Quotient.mk I (r * a) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_colon_singleton.mp hr))
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (r * a) = 0 at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Submodule.mem_colon_singleton.mpr (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  change algebraMap A B a * b ∈ I.map (algebraMap A B) at h
  change b ∈ J.map (algebraMap A B)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B J).injective
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := B) g hg
  rw [map_zero, map_zero, Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk,
    LinearMap.rTensor_tmul]
  have e : g 1 = a • (1 : A ⧸ I) := by
    change Ideal.Quotient.mk I (1 * a) = Ideal.Quotient.mk I (a * 1)
    rw [one_mul, mul_one]
  rw [e]
  rw [TensorProduct.smul_tmul, Algebra.smul_def,
    ← Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]

private theorem carry {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : A →+* C} (r : B →+* C) (hr : ∀ x, r (f x) = g x)
    {I : Ideal A} {b : B} (h : b ∈ I.map f) : r b ∈ I.map g := by
  exact (Ideal.map_le_iff_le_comap.mpr (show I ≤ Ideal.comap f (Ideal.comap r (I.map g))
    from fun x hx => show r (f x) ∈ I.map g by rw [hr]; exact Ideal.mem_map_of_mem g hx)) h

-- Induct upwards on ideals. For a nonprime ideal use the two larger ideals I + (a) and I : a.
private theorem detect {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [IsNoetherianRing A] (f : A →+* B) (g : A →+* C) (hg : g.Flat)
    (r s : B →+* C) (e : B →+* A)
    (hr : ∀ x, r (f x) = g x) (hs : ∀ x, s (f x) = g x) (he : ∀ x, e (f x) = x)
    (test : ∀ (I : Ideal A), I.IsPrime → ∀ b, r b - s b ∈ I.map g → e b ∈ I → b ∈ I.map f)
    (I : Ideal A) (b : B) (h : r b - s b ∈ I.map g) (k : e b ∈ I) : b ∈ I.map f := by
  have wf : WellFounded ((· > ·) : Ideal A → Ideal A → Prop) := wellFounded_gt
  induction I using wf.induction generalizing b with
  | h I ih =>
    by_cases hp : I.IsPrime
    · exact test I hp b h k
    obtain rfl | ⟨a, ha, d, hd, had⟩ := Ideal.not_isPrime_iff.mp hp
    · rw [Ideal.map_top]
      exact Submodule.mem_top
    have hJ : I < I ⊔ Ideal.span {a} := left_lt_sup.mpr (mt I.span_singleton_le_iff_mem.mp ha)
    have hb := ih _ hJ b (Ideal.map_mono hJ.le h) (hJ.le k)
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton] at hb
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hy
    have hK : I < I.colon {a} := by
      refine lt_of_le_not_ge (fun t ht => Submodule.mem_colon_singleton.mpr
        (I.mul_mem_right a ht)) (fun hle => hd (hle ?_))
      exact Submodule.mem_colon_singleton.mpr (by rw [smul_eq_mul, mul_comm]; exact had)
    have hx' : e x ∈ I := by
      simpa using carry (g := RingHom.id A) e he hx
    rw [map_add, map_mul, he] at k
    rw [map_add, map_add, map_mul, map_mul, hr, hs, add_sub_add_comm, ← mul_sub] at h
    have hz := ih _ hK z (dropFactor g hg I a _
      ((I.map g).add_mem_iff_right ((I.map g).sub_mem (carry r hr hx) (carry s hs hx)) |>.mp h))
      (Submodule.mem_colon_singleton.mpr (by
        rw [smul_eq_mul, mul_comm]
        exact (I.add_mem_iff_right hx').mp k))
    refine (I.map f).add_mem hx ?_
    have le : (I.colon {a}).map f ≤ (I.map f).colon {f a} := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro t ht
      change f t ∈ (I.map f).colon {f a}
      rw [Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul]
      exact Ideal.mem_map_of_mem f (Submodule.mem_colon_singleton.mp ht)
    rw [mul_comm]
    exact Submodule.mem_colon_singleton.mp (le hz)

-- Flatness embeds B/IB in the corresponding fiber ring when the base maps to K with kernel I.
private theorem onFiber {A B K T : CommRingCat.{u}} (f : A ⟶ B) (hf : f.hom.Flat)
    (q : A ⟶ K) (i : B ⟶ T) (j : K ⟶ T) (hp : IsPushout f q i j)
    (I : Ideal A) (hk : RingHom.ker q.hom = I) (b : B) (hb : i b = 0) :
    b ∈ I.map f.hom := by
  let := f.hom.toAlgebra
  let := q.hom.toAlgebra
  have : Module.Flat A B := hf
  let l : (A ⧸ I) →ₗ[A] K := Submodule.liftQ I (Algebra.linearMap A K)
    (by intro x hx; exact (show x ∈ RingHom.ker q.hom by rwa [hk]))
  have hl : Function.Injective l := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← hk]
    exact hx
  change b ∈ I.map (algebraMap A B)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).injective
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := B) l hl
  rw [map_zero, map_zero, Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk,
    LinearMap.rTensor_tmul, show l 1 = 1 from map_one q.hom]
  let r : B ⟶ CommRingCat.of (K ⊗[A] B) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  let s : K ⟶ CommRingCat.of (K ⊗[A] B) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  have eq : f ≫ r = q ≫ s := (CommRingCat.isPushout_tensorProduct A K B).w.symm
  change r b = 0
  rw [← hp.inl_desc r s eq, CommRingCat.comp_apply, hb, map_zero]

private theorem testFiber {S V : Scheme.{u}} [IsAffine S] [IsAffine V] (p : V ⟶ S) [Flat p]
    (I : Ideal Γ(S, ⊤)) [I.IsPrime] (b : Γ(V, ⊤))
    (h : ∀ (K : Type u) [Field K] (t : Spec (.of K) ⟶ S),
      I ≤ RingHom.ker t.appTop.hom → (pullback.fst p t).appTop b = 0) :
    b ∈ I.map p.appTop.hom := by
  let K := I.ResidueField
  let q : Γ(S, ⊤) ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap _ K)
  let t := Spec.map q ≫ S.isoSpec.inv
  have eq : t.appTop = q ≫ (Scheme.ΓSpecIso _).inv := by
    have h' : S.isoSpec.inv.appTop = (Scheme.ΓSpecIso _).inv := by
      rw [← Iso.comp_hom_eq_id, ← Scheme.toSpecΓ_appTop, ← Scheme.Hom.comp_appTop]
      simp
    rw [Scheme.Hom.comp_appTop, h', Scheme.ΓSpecIso_inv_naturality]
  have hk : RingHom.ker t.appTop.hom = I := by
    ext x
    rw [RingHom.mem_ker, eq]
    change (Scheme.ΓSpecIso _).inv (q x) = 0 ↔ x ∈ I
    rw [map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).injective]
    exact Ideal.algebraMap_residueField_eq_zero
  exact onFiber p.appTop p.flat_appTop t.appTop _ _
    (isPushout_appTop_of_isPullback (.of_hasPullback p t)) I hk b (h K t hk.ge)

private theorem singletonTarget {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    [ConnectedSpace X] {T : Type u} [TopologicalSpace T] [T1Space T]
    (f : X → T) (hc : Continuous f) (hs : Function.Surjective f) : Subsingleton T := by
  have : Finite (irreducibleComponents X) := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let g : irreducibleComponents X → T := fun Z => f Z.property.1.genericPoint
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := hs y
    refine ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, ?_⟩
    exact ((IsIrreducible.isGenericPoint_genericPoint _ isClosed_irreducibleComponent
      |>.specializes mem_irreducibleComponent).map hc).eq
  have : Finite T := Finite.of_surjective g hg
  have : DiscreteTopology T := inferInstance
  have : ConnectedSpace T := hs.connectedSpace hc
  exact subsingleton_of_preconnected_totallyDisconnected

-- The spectrum of global sections is a connected image of Y with every point closed.
private theorem fieldSections {K : Type u} [Field K] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) [IsProper p] [Flat p] [GeometricallyConnected p]
    [GeometricallyReduced p] : IsField Γ(Y, ⊤) := by
  have : ConnectedSpace Y := GeometricallyConnected.connectedSpace_of_subsingleton p
  have : AlgebraicGeometry.IsReduced Y :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian p
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  have : AlgebraicGeometry.IsNoetherian Y := { __ := LocallyOfFiniteType.isLocallyNoetherian p }
  have : UniversallyClosed (Y.toSpecΓ ≫ Spec.map p.appTop) := by
    rw [← Scheme.toSpecΓ_naturality]
    infer_instance
  have : UniversallyClosed Y.toSpecΓ := .of_comp_of_isSeparated _ (Spec.map p.appTop)
  let := ((Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toMulEquiv.isField
    (Field.toIsField K)).toField
  have : T1Space (PrimeSpectrum Γ(Y, ⊤)) := by
    constructor
    intro x
    apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' _
      (isIntegral_appTop_of_universallyClosed p) _ inferInstance
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨Nonempty.some inferInstance, trivial⟩⟩
  apply PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp
  exact singletonTarget (T := PrimeSpectrum Γ(Y, ⊤)) Y.toSpecΓ
    Y.toSpecΓ.continuous Y.toSpecΓ.surjective

-- Represent a global section by a map to the affine line and use effective descent.
private theorem descendSection {U X : Scheme.{u}} (p : U ⟶ X) [EffectiveEpi p]
    (b : Γ(U, ⊤)) (h : (pullback.fst p p).appTop b = (pullback.snd p p).appTop b) :
    ∃ a : Γ(X, ⊤), p.appTop a = b := by
  let v := (AffineSpace.toSpecMvPolyIntEquiv (X := U) PUnit).symm (fun _ => b)
  have hv : ∀ i, AffineSpace.toSpecMvPolyIntEquiv PUnit v i = b := by
    intro i
    simp [v]
  have eq : pullback.fst p p ≫ v = pullback.snd p p ≫ v := by
    apply (AffineSpace.toSpecMvPolyIntEquiv PUnit).injective
    funext i
    rw [AffineSpace.toSpecMvPolyIntEquiv_comp, AffineSpace.toSpecMvPolyIntEquiv_comp, hv]
    exact h
  obtain ⟨w, hw⟩ := IsRegularEpi.exists_of_isKernelPair p (.of_hasPullback p) v eq
  refine ⟨AffineSpace.toSpecMvPolyIntEquiv PUnit w PUnit.unit, ?_⟩
  rw [← AffineSpace.toSpecMvPolyIntEquiv_comp, hw, hv]

private theorem injectSection {U X : Scheme.{u}} (p : U ⟶ X) [Epi p] :
    Function.Injective p.appTop := by
  intro a b h
  let E := AffineSpace.toSpecMvPolyIntEquiv (X := X) PUnit
  have eq : E.symm (fun _ => a) = E.symm (fun _ => b) := by
    rw [← cancel_epi p]
    apply (AffineSpace.toSpecMvPolyIntEquiv PUnit).injective
    funext i
    simp only [AffineSpace.toSpecMvPolyIntEquiv_comp, E, Equiv.apply_symm_apply]
    exact h
  exact congrFun (E.symm.injective eq) PUnit.unit

private theorem vanishAfterMap {S W T F : Scheme.{u}} (p : W ⟶ S) (t : F ⟶ S)
    (i : T ⟶ W) (j : T ⟶ F) (e : i ≫ p = j ≫ t)
    {I : Ideal Γ(S, ⊤)} (ht : I ≤ RingHom.ker t.appTop.hom)
    {x : Γ(W, ⊤)} (hx : x ∈ I.map p.appTop.hom) : i.appTop x = 0 := by
  have le : I.map p.appTop.hom ≤ RingHom.ker i.appTop.hom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change (i ≫ p).appTop a = 0
    rw [e, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    have hzero : t.appTop a = 0 := ht ha
    rw [hzero, map_zero]
  exact le hx

-- On a field fiber the overlap condition descends b to a global section.
-- Evaluation at the given point is injective since the global sections form a field.
private theorem fiberZero {S V Y : Scheme.{u}} (g : V ⟶ Y) (q : Y ⟶ S)
    [Flat g] [Surjective g] [QuasiCompact g]
    [IsProper q] [Flat q] [GeometricallyConnected q] [GeometricallyReduced q]
    (e : S ⟶ V) (he : e ≫ g ≫ q = 𝟙 _)
    (I : Ideal Γ(S, ⊤)) (b : Γ(V, ⊤))
    (h : (pullback.fst g g).appTop b - (pullback.snd g g).appTop b ∈
      I.map (pullback.fst g g ≫ g ≫ q).appTop.hom)
    (k : e.appTop b ∈ I)
    (K : Type u) [Field K] (t : Spec (.of K) ⟶ S)
    (ht : I ≤ RingHom.ker t.appTop.hom) :
    (pullback.fst (g ≫ q) t).appTop b = 0 := by
  let p := g ≫ q
  let u := pullback.fst p t
  let v := pullback.snd p t
  let m : pullback p t ⟶ pullback q t :=
    pullback.lift (u ≫ g) v (by rw [Category.assoc]; exact pullback.condition)
  have hm : m ≫ pullback.fst q t = u ≫ g := pullback.lift_fst _ _ _
  have hm' : m ≫ pullback.snd q t = v := pullback.lift_snd _ _ _
  have sq : IsPullback u m g (pullback.fst q t) := by
    refine IsPullback.of_bot ?_ hm.symm (.of_hasPullback q t)
    rw [hm']
    exact .of_hasPullback p t
  have : Flat m := MorphismProperty.of_isPullback sq (inferInstanceAs (Flat g))
  have : Surjective m := MorphismProperty.of_isPullback sq (inferInstanceAs (Surjective g))
  have : QuasiCompact m := MorphismProperty.of_isPullback sq (inferInstanceAs (QuasiCompact g))
  let r := pullback.fst m m
  let s := pullback.snd m m
  have rel : (r ≫ u) ≫ g = (s ≫ u) ≫ g := by
    rw [Category.assoc, Category.assoc, ← hm, ← Category.assoc, ← Category.assoc,
      show r ≫ m = s ≫ m from pullback.condition]
  let w := pullback.lift _ _ rel
  have hw : w ≫ pullback.fst g g = r ≫ u := pullback.lift_fst _ _ _
  have hw' : w ≫ pullback.snd g g = s ≫ u := pullback.lift_snd _ _ _
  have eq : r.appTop (u.appTop b) = s.appTop (u.appTop b) := by
    have fac : w ≫ pullback.fst g g ≫ g ≫ q = (r ≫ v) ≫ t := by
      rw [← Category.assoc, hw, Category.assoc, Category.assoc,
        show u ≫ g ≫ q = v ≫ t from pullback.condition]
    have hz := vanishAfterMap _ _ _ _ fac ht h
    rw [map_sub, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hw, hw', sub_eq_zero] at hz
    exact hz
  obtain ⟨a, ha⟩ := descendSection m (u.appTop b) eq
  let d : Spec (.of K) ⟶ pullback p t :=
    pullback.lift (t ≫ e) (𝟙 _) (by simp [p, he])
  have hd : d ≫ u = t ≫ e := pullback.lift_fst _ _ _
  have hz : (d ≫ m).appTop a = 0 := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ha, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, hd]
    exact ht k
  let := (fieldSections (pullback.snd q t)).toField
  have : Nontrivial Γ(Spec (.of K), ⊤) :=
    (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.injective.nontrivial
  have ha0 := (map_eq_zero_iff (d ≫ m).appTop.hom (d ≫ m).appTop.hom.injective).mp hz
  rw [ha0, map_zero] at ha
  exact ha.symm

-- Apply the ideal induction to the two restrictions on the overlap and the point evaluation.
private theorem pointed {S V Y : Scheme.{u}} [IsAffine S] [IsAffine V]
    [IsNoetherianRing Γ(S, ⊤)] (g : V ⟶ Y) (q : Y ⟶ S)
    [Flat g] [Surjective g] [IsProper q] [Flat q]
    [GeometricallyConnected q] [GeometricallyReduced q]
    (e : S ⟶ V) (he : e ≫ g ≫ q = 𝟙 _)
    (b : Γ(V, ⊤))
    (h : (pullback.fst g g).appTop b = (pullback.snd g g).appTop b)
    (k : e.appTop b = 0) : b = 0 := by
  have : IsAffineHom g := IsAffineHom.of_comp g q
  have : IsAffine (pullback g g) := inferInstance
  let r := pullback.fst g g
  let s := pullback.snd g g
  let p := g ≫ q
  have hs : s ≫ p = r ≫ p := by
    simp only [p, ← Category.assoc, show s ≫ g = r ≫ g from pullback.condition.symm]
  have hb : b ∈ (⊥ : Ideal Γ(S, ⊤)).map p.appTop.hom := by
    refine detect p.appTop.hom (r ≫ p).appTop.hom (r ≫ p).flat_appTop
      r.appTop.hom s.appTop.hom e.appTop.hom (fun _ => rfl) ?_ ?_ ?_ ⊥ b ?_ k
    · intro x
      change (s ≫ p).appTop x = (r ≫ p).appTop x
      rw [hs]
    · intro x
      change (e ≫ g ≫ q).appTop x = x
      rw [he]
      rfl
    · intro I hI z hz hze
      exact testFiber p I z (fiberZero g q e he I z hz hze)
    · change (pullback.fst g g).appTop b - (pullback.snd g g).appTop b ∈ _
      rw [h, sub_self]
      exact Ideal.zero_mem _
  rw [Ideal.map_bot] at hb
  exact hb

-- On U × U over the base, the two restrictions agree along the diagonal.
-- Apply the pointed case over U to their difference.
private theorem compatibility {A : CommRingCat.{u}} {X U : Scheme.{u}}
    (f : X ⟶ Spec A) [IsProper f] [Flat f] [GeometricallyConnected f] [GeometricallyReduced f]
    (u : U ⟶ X) [Flat u] [Surjective u] [IsAffine U] [IsNoetherianRing Γ(U, ⊤)]
    (a : Γ(X, ⊤)) :
    (pullback.fst (u ≫ f) (u ≫ f)).appTop (u.appTop a) =
      (pullback.snd (u ≫ f) (u ≫ f)).appTop (u.appTop a) := by
  let p := u ≫ f
  let l := pullback.fst p p
  let r := pullback.snd p p
  let q := pullback.snd f p
  let g : pullback p p ⟶ pullback f p := pullback.lift (l ≫ u) r
    (by rw [Category.assoc]; exact pullback.condition)
  have hg : g ≫ pullback.fst f p = l ≫ u := pullback.lift_fst _ _ _
  have hg' : g ≫ q = r := pullback.lift_snd _ _ _
  have sq : IsPullback l g u (pullback.fst f p) := by
    refine IsPullback.of_bot ?_ hg.symm (.of_hasPullback f p)
    rw [hg']
    exact .of_hasPullback p p
  have : Flat g := MorphismProperty.of_isPullback sq (inferInstanceAs (Flat u))
  have : Surjective g := MorphismProperty.of_isPullback sq (inferInstanceAs (Surjective u))
  let e := pullback.lift (𝟙 U) (𝟙 U) (show 𝟙 U ≫ p = 𝟙 U ≫ p from rfl)
  have el : e ≫ l = 𝟙 _ := pullback.lift_fst _ _ _
  have er : e ≫ r = 𝟙 _ := pullback.lift_snd _ _ _
  have key (z : Γ(pullback f p, ⊤)) :
      (pullback.fst g g).appTop (g.appTop z) = (pullback.snd g g).appTop (g.appTop z) := by
    change (pullback.fst g g ≫ g).appTop z = (pullback.snd g g ≫ g).appTop z
    rw [pullback.condition]
  apply sub_eq_zero.mp
  apply pointed g q e (by rw [hg', er])
  · rw [map_sub, map_sub]
    have h₁ := key ((pullback.fst f p).appTop a)
    have h₂ := key (q.appTop (u.appTop a))
    rw [show g.appTop ((pullback.fst f p).appTop a) =
      (g ≫ pullback.fst f p).appTop a from rfl, hg] at h₁
    rw [show g.appTop (q.appTop (u.appTop a)) = (g ≫ q).appTop (u.appTop a) from rfl,
      hg'] at h₂
    exact congrArg₂ (· - ·) h₁ h₂
  · rw [map_sub]
    change (e ≫ l).appTop (u.appTop a) - (e ≫ r).appTop (u.appTop a) = 0
    rw [el, er, sub_self]

private theorem descent {A : CommRingCat.{u}} [IsNoetherianRing ↑A]
    {X : Scheme.{u}} (f : X ⟶ Spec A) [IsProper f] [Flat f]
    [GeometricallyConnected f] [GeometricallyReduced f] :
    IsIso f.appTop := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨U, u, hu, hlu, hU⟩ := @Scheme.exists_hom_isAffine_of_isZariskiLocalAtSource
    (@Etale) X inferInstance
    (HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale) (Q := RingHom.Etale))
    (HasRingHomProperty.containsIdentities (P := @Etale) RingHom.Etale.containsIdentities)
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsNoetherianRing Γ(U, ⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top U⟩
  have : Epi f := Flat.epi_of_flat_of_surjective f
  have : Epi u := Flat.epi_of_flat_of_surjective u
  have : IsAffineHom u := IsAffineHom.of_comp u f
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨injectSection f, ?_⟩
  intro a
  obtain ⟨b, hb⟩ := descendSection (u ≫ f) (u.appTop a) (compatibility f u a)
  exact ⟨b, injectSection u hb⟩

end GlobalDescent

theorem OMA.solution : type_of% @OMA.S_mo_324164.main := by
  intro A _ X f hp hf hc hr
  have := GlobalDescent.descent f
  infer_instance
