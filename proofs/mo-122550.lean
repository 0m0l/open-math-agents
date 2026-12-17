import OMAStatements.S_mo_122550

/-
Crux. For every X X' Z : Scheme.{u}, every f : X' ⟶ X with
LocallyOfFinitePresentation f, every closed immersion z : Z ⟶ X for which
pullback.fst z f is an isomorphism, and every point y of pullback f f with
(pullback.fst f f ≫ f) y ∈ Set.range z, there exist a scheme W : Scheme.{u}
and an open immersion w : W ⟶ pullback f f such that y ∈ Set.range w and
w ≫ pullback.fst f f = w ≫ pullback.snd f f.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open OMA.S_mo_122550
open scoped TensorProduct
universe u

-- Projecting the extended ideal onto the split kernel makes Nakayama applicable.
private theorem annihilates_split_kernel {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (s : B →ₐ[A] A) (I : Ideal A)
    (hfg : (RingHom.ker s.toRingHom).FG)
    (hle : RingHom.ker s.toRingHom ≤ I.map (algebraMap A B)) :
    ∃ r : B, r - 1 ∈ I.map (algebraMap A B) ∧
      ∀ x ∈ RingHom.ker s.toRingHom, r * x = 0 := by
  let J := RingHom.ker s.toRingHom
  let K := I.map (algebraMap A B)
  let δ : B →ₗ[A] B := LinearMap.id -
    (Algebra.linearMap A B).comp s.toLinearMap
  have hδ (x : B) : δ x ∈ J := by
    change s (x - algebraMap A B (s x)) = 0
    simp
  have hδJ (x : B) (hx : x ∈ J) : δ x = x := by
    change s x = 0 at hx
    simp [δ, hx]
  have hrange : LinearMap.range δ ≤ J.restrictScalars A := by
    rintro _ ⟨x, rfl⟩
    exact hδ x
  have hmap : Submodule.map δ (K.restrictScalars A) ≤ (K * J).restrictScalars A := by
    change Submodule.map δ ((I.map (algebraMap A B)).restrictScalars A) ≤ _
    rw [← Ideal.smul_top_eq_map, Submodule.map_smul'', Submodule.map_top,
      ← Ideal.smul_eq_mul, Ideal.smul_restrictScalars I J]
    exact smul_mono_right I hrange
  have H : J ≤ K • J := by
    intro x hx
    rw [smul_eq_mul]
    exact hmap ⟨x, hle hx, hδJ x hx⟩
  exact Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul K J hfg H

private theorem affine_equal_near_split_fiber {P V C : Scheme.{u}}
    [IsAffine P] [IsAffine V] [IsAffine C] (a b : P ⟶ V) (s : V ⟶ P) (i : C ⟶ V)
    [LocallyOfFinitePresentation a] [IsClosedImmersion i]
    (ha : s ≫ a = 𝟙 V) (hb : s ≫ b = 𝟙 V)
    (hf : ∀ {T : Scheme.{u}} (v : T ⟶ P) (c : T ⟶ C), v ≫ a = c ≫ i → v ≫ a ≫ s = v)
    {x : P} (hx : a x ∈ Set.range i) :
    ∃ (Q : Scheme.{u}) (q : Q ⟶ P), IsOpenImmersion q ∧ x ∈ Set.range q ∧ q ≫ a = q ≫ b := by
  let A := Γ(V, ⊤)
  let B := Γ(P, ⊤)
  let D := Γ(C, ⊤)
  let aR : A ⟶ B := a.appTop
  let bR : A ⟶ B := b.appTop
  let sR : B ⟶ A := s.appTop
  let iR : A ⟶ D := i.appTop
  letI : Algebra A B := aR.hom.toAlgebra
  have hs (x : A) : sR (aR x) = x := by
    have H : aR ≫ sR = 𝟙 A := by
      change a.appTop ≫ s.appTop = _
      rw [← Scheme.Hom.comp_appTop, ha]
      simp [A]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom H) x
  let sA : B →ₐ[A] A := ⟨sR.hom, hs⟩
  let I := RingHom.ker iR.hom
  let K := I.map (algebraMap A B)
  have hi : Function.Surjective iR.hom :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine i).2
  let m : A ⧸ I →+* B ⧸ K :=
    Ideal.quotientMap K (algebraMap A B) (Ideal.le_comap_map)
  let l : D ⟶ CommRingCat.of (B ⧸ K) :=
    CommRingCat.ofHom (m.comp (iR.hom.quotientKerEquivOfSurjective hi).symm.toRingHom)
  let k : B ⟶ CommRingCat.of (B ⧸ K) := CommRingCat.ofHom (Ideal.Quotient.mk K)
  have hcomm : iR ≫ l = aR ≫ k := by
    ext r
    change m ((iR.hom.quotientKerEquivOfSurjective hi).symm (iR r)) =
      Ideal.Quotient.mk K (algebraMap A B r)
    rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
    rfl
  -- Test the factorization on the spectrum of the quotient by the extended ideal.
  have H := hf (Spec.map k ≫ P.isoSpec.inv) (Spec.map l ≫ C.isoSpec.inv) (by
    rw [Category.assoc, Category.assoc, ← Scheme.isoSpec_inv_naturality,
      ← Scheme.isoSpec_inv_naturality, ← Category.assoc, ← Category.assoc,
      ← Spec.map_comp, ← Spec.map_comp, hcomm])
  have H' : sR ≫ aR ≫ k = k := by
    apply Spec.map_injective
    have e := congrArg (· ≫ P.isoSpec.hom) H
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at e
    rw [← Scheme.isoSpec_inv_naturality_assoc a, ← Scheme.isoSpec_inv_naturality_assoc s,
      Iso.inv_hom_id, Category.comp_id] at e
    simpa only [Spec.map_comp, Category.assoc] using e
  have hle : RingHom.ker sA.toRingHom ≤ K := by
    intro t ht
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom H') t
    change Ideal.Quotient.mk K (algebraMap A B (sR t)) = Ideal.Quotient.mk K t at h
    change sR t = 0 at ht
    simpa [ht] using h.symm
  have hfg : (RingHom.ker sA.toRingHom).FG := by
    haveI : Algebra.FinitePresentation A B := by
      rw [← RingHom.finitePresentation_algebraMap]
      exact a.finitePresentation_appTop
    exact Algebra.FinitePresentation.ker_fG_of_surjective sA (fun t ↦ ⟨aR t, hs t⟩)
  obtain ⟨r, hr, hann⟩ := annihilates_split_kernel sA I hfg hle
  let k' : B ⟶ CommRingCat.of (Localization.Away r) :=
    CommRingCat.ofHom (algebraMap B (Localization.Away r))
  let q := Spec.map k' ≫ P.isoSpec.inv
  refine ⟨_, q, inferInstance, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hx
    let x' : Spec B := P.isoSpec.hom x
    let y' : Spec D := C.isoSpec.hom y
    have hxy : Spec.map aR x' = Spec.map iR y' := by
      change (P.isoSpec.hom ≫ Spec.map aR) x = (C.isoSpec.hom ≫ Spec.map iR) y
      rw [Scheme.isoSpec_hom_naturality, Scheme.isoSpec_hom_naturality]
      exact congrArg V.isoSpec.hom hy.symm
    have hK : K ≤ x'.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      intro t ht
      change t ∈ (Spec.map aR x').asIdeal
      rw [hxy]
      change iR t ∈ y'.asIdeal
      change iR t = 0 at ht
      simp [ht]
    have hr' : r ∉ x'.asIdeal := by
      intro h
      have h1 := x'.asIdeal.sub_mem h (hK hr)
      rw [sub_sub_cancel] at h1
      exact x'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hmem : x' ∈ Set.range (Spec.map k') := by
      change x' ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away r)))
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
      exact hr'
    obtain ⟨t, ht⟩ := hmem
    exact ⟨t, by
      change P.isoSpec.inv (Spec.map k' t) = x
      rw [ht]
      exact congrArg (fun g : P ⟶ P ↦ g x) P.isoSpec.hom_inv_id⟩
  · have hR : aR ≫ k' = bR ≫ k' := by
      ext t
      refine (IsLocalization.eq_iff_exists (Submonoid.powers r) (Localization.Away r)).mpr
        ⟨⟨r, Submonoid.mem_powers _⟩, ?_⟩
      have ht : aR t - bR t ∈ RingHom.ker sA.toRingHom := by
        have H : bR ≫ sR = 𝟙 A := by
          change b.appTop ≫ s.appTop = _
          rw [← Scheme.Hom.comp_appTop, hb]
          simp [A]
        have ht' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom H) t
        change sR (bR t) = t at ht'
        change sR.hom (aR t - bR t) = 0
        rw [map_sub]
        change sR (aR t) - sR (bR t) = 0
        rw [hs, ht', sub_self]
      change r * aR t = r * bR t
      exact sub_eq_zero.mp (by simpa only [mul_sub] using hann _ ht)
    dsimp [q]
    rw [Category.assoc, Category.assoc, ← Scheme.isoSpec_inv_naturality,
      ← Scheme.isoSpec_inv_naturality, ← Category.assoc, ← Category.assoc,
      ← Spec.map_comp, ← Spec.map_comp, hR]

private theorem diagonal_near_closed {X X' Z : Scheme.{u}} (f : X' ⟶ X)
    [LocallyOfFinitePresentation f] (z : Z ⟶ X) [IsClosedImmersion z]
    [IsIso (pullback.fst z f)] (y : ↥(pullback f f))
    (hy : (pullback.fst f f ≫ f) y ∈ Set.range z) :
    ∃ (W : Scheme.{u}) (w : W ⟶ pullback f f), IsOpenImmersion w ∧
      y ∈ Set.range w ∧ w ≫ pullback.fst f f = w ≫ pullback.snd f f := by
  have uniq {T : Scheme.{u}} (a b : T ⟶ X') (c : T ⟶ Z)
      (ha : a ≫ f = c ≫ z) (hb : b ≫ f = c ≫ z) : a = b := by
    have H : pullback.lift c a ha.symm = pullback.lift c b hb.symm := by
      apply (cancel_mono (pullback.fst z f)).mp
      exact (pullback.lift_fst c a ha.symm).trans (pullback.lift_fst c b hb.symm).symm
    exact (pullback.lift_snd c a ha.symm).symm.trans
      ((congrArg (· ≫ pullback.snd z f) H).trans (pullback.lift_snd c b hb.symm))
  have hy' : y ∈ Set.range (pullback.fst (pullback.fst f f ≫ f) z) := by
    rw [Scheme.Pullback.range_fst]
    exact hy
  obtain ⟨t, rfl⟩ := hy'
  let e : pullback (pullback.fst f f ≫ f) z ⟶ pullback f f := pullback.fst _ _
  have hes : e ≫ pullback.fst f f = e ≫ pullback.snd f f := by
    apply uniq _ _ (pullback.snd (pullback.fst f f ≫ f) z)
    · simpa only [Category.assoc] using pullback.condition (f := pullback.fst f f ≫ f) (g := z)
    · rw [Category.assoc, ← pullback.condition (f := f) (g := f), ← Category.assoc]
      exact pullback.condition (f := pullback.fst f f ≫ f) (g := z)
  have hdiag : e ≫ pullback.fst f f ≫ pullback.diagonal f = e := by
    apply pullback.hom_ext
    · simp
    · simpa using hes
  let x : X' := pullback.fst f f (e t)
  have hxd : pullback.diagonal f x = e t := congrArg (fun k : pullback (pullback.fst f f ≫ f) z ⟶ pullback f f ↦ k t) hdiag
  have hx : f x ∈ Set.range z := hy
  obtain ⟨_, ⟨(U : X.Opens), hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨(V : X'.Opens), hV, rfl⟩, hxV, hVU : V ≤ f ⁻¹ᵁ U⟩ :=
    X'.isBasis_affineOpens.exists_subset_of_mem_open hxU (f ⁻¹ᵁ U).isOpen
  let g := f.resLE U V hVU
  have hg : g ≫ U.ι = V.ι ≫ f := f.resLE_comp_ι hVU
  let p : pullback g g ⟶ V.toScheme := pullback.fst g g
  let p' : pullback g g ⟶ V.toScheme := pullback.snd g g
  let j := pullback.map g g f f V.ι V.ι U.ι (f.resLE_comp_ι hVU) (f.resLE_comp_ι hVU)
  let c : pullback (V.ι ≫ f) z ⟶ V.toScheme := pullback.fst _ _
  haveI : IsAffine U.toScheme := hU
  haveI : IsAffine V.toScheme := hV
  haveI : LocallyOfFinitePresentation g :=
    inferInstanceAs (LocallyOfFinitePresentation (f.resLE U V hVU))
  haveI : IsAffine (pullback (V.ι ≫ f) z) :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine c).1
  have agree {T : Scheme.{u}} (v : T ⟶ pullback g g)
      (l : T ⟶ pullback (V.ι ≫ f) z) (h : v ≫ p = l ≫ c) :
      v ≫ p ≫ pullback.diagonal g = v := by
    have hp (l' : T ⟶ V.toScheme) (hh : l' ≫ g = (v ≫ p) ≫ g) :
        (l' ≫ V.ι) ≫ f = (l ≫ pullback.snd (V.ι ≫ f) z) ≫ z := by
      calc
        (l' ≫ V.ι) ≫ f = (l' ≫ g) ≫ U.ι := by
          simp only [Category.assoc, hg]
        _ = (l ≫ c) ≫ g ≫ U.ι := by rw [hh, h, Category.assoc]
        _ = (l ≫ pullback.snd (V.ι ≫ f) z) ≫ z := by
          simp only [Category.assoc, hg]
          rw [show c ≫ V.ι ≫ f = pullback.snd (V.ι ≫ f) z ≫ z from pullback.condition]
    have hv : v ≫ p = v ≫ p' := by
      apply (cancel_mono V.ι).mp
      exact uniq _ _ _ (hp _ rfl) (hp _ (by
        simp only [p, p', Category.assoc, pullback.condition]))
    apply pullback.hom_ext
    · simp [p]
    · simpa [p, p'] using hv
  let xV : ↥V.toScheme := ⟨x, hxV⟩
  have hxC : p (pullback.diagonal g xV) ∈ Set.range c := by
    change (pullback.diagonal g ≫ p) xV ∈ Set.range c
    rw [show pullback.diagonal g ≫ p = 𝟙 _ by simp [p], Scheme.Pullback.range_fst]
    exact hx
  obtain ⟨W, w, hw, ⟨v, hv⟩, he⟩ := affine_equal_near_split_fiber p p'
    (pullback.diagonal g) c (by simp [p]) (by simp [p']) agree hxC
  have hj₁ : j ≫ pullback.fst f f = p ≫ V.ι := pullback.lift_fst _ _ _
  have hj₂ : j ≫ pullback.snd f f = p' ≫ V.ι := pullback.lift_snd _ _ _
  have hj : pullback.diagonal g ≫ j = V.ι ≫ pullback.diagonal f := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hj₁, p, pullback.diagonal_fst_assoc,
        pullback.diagonal_fst, Category.id_comp, Category.comp_id]
    · simp only [Category.assoc, hj₂, p', pullback.diagonal_snd_assoc,
        pullback.diagonal_snd, Category.id_comp, Category.comp_id]
  refine ⟨W, w ≫ j, inferInstance, ⟨v, ?_⟩, ?_⟩
  · change j (w v) = e t
    rw [hv]
    exact (congrArg (fun k : V.toScheme ⟶ pullback f f ↦ k xV) hj).trans hxd
  · simpa only [Category.assoc, hj₁, hj₂] using congrArg (· ≫ V.ι) he

private noncomputable def freeAdj (X : Scheme.{u}) :=
  (AddCommGrpCat.adj.whiskerRight (Over X)ᵒᵖ).comp
    (sheafificationAdjunction (Scheme.fppfTopology.over X) AddCommGrpCat.{u + 1})

private noncomputable def sectionEquiv {X : Scheme.{u}} (T : Over X) (F : FppfAb X) :
    ((freeRepresentable X).obj T ⟶ F) ≃ ↥(F.obj.obj (op T)) :=
  ((freeAdj X).homEquiv (uliftYoneda.{u + 1}.obj T) F).trans uliftYonedaEquiv

private theorem sectionEquiv_precomp {X : Scheme.{u}} {T S : Over X} (b : S ⟶ T)
    {F : FppfAb X} (k : (freeRepresentable X).obj T ⟶ F) :
    sectionEquiv S F ((freeRepresentable X).map b ≫ k) =
      F.obj.map b.op (sectionEquiv T F k) := by
  change uliftYonedaEquiv.{u + 1} ((freeAdj X).homEquiv (uliftYoneda.{u + 1}.obj S) F
      ((freeRepresentable X).map b ≫ k)) = _
  erw [show (freeRepresentable X).map b =
    ((Functor.whiskeringRight (Over X)ᵒᵖ (Type (u + 1)) AddCommGrpCat.{u + 1}).obj AddCommGrpCat.free ⋙
      presheafToSheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u + 1}).map (uliftYoneda.{u + 1}.map b) from rfl,
    Adjunction.homEquiv_naturality_left]
  exact (uliftYonedaEquiv_naturality _ b.op).symm

private theorem sectionEquiv_comp {X : Scheme.{u}} {T : Over X}
    {F G : FppfAb X} (k : (freeRepresentable X).obj T ⟶ F) (h : F ⟶ G) :
    sectionEquiv T G (k ≫ h) = h.hom.app (op T) (sectionEquiv T F k) := by
  change uliftYonedaEquiv ((freeAdj X).homEquiv _ _ (k ≫ h)) = _
  erw [Adjunction.homEquiv_naturality_right, uliftYonedaEquiv_comp]

private theorem sectionEquiv_zero {X : Scheme.{u}} (T : Over X) (F : FppfAb X) :
    sectionEquiv T F 0 = 0 := by
  rw [← Category.id_comp (0 : (freeRepresentable X).obj T ⟶ F), sectionEquiv_comp]
  rfl

private abbrev SupportedSection {X : Scheme.{u}} {S T : Over X} (j : S ⟶ T) (F : FppfAb X) :=
  {x : ↥(F.obj.obj (op T)) // F.obj.map j.op x = 0}

-- The cokernel represents the sections that vanish on the specified open.
private noncomputable def supportSectionsEquiv {X : Scheme.{u}} {S T : Over X}
    (j : S ⟶ T) (F : FppfAb X) :
    (supportObject j ⟶ F) ≃ SupportedSection j F where
  toFun k := ⟨sectionEquiv T F (cokernel.π _ ≫ k), by
    rw [← sectionEquiv_precomp]
    erw [cokernel.condition_assoc, zero_comp, sectionEquiv_zero]⟩
  invFun x := cokernel.desc _ ((sectionEquiv T F).symm x.val) (by
    apply (sectionEquiv S F).injective
    rw [sectionEquiv_precomp, Equiv.apply_symm_apply, sectionEquiv_zero]
    exact x.property)
  left_inv k := by
    apply (cancel_epi (cokernel.π ((freeRepresentable X).map j))).mp
    rw [cokernel.π_desc, Equiv.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    change sectionEquiv T F (cokernel.π _ ≫ cokernel.desc _ _ _) = x.val
    rw [cokernel.π_desc, Equiv.apply_symm_apply]

private theorem supportSectionsEquiv_precomp {X : Scheme.{u}} {S T S' T' : Over X}
    (j' : S' ⟶ T') (j : S ⟶ T) (a : S' ⟶ S) (b : T' ⟶ T)
    (h : j' ≫ b = a ≫ j) (F : FppfAb X) (k : supportObject j ⟶ F) :
    (supportSectionsEquiv j' F (supportObjectMap j' j a b h ≫ k)).val =
      F.obj.map b.op (supportSectionsEquiv j F k).val := by
  change sectionEquiv T' F (cokernel.π _ ≫ supportObjectMap j' j a b h ≫ k) = _
  rw [supportObjectMap]
  erw [cokernel.π_desc_assoc, Category.assoc, sectionEquiv_precomp]
  rfl

private theorem supportMap_iso {X : Scheme.{u}} {S T S' T' : Over X}
    (j' : S' ⟶ T') (j : S ⟶ T) (a : S' ⟶ S) (b : T' ⟶ T)
    (h : j' ≫ b = a ≫ j)
    (H : ∀ F : FppfAb X,
      (∀ x y : SupportedSection j F, F.obj.map b.op x.val = F.obj.map b.op y.val → x = y) ∧
      ∀ x' : SupportedSection j' F, ∃ x : SupportedSection j F, F.obj.map b.op x.val = x'.val) :
    IsIso (supportObjectMap j' j a b h) := by
  apply isIso_of_coyoneda_map_bijective
  intro F
  change Function.Bijective (fun k : supportObject j ⟶ F ↦ supportObjectMap j' j a b h ≫ k)
  refine ⟨?_, ?_⟩
  · intro k l e
    apply (supportSectionsEquiv j F).injective
    apply (H F).1
    simpa only [← supportSectionsEquiv_precomp j' j a b h] using
      congrArg (fun v ↦ (supportSectionsEquiv j' F v).val) e
  · intro k
    obtain ⟨x, ex⟩ := (H F).2 (supportSectionsEquiv j' F k)
    refine ⟨(supportSectionsEquiv j F).symm x, ?_⟩
    apply (supportSectionsEquiv j' F).injective
    apply Subtype.ext
    simpa only [supportSectionsEquiv_precomp, Equiv.apply_symm_apply] using ex

private theorem supportRestriction_bijective {X : Scheme.{u}} {S T S' T' : Over X}
    (j' : S' ⟶ T') (j : S ⟶ T) (a : S' ⟶ S) (b : T' ⟶ T)
    (h : j' ≫ b = a ≫ j) [IsIso (supportObjectMap j' j a b h)] (F : FppfAb X) (i : ℕ) :
    Function.Bijective (supportRestriction j' j a b h F i) := by
  let m := supportObjectMap j' j a b h
  let g := (Ext.mk₀ (inv m)).precomp F (zero_add i)
  have hl : Function.LeftInverse g (supportRestriction j' j a b h F i) := by
    intro α
    change (Ext.mk₀ (inv m)).comp ((Ext.mk₀ m).comp α (zero_add i)) (zero_add i) = α
    rw [Ext.mk₀_comp_mk₀_assoc, IsIso.inv_hom_id, Ext.mk₀_id_comp]
  have hr : Function.RightInverse g (supportRestriction j' j a b h F i) := by
    intro α
    change (Ext.mk₀ m).comp ((Ext.mk₀ (inv m)).comp α (zero_add i)) (zero_add i) = α
    rw [Ext.mk₀_comp_mk₀_assoc, IsIso.hom_inv_id, Ext.mk₀_id_comp]
  exact ⟨hl.injective, hr.surjective⟩

private abbrev underlyingSheaf {X : Scheme.{u}} (F : FppfAb X) :
    (Over X)ᵒᵖ ⥤ Type (u + 1) := F.obj ⋙ forget _

private theorem fppf_isSheafFor {X : Scheme.{u}} (F : FppfAb X)
    {T : Over X} (R : Presieve T)
    (hR : R.map (Over.forget X) ∈ Scheme.fppfPrecoverage T.left) :
    R.IsSheafFor (underlyingSheaf F) := by
  rw [Presieve.isSheafFor_iff_generate]
  apply ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget _)).mp F.property).isSheafFor
  rw [Scheme.fppfTopology, over_toGrothendieck_eq_toGrothendieck_comap_forget]
  exact Precoverage.generate_mem_toGrothendieck hR

private theorem fppf_singleton {X : Scheme.{u}} (F : FppfAb X)
    {S T : Over X} (b : S ⟶ T)
    (hb : Presieve.singleton b.left ∈ Scheme.fppfPrecoverage T.left) :
    (Presieve.singleton b).IsSheafFor (underlyingSheaf F) := by
  apply fppf_isSheafFor
  rw [Presieve.map_singleton]
  exact hb

private theorem fppf_open_family {X P : Scheme.{u}} (F : FppfAb X)
    (d : P ⟶ X) {J : Type u} (W : J → Scheme.{u}) (w : ∀ j, W j ⟶ P)
    (hw : ∀ j, IsOpenImmersion (w j)) (hcov : ∀ y : P, ∃ j, y ∈ Set.range (w j)) :
    (Presieve.ofArrows (fun j ↦ Over.mk (w j ≫ d))
      (fun j ↦ (Over.homMk (w j) rfl : Over.mk (w j ≫ d) ⟶ Over.mk d))).IsSheafFor
        (underlyingSheaf F) := by
  apply fppf_isSheafFor
  rw [Presieve.map_ofArrows]
  change Presieve.ofArrows W w ∈ Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) P
  exact (Scheme.ofArrows_mem_precoverage_iff (P := @Flat ⊓ @LocallyOfFinitePresentation)
    (f := w)).mpr ⟨hcov, fun j ↦ by
      letI := hw j
      exact ⟨inferInstanceAs (Flat (w j)), inferInstanceAs (LocallyOfFinitePresentation (w j))⟩⟩

private theorem section_comp {X : Scheme.{u}} (F : FppfAb X) {S T V : Over X}
    (a : S ⟶ T) (b : T ⟶ V) (x : F.obj.obj (op V)) :
    F.obj.map (a ≫ b).op x = F.obj.map a.op (F.obj.map b.op x) := by
  rw [op_comp, F.obj.map_comp]
  rfl

set_option maxHeartbeats 1600000 in
private theorem supported_descent {X X' Z : Scheme.{u}} (f : X' ⟶ X)
    [Flat f] [LocallyOfFinitePresentation f] [Surjective f]
    (z : Z ⟶ X) [IsClosedImmersion z]
    (near : ∀ y : ↥(pullback f f), (pullback.fst f f ≫ f) y ∈ Set.range z →
      ∃ (W : Scheme.{u}) (w : W ⟶ pullback f f), IsOpenImmersion w ∧
        y ∈ Set.range w ∧ w ≫ pullback.fst f f = w ≫ pullback.snd f f)
    (F : FppfAb X) :
    let U := complement z
    let U' := f ⁻¹ᵁ U
    let T := Over.mk (𝟙 X)
    let T' := Over.mk f
    let S := Over.mk U.ι
    let S' := Over.mk (U'.ι ≫ f)
    let j : S ⟶ T := Over.homMk U.ι (Category.comp_id _)
    let j' : S' ⟶ T' := Over.homMk U'.ι rfl
    let a : S' ⟶ S := Over.homMk (f ∣_ U) (morphismRestrict_ι f U)
    let b : T' ⟶ T := Over.homMk f (Category.comp_id _)
    (∀ x y : SupportedSection j F, F.obj.map b.op x.val = F.obj.map b.op y.val → x = y) ∧
    ∀ x' : SupportedSection j' F, ∃ x : SupportedSection j F, F.obj.map b.op x.val = x'.val := by
  dsimp only
  let U := complement z
  let U' := f ⁻¹ᵁ U
  let T := Over.mk (𝟙 X)
  let T' := Over.mk f
  let S := Over.mk U.ι
  let S' := Over.mk (U'.ι ≫ f)
  let j : S ⟶ T := Over.homMk U.ι (Category.comp_id _)
  let j' : S' ⟶ T' := Over.homMk U'.ι rfl
  let a : S' ⟶ S := Over.homMk (f ∣_ U) (morphismRestrict_ι f U)
  let b : T' ⟶ T := Over.homMk f (Category.comp_id _)
  change (∀ x y : SupportedSection j F, F.obj.map b.op x.val = F.obj.map b.op y.val → x = y) ∧
    ∀ x' : SupportedSection j' F, ∃ x : SupportedSection j F, F.obj.map b.op x.val = x'.val
  have hb : (Presieve.singleton b).IsSheafFor (underlyingSheaf F) := by
    exact fppf_singleton F b f.singleton_mem_fppfPrecoverage
  have ha : (Presieve.singleton a).IsSheafFor (underlyingSheaf F) := by
    letI : Surjective (f ∣_ U) := by
      constructor
      intro y
      obtain ⟨t, ht⟩ := f.surjective (U.ι y)
      have htU : t ∈ U' := by
        change f t ∈ U
        rw [ht]
        exact y.property
      refine ⟨⟨t, htU⟩, Subtype.ext ?_⟩
      have e := congrArg (fun g : U'.toScheme ⟶ X ↦ g ⟨t, htU⟩)
        (morphismRestrict_ι f U)
      exact e.trans ht
    exact fppf_singleton F a (f ∣_ U).singleton_mem_fppfPrecoverage
  have hb_inj := Presieve.isSeparatedFor_singleton.mp hb.isSeparatedFor
  have ha_inj := Presieve.isSeparatedFor_singleton.mp ha.isSeparatedFor
  refine ⟨fun x y h ↦ Subtype.ext (hb_inj h), ?_⟩
  intro x'
  let P := pullback f f
  let p : P ⟶ X' := pullback.fst f f
  let q : P ⟶ X' := pullback.snd f f
  have hpq : p ≫ f = q ≫ f := pullback.condition
  let D : Over X := Over.mk (p ≫ f)
  let π₁ : D ⟶ T' := Over.homMk p rfl
  let π₂ : D ⟶ T' := Over.homMk q hpq.symm
  have localAgreement (W : Scheme.{u}) (w : W ⟶ P) :
      let r : Over.mk (w ≫ p ≫ f) ⟶ D := Over.homMk w rfl
      (w ≫ p = w ≫ q ∨
        (Set.range (w ≫ p) ⊆ Set.range U'.ι ∧ Set.range (w ≫ q) ⊆ Set.range U'.ι)) →
      F.obj.map r.op (F.obj.map π₁.op x'.val) =
        F.obj.map r.op (F.obj.map π₂.op x'.val) := by
    intro r hw
    rw [← section_comp, ← section_comp]
    rcases hw with eq | ⟨h₁, h₂⟩
    · have hπ : r ≫ π₁ = r ≫ π₂ := Over.OverMorphism.ext eq
      rw [hπ]
    · have vanishes (k : Over.mk (w ≫ p ≫ f) ⟶ T')
          (hk : Set.range k.left ⊆ Set.range U'.ι) : F.obj.map k.op x'.val = 0 := by
        let l := IsOpenImmersion.lift U'.ι k.left hk
        have hl : l ≫ U'.ι = k.left := IsOpenImmersion.lift_fac _ _ _
        let l' : Over.mk (w ≫ p ≫ f) ⟶ S' :=
          Over.homMk l (by
            change l ≫ U'.ι ≫ f = w ≫ p ≫ f
            exact (Category.assoc l U'.ι f).symm.trans
              ((congrArg (· ≫ f) hl).trans (Over.w k)))
        have e : l' ≫ j' = k := Over.OverMorphism.ext hl
        rw [← e, section_comp, x'.property, map_zero]
      exact (vanishes _ h₁).trans (vanishes _ h₂).symm
  -- Near the closed fiber the projections agree. Off it both restrictions vanish.
  have neighborhoods (y : ↥P) :
      ∃ (W : Scheme.{u}) (w : W ⟶ P), IsOpenImmersion w ∧ y ∈ Set.range w ∧
        (w ≫ p = w ≫ q ∨
          (Set.range (w ≫ p) ⊆ Set.range U'.ι ∧ Set.range (w ≫ q) ⊆ Set.range U'.ι)) := by
    by_cases hy : (p ≫ f) y ∈ Set.range z
    · obtain ⟨W, w, hw, hyw, he⟩ := near y hy
      exact ⟨W, w, hw, hyw, Or.inl he⟩
    · let E := (p ≫ f) ⁻¹ᵁ U
      refine ⟨E.toScheme, E.ι, inferInstance, ⟨⟨y, hy⟩, rfl⟩, Or.inr ⟨?_, ?_⟩⟩
      · rintro _ ⟨t, rfl⟩
        rw [Scheme.Opens.range_ι]
        exact t.property
      · rintro _ ⟨t, rfl⟩
        rw [Scheme.Opens.range_ι]
        change (q ≫ f) (E.ι t) ∈ U
        rw [← hpq]
        exact t.property
  choose W w hw hy h using neighborhoods
  let A (y : ↥P) : Over X := Over.mk (w y ≫ p ≫ f)
  let r (y : ↥P) : A y ⟶ D := Over.homMk (w y) rfl
  have hcover : (Presieve.ofArrows A r).IsSheafFor (underlyingSheaf F) := by
    exact fppf_open_family F (p ≫ f) W w hw (fun y ↦ ⟨y, hy y⟩)
  have heq : F.obj.map π₁.op x'.val = F.obj.map π₂.op x'.val := by
    apply hcover.isSeparatedFor.ext
    rintro _ _ ⟨y⟩
    exact localAgreement _ _ (h y)
  obtain ⟨x, hx, _⟩ := Presieve.isSheafFor_singleton.mp hb x'.val (by
    intro B t₁ t₂ ht
    have hc : t₁.left ≫ f = t₂.left ≫ f := congrArg (fun k : B ⟶ T ↦ k.left) ht
    let l : B ⟶ D := Over.homMk (pullback.lift t₁.left t₂.left hc) (by
      change pullback.lift t₁.left t₂.left hc ≫ pullback.fst f f ≫ f = B.hom
      rw [pullback.lift_fst_assoc]
      exact Over.w t₁)
    have h₁ : l ≫ π₁ = t₁ := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    have h₂ : l ≫ π₂ = t₂ := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
    change F.obj.map t₁.op x'.val = F.obj.map t₂.op x'.val
    rw [← h₁, ← h₂, section_comp, section_comp, heq])
  change F.obj.map b.op x = x'.val at hx
  have hvan : F.obj.map j.op x = 0 := by
    apply ha_inj
    change F.obj.map a.op (F.obj.map j.op x) = F.obj.map a.op 0
    have hsquare : a ≫ j = j' ≫ b := Over.OverMorphism.ext (morphismRestrict_ι f U)
    rw [← section_comp, hsquare, section_comp, hx, x'.property, map_zero]
  exact ⟨⟨x, hvan⟩, hx⟩

theorem OMA.solution : type_of% @OMA.S_mo_122550.main := by
  intro X X' Z f _ _ _ z _ _ _ F i
  unfold excisionMap
  dsimp only
  refine @supportRestriction_bijective _ _ _ _ _ _ _ _ _ _ ?_ F i
  apply supportMap_iso
  exact supported_descent f z (diagonal_near_closed f z)
