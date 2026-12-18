import OMAStatements.S_mo_160336

-- Problem: mo-160336
-- Credit: @apullin
-- The local splitting idea is described in The Stacks Project, Tag 04HM.

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

universe u

namespace OMA.MO160336

lemma locallyQuasiFinite_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    LocallyQuasiFinite f := by
  constructor
  intro U hU V hV e
  let φ := (f.appLE U V e).hom
  let := φ.toAlgebra
  have : Algebra.Etale Γ(Y, U) Γ(X, V) :=
    RingHom.etale_algebraMap.mp (f.etale_appLE hU hV e)
  exact RingHom.quasiFinite_algebraMap.mpr (by infer_instance)

lemma ncard_fiber_eq {X Y : Scheme.{u}} (f : X ⟶ Y) (t : Y) :
    (f ⁻¹' {t}).ncard = Nat.card (f.fiber t) :=
  (Nat.card_congr (f.fiberHomeo t).toEquiv).symm

lemma closed_count_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f] (t : Y) :
    OMA.S_mo_160336.NumberOfClosedPoints (f.fiber t) = (f ⁻¹' {t}).ncard := by
  change (closedPoints (f.fiber t)).ncard = _
  rw [closedPoints_eq_univ, Set.ncard_univ, ncard_fiber_eq]

lemma isEmpty_of_zero_fibers {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Etale f] [QuasiCompact f] [JacobsonSpace Y]
    (h : ∀ t : Y, IsClosed ({t} : Set Y) → (f ⁻¹' {t}).ncard = 0) : IsEmpty X := by
  have : LocallyQuasiFinite f := locallyQuasiFinite_of_etale f
  constructor
  intro x
  obtain ⟨_, ⟨⟨z, rfl⟩, hz⟩⟩ := nonempty_inter_closedPoints
    (show (Set.range f).Nonempty from ⟨f x, x, rfl⟩) f.isOpenMap.isOpen_range.isLocallyClosed
  have h0 := (Set.ncard_eq_zero (f.finite_preimage_singleton _) |>.mp (h _ hz))
  simpa [h0] using (show z ∈ f ⁻¹' {f z} from rfl)

lemma surjective_of_positive_fibers {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Etale f] [JacobsonSpace Y]
    (h : ∀ t : Y, IsClosed ({t} : Set Y) → (f ⁻¹' {t}).ncard ≠ 0) : Surjective f := by
  constructor
  intro t
  by_contra ht
  obtain ⟨y, hy, hy'⟩ := nonempty_inter_closedPoints
    (show (Set.range f)ᶜ.Nonempty from ⟨t, ht⟩) f.isOpenMap.isOpen_range.isClosed_compl.isLocallyClosed
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (h y hy')
  exact hy ⟨x, hx⟩

lemma ncard_fiber_pullback_of_closed {k : Type u} [Field k] [IsAlgClosed k]
    {X T Y : Scheme.{u}} (f : X ⟶ Y) (g : T ⟶ Y) (b : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType g] [LocallyOfFiniteType b] (t : T) (ht : IsClosed ({t} : Set T)) :
    (pullback.snd f g ⁻¹' {t}).ncard = (f ⁻¹' {g t}).ncard := by
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace b
  have hgt : IsClosed ({g t} : Set Y) := g.closePoints_subset_preimage_closedPoints ht
  let iT := Spec.map (residueFieldIsoBase (g ≫ b) t ht).inv
  let iY := Spec.map (residueFieldIsoBase b (g t) hgt).inv
  let r := Spec.map (g.residueFieldMap t)
  have hr : r ≫ iY = iT := by
    simp [r, iY, iT]
  have : IsIso (r ≫ iY) := hr.symm ▸ (inferInstance : IsIso iT)
  have hIso : IsIso r := (isIso_comp_right_iff r iY).mp ‹_›
  let c := isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback f g) t
  let e := @Scheme.Hom.homeomorph _ _ _ (c.isIso_fst_of_isIso hIso)
  rw [ncard_fiber_eq, ncard_fiber_eq]
  exact Nat.card_congr e.toEquiv

lemma ncard_fiber_remove_section {P X : Scheme.{u}} (p : P ⟶ X) [LocallyQuasiFinite p]
    [QuasiCompact p] (s : X ⟶ P) (hs : s ≫ p = 𝟙 X) (U : P.Opens)
    (hU : (U : Set P) = (Set.range s)ᶜ) (t : X) :
    ((U.ι ≫ p) ⁻¹' {t}).ncard + 1 = (p ⁻¹' {t}).ncard := by
  have hst (x : X) : p (s x) = x := by
    rw [← Scheme.Hom.comp_apply, hs]
    rfl
  have himage : U.ι '' ((U.ι ≫ p) ⁻¹' {t}) = (p ⁻¹' {t}) \ {s t} := by
    change U.ι '' (U.ι ⁻¹' (p ⁻¹' {t})) = _
    rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι, hU]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_sdiff]
    refine and_congr_right fun hx ↦ ?_
    constructor
    · intro h e
      exact h ⟨t, e.symm⟩
    · rintro h ⟨z, rfl⟩
      exact h (congrArg s ((hst z).symm.trans hx))
  rw [← Set.ncard_image_of_injective _ U.ι.isOpenEmbedding.injective, himage]
  exact Set.ncard_sdiff_singleton_add_one (show s t ∈ p ⁻¹' {t} from hst t)
    (p.finite_preimage_singleton t)

lemma universallyClosed_of_two_finite_maps {A B X Y : Scheme.{u}} (f : X ⟶ Y)
    (i : A ⟶ X) (j : B ⟶ X) [IsFinite (i ≫ f)] [IsFinite (j ≫ f)]
    (h : Set.range i ∪ Set.range j = Set.univ) : UniversallyClosed f := by
  let g := coprod.desc i j
  have : Surjective g := ⟨fun x ↦ by
    have hx : x ∈ Set.range i ∪ Set.range j := h.symm ▸ Set.mem_univ x
    rcases hx with (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨(coprod.inl : A ⟶ A ⨿ B) a,
        by simp only [← Scheme.Hom.comp_apply, g, coprod.inl_desc]⟩
    · exact ⟨(coprod.inr : B ⟶ A ⨿ B) b,
        by simp only [← Scheme.Hom.comp_apply, g, coprod.inr_desc]⟩⟩
  have : IsFinite (g ≫ f) := by
    change IsFinite (coprod.desc i j ≫ f)
    rw [coprod.desc_comp]
    infer_instance
  exact UniversallyClosed.of_comp_surjective g f

/-- A separated, quasi-compact étale map of constant closed fiber cardinality
    over an algebraically closed field is finite. -/
lemma isFinite_of_constant_fiber {k : Type u} [Field k] [IsAlgClosed k] (d : ℕ) :
    ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (b : Y ⟶ Spec (.of k))
      [LocallyOfFiniteType b] [Etale f] [IsSeparated f] [QuasiCompact f],
      (∀ t : Y, IsClosed ({t} : Set Y) → (f ⁻¹' {t}).ncard = d) → IsFinite f := by
  induction d with
  | zero =>
    intro X Y f b _ _ _ _ h
    have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace b
    have : IsEmpty X := isEmpty_of_zero_fibers f h
    infer_instance
  | succ d ih =>
    intro X Y f b _ _ _ _ h
    have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace b
    obtain ⟨hfFlat, hfUnram, _⟩ := Etale.iff_flat_and_formallyUnramified.mp ‹Etale f›
    have hfType : LocallyOfFiniteType f := by
      constructor
      intro U hU V hV e
      exact RingHom.FiniteType.of_finitePresentation
        (RingHom.Etale.iff_flat_and_formallyUnramified.mp (f.etale_appLE hU hV e)).2.2
    have hfSurj : Surjective f := surjective_of_positive_fibers f (fun t ht ↦ by simp [h t ht])
    -- Base change along f gives a diagonal section of the new projection.
    let p := pullback.snd f f
    let s := pullback.diagonal f
    have hs : s ≫ p = 𝟙 X := pullback.diagonal_snd f
    have hclosed : IsClosed (Set.range s) := s.isClosedEmbedding.isClosed_range
    have : IsOpenImmersion s := FormallyUnramified.isOpenImmersion_diagonal f
    have hopen : IsOpen (Set.range s) := IsOpenImmersion.isOpen_range s
    let U : (pullback f f).Opens := ⟨(Set.range s)ᶜ, hclosed.isOpen_compl⟩
    have hU : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion _ (by
      rw [Scheme.Opens.range_ι]
      exact hopen.isClosed_compl)
    let q := U.ι ≫ p
    have : Etale p := inferInstanceAs (Etale (pullback.snd f f))
    have hpSep : IsSeparated p := inferInstanceAs (IsSeparated (pullback.snd f f))
    have hpQC : QuasiCompact p := inferInstanceAs (QuasiCompact (pullback.snd f f))
    have : Etale q := Etale.etale_comp U.ι p
    have : IsSeparated q := MorphismProperty.comp_mem (@IsSeparated) U.ι p
      (IsSeparated.isSeparated_of_mono U.ι) hpSep
    have hιQC : QuasiCompact U.ι := ⟨fun _ _ hK ↦ hU.isClosedEmbedding.isCompact_preimage hK⟩
    have : QuasiCompact q := MorphismProperty.comp_mem (@QuasiCompact) U.ι p hιQC hpQC
    have : LocallyQuasiFinite p := locallyQuasiFinite_of_etale p
    -- Its clopen complement has one fewer point in each closed fiber.
    have : IsFinite q := ih q (f ≫ b) (fun t ht ↦ by
      have hcount := ncard_fiber_remove_section p s hs U rfl t
      have hbase : (p ⁻¹' {t}).ncard = (f ⁻¹' {f t}).ncard :=
        ncard_fiber_pullback_of_closed f f b t ht
      rw [hbase, h _ (f.closePoints_subset_preimage_closedPoints ht)] at hcount
      exact Nat.add_right_cancel hcount)
    have : IsFinite (s ≫ p) := hs.symm ▸ MorphismProperty.id_mem (@IsFinite) X
    have hp : UniversallyClosed p := universallyClosed_of_two_finite_maps p s U.ι (by
      rw [Scheme.Opens.range_ι]
      exact Set.union_compl_self _)
    -- Descend universal closedness along the faithfully flat f.
    have : UniversallyClosed f :=
      of_pullback_snd_of_descendsAlong (P := @UniversallyClosed)
        (Q := @AlgebraicGeometry.Surjective ⊓ @Flat ⊓ @QuasiCompact)
        (f := f) (g := f) ⟨⟨hfSurj, hfFlat⟩, ‹QuasiCompact f›⟩ hp
    have : IsProper f := ⟨⟩
    have : LocallyQuasiFinite f := locallyQuasiFinite_of_etale f
    exact IsFinite.of_isProper_of_locallyQuasiFinite f


private instance : CharZero (ULift.{u} ℚ) := ULift.ringEquiv.toRingHom.charZero

end OMA.MO160336

open OMA.MO160336

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160336.main) := by
  intro H
  obtain ⟨X, Y, x, y, f, _, _, _, _, _, _, _, _, heq, _, hn, d, hd⟩ :=
    H (AlgebraicClosure (ULift ℚ))
  have : IsSeparated (f ≫ y) := heq.symm ▸ (inferInstance : IsSeparated x)
  have : IsSeparated f := IsSeparated.of_comp f y
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian x
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace x
  have : IsNoetherian X := ⟨⟩
  have : LocallyQuasiFinite f := locallyQuasiFinite_of_etale f
  exact hn (isFinite_of_constant_fiber d f y (fun t ht ↦ (closed_count_eq f t).symm.trans (hd t ht)))
