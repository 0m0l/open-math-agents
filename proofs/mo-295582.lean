import OMAStatements.S_mo_295582

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace OMA.Mo295582Proof

open OMA.S_mo_295582

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

private lemma constants_spec (V : Variety K) :
    Spec.map (functionConstants V) = genericMorphism V ≫ V.π :=
  (Spec.map_surjective (genericMorphism V ≫ V.π)).choose_spec

private lemma generic_factor {X : Scheme.{u}}
    (p : Spec (CommRingCat.of F) ⟶ X) (x : X)
    (hx : p (IsLocalRing.closedPoint F) = x) :
    ∃ e : X.presheaf.stalk x ⟶ CommRingCat.of F,
      p = Spec.map e ≫ X.fromSpecStalk x := by
  subst x
  let E := SpecToEquivOfLocalRing X (CommRingCat.of F)
  refine ⟨(E p).2.1, ?_⟩
  exact (E.symm_apply_apply p).symm

private lemma factor_over (V : Variety K)
    (p : Spec (CommRingCat.of F) ⟶ V.X) :
    (p ≫ V.π = Spec.map (CommRingCat.ofHom (algebraMap K F)) ∧
        p (IsLocalRing.closedPoint (CommRingCat.of F)) = genericPoint V.X) ↔
      ∃ e : V.X.functionField ⟶ CommRingCat.of F,
        functionConstants V ≫ e = CommRingCat.ofHom (algebraMap K F) ∧
        p = Spec.map e ≫ genericMorphism V := by
  constructor
  · rintro ⟨hbase, hx⟩
    obtain ⟨e, he⟩ := generic_factor p (genericPoint V.X) hx
    change p = Spec.map e ≫ genericMorphism V at he
    refine ⟨e, Spec.map_injective ?_, he⟩
    rwa [Spec.map_comp, constants_spec, ← Category.assoc, ← he]
  · rintro ⟨e, he, rfl⟩
    constructor
    · rw [Category.assoc, ← constants_spec, ← Spec.map_comp, he]
    · erw [Scheme.Hom.comp_apply]
      have h : Spec.map e (IsLocalRing.closedPoint (CommRingCat.of F)) =
          IsLocalRing.closedPoint V.X.functionField :=
        @Subsingleton.elim (PrimeSpectrum V.X.functionField) inferInstance _ _
      exact (congrArg (genericMorphism V) h).trans Scheme.fromSpecStalk_closedPoint

private lemma subsingleton_of_dim (V : Variety K)
    (h : ¬ 0 < topologicalKrullDim V.X) : Subsingleton V.X := by
  have hm := Order.krullDim_nonpos_iff_forall_isMax.mp (le_of_not_gt h)
  let T : IrreducibleCloseds V.X :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
  have he (x : V.X) : x = genericPoint V.X := by
    let C : IrreducibleCloseds V.X :=
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hc : T ≤ C := hm C (show C ≤ T from Set.subset_univ _)
    have hx : IsGenericPoint x (Set.univ : Set V.X) :=
      isGenericPoint_def.mpr (Set.eq_univ_of_univ_subset hc)
    exact hx.eq (genericPoint_spec _)
  exact ⟨fun x y => (he x).trans (he y).symm⟩

private lemma iso_of_dim (V : Variety K)
    (h : ¬ 0 < topologicalKrullDim V.X) : IsIso V.π := by
  let : Subsingleton V.X := subsingleton_of_dim V h
  let : LocallyQuasiFinite V.π :=
    locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr
      fun _ => Set.Subsingleton.isDiscrete (fun _ _ _ _ => Subsingleton.elim _ _)
  let q := pullback.snd V.π V.π
  have : GeometricallyIntegral q := by dsimp [q]; infer_instance
  have : LocallyQuasiFinite q := by dsimp [q]; infer_instance
  have : IsIntegral (pullback V.π V.π) :=
    GeometricallyIntegral.isIntegral_of_subsingleton q
  have hdis : _root_.IsDiscrete (Set.univ : Set (↥(pullback V.π V.π))) := by
    have H := q.isDiscrete_preimage_singleton (genericPoint V.X)
    have hs : q ⁻¹' {genericPoint V.X} = Set.univ :=
      Set.eq_univ_of_univ_subset fun x _ => Subsingleton.elim (q x) _
    rwa [← hs]
  have hsub := hdis.subsingleton_of_isPreirreducible
    (IrreducibleSpace.isIrreducible_univ _).isPreirreducible
  have : Surjective (pullback.diagonal V.π) :=
    ⟨fun x => ⟨genericPoint V.X, hsub (Set.mem_univ _) (Set.mem_univ x)⟩⟩
  have : IsIso (pullback.diagonal V.π) :=
    isIso_of_isClosedImmersion_of_surjective _
  have : Mono V.π := (pullback.isIso_diagonal_iff _).mp inferInstance
  exact Flat.isIso_of_surjective_of_mono V.π

end OMA.Mo295582Proof

open OMA.S_mo_295582 OMA.Mo295582Proof in
theorem OMA.solution : type_of% @OMA.S_mo_295582.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ W
    classical
    let r := @WellOrderingRel (PositiveVariety K)
    let m := Ordinal.type r
    have h : 0 < m := by
      apply lt_of_le_of_ne (by simp)
      intro he
      exact (Ordinal.type_eq_zero_iff_isEmpty.mp he.symm).false W
    let e := (Ordinal.enum r).toEquiv
    let e' := e.trans (Equiv.swap (e ⟨0, h⟩) W)
    refine ⟨m, h, e', Equiv.swap_apply_left _ _, ?_⟩
    intro V
    constructor
    · rintro ⟨i, rfl⟩
      exact (e' i).2
    · intro hV
      obtain ⟨i, hi⟩ := e'.surjective ⟨V, hV⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  · intro K F _ _ _ V p
    exact factor_over V p
  · intro K F _ _ _ m listed hlisted V
    by_cases h : 0 < topologicalKrullDim V.X
    · obtain ⟨i, hi⟩ := listed.surjective ⟨V, h⟩
      have hex := hlisted i
      rw [hi] at hex
      obtain ⟨e, he⟩ := hex
      change functionConstants V ≫ e = _ at he
      refine ⟨⟨Spec.map e ≫ genericMorphism V, ?_⟩⟩
      rw [Category.assoc, ← constants_spec, ← Spec.map_comp, he]
    · have : IsIso V.π := iso_of_dim V h
      exact ⟨⟨Spec.map (CommRingCat.ofHom (algebraMap K F)) ≫ inv V.π, by simp⟩⟩
