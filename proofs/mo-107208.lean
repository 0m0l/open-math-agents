import OMAStatements.S_mo_107208

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open ComplexShape DerivedCategory

private lemma bluntInclusion
    {C I J : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]
    {c : ComplexShape I} {c' : ComplexShape J}
    (X : HomologicalComplex C c') (e : c.Embedding c') [e.IsTruncGE] :
    ∃ ι : X.stupidTrunc e ⟶ X,
      ∀ (k : I) (j : J) (h : e.f k = j), ι.f j = (X.stupidTruncXIso e h).hom := by
  classical
  let f (j : J) : (X.stupidTrunc e).X j ⟶ X.X j :=
    if h : ∃ k, e.f k = j then (X.stupidTruncXIso e h.choose_spec).hom else 0
  have hf (k : I) (j : J) (h : e.f k = j) : f j = (X.stupidTruncXIso e h).hom := by
    have hj : ∃ k, e.f k = j := ⟨k, h⟩
    have he : hj.choose = k := e.injective_f (hj.choose_spec.trans h.symm)
    simp only [f, dif_pos hj]
    subst k
    rfl
  refine ⟨{ f := f, comm' := ?_ }, hf⟩
  intro i j hij
  by_cases hi : ∃ k, e.f k = i
  · obtain ⟨a, rfl⟩ := hi
    obtain ⟨b, rfl⟩ := e.mem_next hij
    rw [hf a _ rfl, hf b _ rfl]
    have hom_eq (k : I) : (X.stupidTruncXIso e (rfl : e.f k = e.f k)).hom =
        ((X.restriction e).extendXIso e (rfl : e.f k = e.f k)).hom := by
      change _ ≫ 𝟙 _ = _
      exact Category.comp_id _
    rw [hom_eq a, hom_eq b]
    change _ ≫ _ = ((X.restriction e).extend e).d _ _ ≫ _
    rw [HomologicalComplex.extend_d_eq _ e rfl rfl]
    let E (k : I) : ((X.restriction e).extend e).X (e.f k) ≅ X.X (e.f k) :=
      (X.restriction e).extendXIso e rfl
    change (E a).hom ≫ X.d (e.f a) (e.f b) =
      ((E a).hom ≫ X.d (e.f a) (e.f b) ≫ (E b).inv) ≫ (E b).hom
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · exact (X.isZero_stupidTrunc_X e i (by simpa using hi)).eq_of_src _ _

private lemma bluntProjection
    {C I J : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]
    {c : ComplexShape I} {c' : ComplexShape J}
    (X : HomologicalComplex C c') (e : c.Embedding c') [e.IsTruncLE] :
    ∃ π : X ⟶ X.stupidTrunc e,
      ∀ (k : I) (j : J) (h : e.f k = j), π.f j = (X.stupidTruncXIso e h).inv := by
  have hl : e.HasLift (𝟙 (X.restriction e)) :=
    fun _ h _ _ ↦ h.false_of_isTruncLE.elim
  refine ⟨e.liftExtend _ hl, ?_⟩
  intro k j h
  subst j
  rw [e.liftExtend_f _ hl rfl]
  change 𝟙 _ ≫ 𝟙 _ ≫ _ = 𝟙 _ ≫ _
  simp only [Category.id_comp]

theorem OMA.solution : type_of% @OMA.S_mo_107208.main := by
  intro A B _ _ _ _ _ _ F _ _ RF _ _ α _ X _ q
  dsimp only
  obtain ⟨ι, hι⟩ := bluntInclusion X (embeddingUpIntGE (q : ℤ))
  obtain ⟨π, hπ⟩ := bluntProjection X (embeddingUpIntLE ((q : ℤ) - 1))
  refine ⟨ι, π, hι, hπ, ?_⟩
  -- In each degree, one truncation is zero and the other agrees with the original complex.
  have headZero (j : ℤ) (hj : (q : ℤ) ≤ j) :
      IsZero ((X.stupidTrunc (embeddingUpIntLE ((q : ℤ) - 1))).X j) :=
    X.isZero_stupidTrunc_X _ _ ((notMem_range_embeddingUpIntLE_iff _ _).2 (by omega))
  have tailZero (j : ℤ) (hj : j < (q : ℤ)) :
      IsZero ((X.stupidTrunc (embeddingUpIntGE (q : ℤ))).X j) :=
    X.isZero_stupidTrunc_X _ _ ((notMem_range_embeddingUpIntGE_iff _ _).2 hj)
  have hz : ι ≫ π = 0 := by
    ext j
    by_cases hj : (q : ℤ) ≤ j
    · exact (headZero j hj).eq_of_tgt _ _
    · exact (tailZero j (by omega)).eq_of_src _ _
  let S := ShortComplex.mk ι π hz
  have hS : S.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro j
    let Sj := S.map (HomologicalComplex.eval A (up ℤ) j)
    change Sj.ShortExact
    by_cases hj : (q : ℤ) ≤ j
    · have hm : ∃ k, (embeddingUpIntGE (q : ℤ)).f k = j := by
        by_contra! hm
        exact (not_lt_of_ge hj) ((notMem_range_embeddingUpIntGE_iff _ _).1 hm)
      obtain ⟨k, hk⟩ := hm
      have hi : IsIso Sj.f := by
        change IsIso (ι.f j)
        rw [hι k j hk]
        infer_instance
      have hz' : IsZero Sj.X₃ := headZero j hj
      exact ShortComplex.ShortExact.mk' ((Sj.exact_iff_epi (hz'.eq_zero_of_tgt _)).2 inferInstance)
        inferInstance (hz'.epi _)
    · have hm : ∃ k, (embeddingUpIntLE ((q : ℤ) - 1)).f k = j := by
        by_contra! hm
        have := (notMem_range_embeddingUpIntLE_iff _ _).1 hm
        omega
      obtain ⟨k, hk⟩ := hm
      have hi : IsIso Sj.g := by
        change IsIso (π.f j)
        rw [hπ k j hk]
        infer_instance
      have hz' : IsZero Sj.X₁ := tailZero j (by omega)
      exact ShortComplex.ShortExact.mk' ((Sj.exact_iff_mono (hz'.eq_zero_of_src _)).2 inferInstance)
        (hz'.mono _) inferInstance
  -- The short exact sequence gives a distinguished triangle preserved by the derived functor.
  let T := triangleOfSES hS
  exact ⟨(RF.mapTriangle.obj T).mor₃, RF.map_distinguished T (triangleOfSES_distinguished hS)⟩
