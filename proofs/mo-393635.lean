import OMAStatements.S_mo_393635

open CategoryTheory
open scoped BigOperators

namespace AlgebraicSimplex

universe u

abbrev CoordinateRing (m : ℕ) := MvPolynomial (Fin m) (ULift ℤ)

/-- Eliminate coordinate zero using the relation that all coordinates sum to one. -/
noncomputable def barycentric (m : ℕ) : Fin (m + 1) → CoordinateRing m :=
  Fin.cases (1 - ∑ j : Fin m, MvPolynomial.X j) MvPolynomial.X

@[simp] theorem sum_barycentric (m : ℕ) :
    ∑ j : Fin (m + 1), barycentric m j = 1 := by
  rw [Fin.sum_univ_succ]
  simp [barycentric]

/-- Pulling back a vertex coordinate adds the coordinates in its fiber. -/
noncomputable def fiberCoordinate {m n : ℕ}
    (f : Fin (m + 1) → Fin (n + 1)) (i : Fin (n + 1)) : CoordinateRing m :=
  ∑ j : Fin (m + 1), if f j = i then barycentric m j else 0

@[simp] theorem sum_fiberCoordinate {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    ∑ i : Fin (n + 1), fiberCoordinate f i = 1 := by
  unfold fiberCoordinate
  rw [Finset.sum_comm]
  simp

noncomputable def pullback {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    CoordinateRing n →+* CoordinateRing m :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => fiberCoordinate f j.succ)

@[simp] theorem pullback_barycentric {m n : ℕ}
    (f : Fin (m + 1) → Fin (n + 1)) (i : Fin (n + 1)) :
    pullback f (barycentric n i) = fiberCoordinate f i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have total := sum_fiberCoordinate f
    rw [Fin.sum_univ_succ] at total
    simp [barycentric, pullback, map_sum]
    exact sub_eq_of_eq_add total.symm
  · simp [barycentric, pullback]

@[simp] theorem fiberCoordinate_id (m : ℕ) (i : Fin (m + 1)) :
    fiberCoordinate id i = barycentric m i := by
  simp [fiberCoordinate]

@[simp] theorem pullback_id (m : ℕ) : pullback (m := m) id = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [pullback]
  · intro j
    simpa [barycentric] using pullback_barycentric (m := m) id j.succ

theorem pullback_fiberCoordinate {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (g : Fin (m + 1) → Fin (n + 1)) (i : Fin (n + 1)) :
    pullback f (fiberCoordinate g i) = fiberCoordinate (g ∘ f) i := by
  simp only [fiberCoordinate, map_sum, apply_ite (pullback f), map_zero, pullback_barycentric]
  rw [show (∑ k : Fin (m + 1), if g k = i then
      (∑ j : Fin (l + 1), if f j = k then barycentric l j else 0) else 0) =
      (∑ k : Fin (m + 1), ∑ j : Fin (l + 1),
        if g k = i then if f j = k then barycentric l j else 0 else 0) by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : g k = i <;> simp [h]]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (∑ k : Fin (m + 1),
      if g k = i then if f j = k then barycentric l j else 0 else 0) =
      (∑ k : Fin (m + 1), if f j = k then
        (if g k = i then barycentric l j else 0) else 0) by
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : f j = k <;> simp [h]]
  simp

theorem pullback_comp {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (g : Fin (m + 1) → Fin (n + 1)) :
    pullback (g ∘ f) = (pullback f).comp (pullback g) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [pullback]
  · intro j
    simpa [barycentric, pullback, RingHom.comp_apply] using
      (pullback_fiberCoordinate f g j.succ).symm

/-- The simplex operators act contravariantly on the affine coordinate rings. -/
noncomputable def coordinateRings : SimplexCategoryᵒᵖ ⥤ CommRingCat where
  obj m := CommRingCat.of (CoordinateRing m.unop.len)
  map f := CommRingCat.ofHom (pullback f.unop.toOrderHom)
  map_id m := by
    change CommRingCat.ofHom (pullback (m := m.unop.len) id) = _
    rw [pullback_id]
    rfl
  map_comp f g := by
    change CommRingCat.ofHom (pullback (f.unop.toOrderHom ∘ g.unop.toOrderHom)) = _
    rw [pullback_comp]
    rfl

noncomputable def schemes : SimplexCategory ⥤ AlgebraicGeometry.Scheme :=
  coordinateRings.rightOp ⋙ AlgebraicGeometry.Scheme.Spec

/-- A tuple summing to one lands in the boundary precisely when it lands in some facet. -/
theorem boundary_iff {m k : ℕ} (coordinates : Fin k → CoordinateRing.{u} m) :
    (∏ i, coordinates i) = 0 ↔ ∃ i, coordinates i = 0 := by
  let : IsDomain (ULift.{u} ℤ) := ULift.ringEquiv.injective.isDomain _
  rw [Finset.prod_eq_zero_iff]
  simp

noncomputable def boundaryIdeal (n : ℕ) : Ideal (CoordinateRing.{u} n) :=
  Ideal.span {∏ i : Fin (n + 1), barycentric n i}

abbrev BoundaryRing (n : ℕ) := CoordinateRing.{u} n ⧸ boundaryIdeal n

noncomputable def boundaryScheme (n : ℕ) : AlgebraicGeometry.Scheme.{u} :=
  AlgebraicGeometry.Scheme.Spec.obj (Opposite.op (CommRingCat.of (BoundaryRing.{u} n)))

noncomputable def boundaryCoordinate (n : ℕ) (i : Fin (n + 1)) : BoundaryRing.{u} n :=
  Ideal.Quotient.mk (boundaryIdeal n) (barycentric n i)

@[simp] theorem sum_boundaryCoordinate (n : ℕ) :
    ∑ i, boundaryCoordinate n i = (1 : BoundaryRing.{u} n) := by
  simp [boundaryCoordinate, ← map_sum]

@[simp] theorem prod_boundaryCoordinate (n : ℕ) :
    ∏ i, boundaryCoordinate n i = (0 : BoundaryRing.{u} n) := by
  simp only [boundaryCoordinate]
  rw [← map_prod, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

abbrev BoundaryTuple (m n : ℕ) :=
  {a : Fin (n + 1) → CoordinateRing.{u} m // (∑ i, a i) = 1 ∧ ∃ i, a i = 0}

noncomputable def tupleOfHom {m n : ℕ} (f : BoundaryRing.{u} n →+* CoordinateRing.{u} m) :
    BoundaryTuple.{u} m n :=
  ⟨fun i => f (boundaryCoordinate n i),
   by rw [← map_sum, sum_boundaryCoordinate, map_one],
   (boundary_iff _).mp (by rw [← map_prod, prod_boundaryCoordinate, map_zero])⟩

noncomputable def evalCoordinates {m n : ℕ} (a : Fin (n + 1) → CoordinateRing.{u} m) :
    CoordinateRing.{u} n →+* CoordinateRing.{u} m :=
  MvPolynomial.eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom) (fun j => a j.succ)

theorem evalCoordinates_barycentric {m n : ℕ} {a : Fin (n + 1) → CoordinateRing.{u} m}
    (h : ∑ i, a i = 1) (i : Fin (n + 1)) :
    evalCoordinates a (barycentric n i) = a i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.sum_univ_succ] at h
    simp [barycentric, evalCoordinates]
    exact sub_eq_of_eq_add h.symm
  · simp [barycentric, evalCoordinates]

noncomputable def homOfTuple {m n : ℕ} (a : BoundaryTuple.{u} m n) :
    BoundaryRing.{u} n →+* CoordinateRing.{u} m :=
  Ideal.Quotient.lift (boundaryIdeal n) (evalCoordinates a.val) <| by
    change boundaryIdeal n ≤ RingHom.ker (evalCoordinates a.val)
    rw [boundaryIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_prod]
    simpa only [evalCoordinates_barycentric a.property.1] using
      (boundary_iff a.val).mpr a.property.2

@[simp] theorem homOfTuple_coordinate {m n : ℕ} (a : BoundaryTuple.{u} m n) (i : Fin (n + 1)) :
    homOfTuple a (boundaryCoordinate n i) = a.val i := by
  exact evalCoordinates_barycentric a.property.1 i

theorem boundaryHom_ext {m n : ℕ} {f g : BoundaryRing.{u} n →+* CoordinateRing.{u} m}
    (h : ∀ i, f (boundaryCoordinate n i) = g (boundaryCoordinate n i)) : f = g := by
  let q := Ideal.Quotient.mk (boundaryIdeal.{u} n)
  have heq : f.comp q = g.comp q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ((f.comp q).comp MvPolynomial.C) r = ((g.comp q).comp MvPolynomial.C) r
      rw [show r = (r.down : ULift ℤ) from rfl, map_intCast, map_intCast]
    · intro j
      simpa [q, boundaryCoordinate, barycentric] using h j.succ
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun heq y

noncomputable def boundaryHomEquiv (m n : ℕ) :
    (BoundaryRing.{u} n →+* CoordinateRing.{u} m) ≃ BoundaryTuple.{u} m n where
  toFun := tupleOfHom
  invFun := homOfTuple
  left_inv f := by
    apply boundaryHom_ext
    intro i
    rw [homOfTuple_coordinate]
    rfl
  right_inv a := by
    apply Subtype.ext
    funext i
    exact homOfTuple_coordinate a i

noncomputable def boundarySchemeHomEquiv (m : SimplexCategory) (n : ℕ) :
    (schemes.{u}.obj m ⟶ boundaryScheme.{u} n) ≃ BoundaryTuple.{u} m.len n := by
  let source := CommRingCat.of (CoordinateRing.{u} m.len)
  let target := CommRingCat.of (BoundaryRing.{u} n)
  change (AlgebraicGeometry.Scheme.Spec.obj (Opposite.op source) ⟶
    AlgebraicGeometry.Scheme.Spec.obj (Opposite.op target)) ≃ _
  exact AlgebraicGeometry.Spec.fullyFaithful.homEquiv.symm.trans <|
    (show (Opposite.op source ⟶ Opposite.op target) ≃
        (BoundaryRing.{u} n →+* CoordinateRing.{u} m.len) from
      { toFun := fun f => f.unop.hom
        invFun := fun f => (CommRingCat.ofHom f).op
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans (boundaryHomEquiv m.len n)

noncomputable def BoundaryTuple.pullback {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (a : BoundaryTuple.{u} m n) : BoundaryTuple.{u} l n :=
  ⟨fun i => AlgebraicSimplex.pullback f (a.val i),
   by rw [← map_sum, a.property.1, map_one],
   by
     obtain ⟨i, hi⟩ := a.property.2
     exact ⟨i, by simp [hi]⟩⟩

noncomputable def tupleSimplicialSet (n : ℕ) : SSet.{u} where
  obj m := BoundaryTuple.{u} m.unop.len n
  map f := ↾BoundaryTuple.pullback f.unop.toOrderHom
  map_id m := by
    ext : 2
    funext a
    apply Subtype.ext
    funext i
    change pullback (m := m.unop.len) id (a.val i) = a.val i
    rw [pullback_id]
    rfl
  map_comp f g := by
    ext : 2
    funext a
    apply Subtype.ext
    funext i
    change pullback (f.unop.toOrderHom ∘ g.unop.toOrderHom) (a.val i) = _
    rw [pullback_comp]
    rfl

theorem boundarySchemeHomEquiv_natural {l m : SimplexCategory} (f : l ⟶ m) (n : ℕ)
    (a : schemes.{u}.obj m ⟶ boundaryScheme.{u} n) :
    boundarySchemeHomEquiv l n (schemes.map f ≫ a) =
      BoundaryTuple.pullback f.toOrderHom (boundarySchemeHomEquiv m n a) := by
  apply Subtype.ext
  funext i
  let ff := AlgebraicGeometry.Spec.fullyFaithful
  change AlgebraicGeometry.Scheme.Spec.obj (coordinateRings.rightOp.obj m) ⟶
    AlgebraicGeometry.Scheme.Spec.obj (Opposite.op (CommRingCat.of (BoundaryRing.{u} n))) at a
  change (ff.preimage (AlgebraicGeometry.Scheme.Spec.map (coordinateRings.rightOp.map f) ≫ a)).unop.hom (boundaryCoordinate n i) =
    pullback f.toOrderHom ((ff.preimage a).unop.hom (boundaryCoordinate n i))
  rw [ff.preimage_comp]
  rw [ff.preimage_map]
  rfl

noncomputable def boundarySingularIso (n : ℕ) :
    schemes.{u}.op ⋙ yoneda.obj (boundaryScheme.{u} n) ≅ tupleSimplicialSet.{u} n :=
  NatIso.ofComponents (fun m => (boundarySchemeHomEquiv m.unop n).toIso) (by
    intro l m f
    ext : 2
    funext a
    exact boundarySchemeHomEquiv_natural f.unop n a)

/-- Evaluate at a vertex by pulling back along the corresponding zero-simplex. -/
noncomputable def vertexEval {m : ℕ} (j : Fin (m + 1)) :
    CoordinateRing.{u} m →+* CoordinateRing.{u} 0 :=
  pullback (fun _ => j)

@[simp] theorem vertexEval_pullback {l m : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (j : Fin (l + 1)) (p : CoordinateRing.{u} m) :
    vertexEval j (pullback f p) = vertexEval (f j) p := by
  exact DFunLike.congr_fun (pullback_comp (fun _ : Fin (0 + 1) => j) f).symm p

abbrev VertexTuple (m n : ℕ) :=
  {v : Fin (m + 1) → Fin (n + 1) // ∃ i, ∀ j, v j ≠ i}

def VertexTuple.pullback {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (v : VertexTuple m n) : VertexTuple l n :=
  ⟨v.val ∘ f, by
    obtain ⟨i, hi⟩ := v.property
    exact ⟨i, fun j => hi (f j)⟩⟩

def vertexSimplicialSet (n : ℕ) : SSet where
  obj m := VertexTuple m.unop.len n
  map f := ↾VertexTuple.pullback f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def nonzeroIndices {m n : ℕ} (a : BoundaryTuple.{u} m n) (j : Fin (m + 1)) :
    Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter (fun i => vertexEval j (a.val i) ≠ 0)

theorem nonzeroIndices_nonempty {m n : ℕ} (a : BoundaryTuple.{u} m n) (j : Fin (m + 1)) :
    (nonzeroIndices a j).Nonempty := by
  classical
  by_contra h
  have he (i : Fin (n + 1)) : vertexEval j (a.val i) = 0 := by
    by_contra hi
    exact h ⟨i, by simp [nonzeroIndices, hi]⟩
  have hsum : ∑ i, vertexEval j (a.val i) = 1 := by rw [← map_sum, a.property.1, map_one]
  simp [he] at hsum

noncomputable def selectVertices {m n : ℕ} (a : BoundaryTuple.{u} m n) : VertexTuple m n :=
  ⟨fun j => (nonzeroIndices a j).min' (nonzeroIndices_nonempty a j), by
    classical
    obtain ⟨i, hi⟩ := a.property.2
    refine ⟨i, fun j hj => ?_⟩
    have hm := Finset.min'_mem (nonzeroIndices a j) (nonzeroIndices_nonempty a j)
    change (nonzeroIndices a j).min' (nonzeroIndices_nonempty a j) = i at hj
    rw [hj] at hm
    simp [nonzeroIndices, hi] at hm⟩

theorem selectVertices_natural {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (a : BoundaryTuple.{u} m n) :
    selectVertices (BoundaryTuple.pullback f a) = VertexTuple.pullback f (selectVertices a) := by
  classical
  apply Subtype.ext
  funext j
  have h : nonzeroIndices (BoundaryTuple.pullback f a) j = nonzeroIndices a (f j) := by
    ext i
    simp [nonzeroIndices, BoundaryTuple.pullback]
  change (nonzeroIndices (BoundaryTuple.pullback f a) j).min' (nonzeroIndices_nonempty _ _) =
    (nonzeroIndices a (f j)).min' (nonzeroIndices_nonempty _ _)
  congr

noncomputable def vertexSelection (n : ℕ) :
    tupleSimplicialSet.{0} n ⟶ vertexSimplicialSet n where
  app _ := ↾selectVertices
  naturality := by
    intro _ _ f
    ext : 2
    funext a
    exact selectVertices_natural f.unop.toOrderHom a

noncomputable def affineTuple {m n : ℕ} (v : VertexTuple m n) : BoundaryTuple.{u} m n :=
  ⟨fiberCoordinate v.val, sum_fiberCoordinate v.val, by
    obtain ⟨i, hi⟩ := v.property
    exact ⟨i, by simp [fiberCoordinate, hi]⟩⟩

theorem affineTuple_natural {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (v : VertexTuple m n) :
    affineTuple.{u} (VertexTuple.pullback f v) = BoundaryTuple.pullback f (affineTuple v) := by
  apply Subtype.ext
  funext i
  exact (pullback_fiberCoordinate f v.val i).symm

@[simp] theorem vertexEval_affineTuple {m n : ℕ} (v : VertexTuple m n)
    (j : Fin (m + 1)) (i : Fin (n + 1)) :
    vertexEval j ((affineTuple.{u} v).val i) = if v.val j = i then 1 else 0 := by
  change pullback (fun _ : Fin (0 + 1) => j) (fiberCoordinate v.val i) = _
  rw [pullback_fiberCoordinate]
  have h : barycentric 0 (0 : Fin (0 + 1)) = (1 : CoordinateRing.{u} 0) := by
    simpa using sum_barycentric.{u} 0
  simp [fiberCoordinate, h]

theorem selectVertices_affineTuple {m n : ℕ} (v : VertexTuple m n) :
    selectVertices (affineTuple.{u} v) = v := by
  classical
  apply Subtype.ext
  funext j
  have hm := Finset.min'_mem (nonzeroIndices (affineTuple.{u} v) j) (nonzeroIndices_nonempty _ _)
  have he (i : Fin (n + 1)) :
      i ∈ nonzeroIndices (affineTuple.{u} v) j ↔ i = v.val j := by
    by_cases h : v.val j = i <;> simp [nonzeroIndices, h, eq_comm]
  exact (he _).mp hm

noncomputable def affineSection (n : ℕ) :
    vertexSimplicialSet n ⟶ tupleSimplicialSet.{0} n where
  app _ := ↾affineTuple
  naturality := by
    intro _ _ f
    ext : 2
    funext a
    exact affineTuple_natural f.unop.toOrderHom a

@[simp] theorem affineSection_vertexSelection (n : ℕ) :
    affineSection n ≫ vertexSelection n = 𝟙 _ := by
  apply NatTrans.ext
  funext m
  ext : 2
  funext v
  exact selectVertices_affineTuple v

theorem selectVertices_avoids_zero {m n : ℕ} (a : BoundaryTuple.{u} m n)
    (i : Fin (n + 1)) (hi : a.val i = 0) (j : Fin (m + 1)) :
    (selectVertices a).val j ≠ i := by
  classical
  intro hj
  change (nonzeroIndices a j).min' (nonzeroIndices_nonempty a j) = i at hj
  have hm := Finset.min'_mem (nonzeroIndices a j) (nonzeroIndices_nonempty a j)
  rw [hj] at hm
  simp [nonzeroIndices, hi] at hm

noncomputable def interpolate {m n : ℕ} (p : CoordinateRing.{u} m)
    (a : BoundaryTuple.{u} m n) : BoundaryTuple.{u} m n :=
  ⟨fun i => (1 - p) * a.val i + p * (affineTuple (selectVertices a)).val i, by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, a.property.1,
      (affineTuple (selectVertices a)).property.1, mul_one, sub_add_cancel], by
    obtain ⟨i, hi⟩ := a.property.2
    have hz : (affineTuple.{u} (selectVertices a)).val i = 0 := by
      change fiberCoordinate (selectVertices a).val i = 0
      simp [fiberCoordinate, selectVertices_avoids_zero a i hi]
    exact ⟨i, by simp [hi, hz]⟩⟩

@[simp] theorem interpolate_zero {m n : ℕ} (a : BoundaryTuple.{u} m n) :
    interpolate 0 a = a := by
  apply Subtype.ext
  funext i
  simp [interpolate]

@[simp] theorem interpolate_one {m n : ℕ} (a : BoundaryTuple.{u} m n) :
    interpolate 1 a = affineTuple (selectVertices a) := by
  apply Subtype.ext
  funext i
  simp [interpolate]

theorem interpolate_natural {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (p : CoordinateRing.{u} m) (a : BoundaryTuple.{u} m n) :
    interpolate (pullback f p) (BoundaryTuple.pullback f a) =
      BoundaryTuple.pullback f (interpolate p a) := by
  apply Subtype.ext
  funext i
  simp only [interpolate, selectVertices_natural, affineTuple_natural]
  simp [BoundaryTuple.pullback]

open scoped MonoidalCategory Simplicial

noncomputable def intervalParameter {m : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet).obj m) :
    CoordinateRing m.unop.len :=
  fiberCoordinate (SSet.stdSimplex.objEquiv e).toOrderHom 1

noncomputable def interpolationMap (n : ℕ) :
    tupleSimplicialSet.{0} n ⊗ Δ[1] ⟶ tupleSimplicialSet.{0} n where
  app _ := ↾fun pair => interpolate (intervalParameter pair.2) pair.1
  naturality := by
    intro l m f
    ext : 2
    funext a
    change interpolate (fiberCoordinate
      ((SSet.stdSimplex.objEquiv a.2).toOrderHom ∘ f.unop.toOrderHom) 1)
      (BoundaryTuple.pullback f.unop.toOrderHom a.1) =
      BoundaryTuple.pullback f.unop.toOrderHom (interpolate (intervalParameter a.2) a.1)
    rw [← pullback_fiberCoordinate]
    exact interpolate_natural _ _ _

noncomputable def interpolationHomotopy (n : ℕ) :
    SSet.Homotopy (𝟙 (tupleSimplicialSet.{0} n)) (vertexSelection n ≫ affineSection n) where
  h := interpolationMap n
  h₀ := by
    apply NatTrans.ext
    funext m
    ext : 2
    funext a
    change interpolate (fiberCoordinate (fun _ : Fin (m.unop.len + 1) => (0 : Fin 2)) 1) a = a
    simpa [fiberCoordinate] using interpolate_zero a
  h₁ := by
    apply NatTrans.ext
    funext m
    ext : 2
    funext a
    change interpolate (fiberCoordinate (fun _ : Fin (m.unop.len + 1) => (1 : Fin 2)) 1) a =
      affineTuple (selectVertices a)
    simpa [fiberCoordinate] using interpolate_one a
  rel := by
    apply NatTrans.ext
    funext m
    ext : 2
    funext a
    exact a.1.property.elim

end AlgebraicSimplex

open scoped BigOperators

namespace AlgebraicSimplex.Prism

/-- The mass assigned to the lower endpoint in a barycentric interval `[a,b]`. -/
def lower (t a b : ℝ) : ℝ := min t b - min t a

/-- The complementary mass assigned to the upper endpoint. -/
def upper (t a b : ℝ) : ℝ := max t b - max t a

theorem lower_nonneg {t a b : ℝ} (h : a ≤ b) : 0 ≤ lower t a b :=
  sub_nonneg.mpr (min_le_min_left t h)

theorem upper_nonneg {t a b : ℝ} (h : a ≤ b) : 0 ≤ upper t a b :=
  sub_nonneg.mpr (max_le_max_left t h)

theorem lower_add_upper (t a b : ℝ) : lower t a b + upper t a b = b - a := by
  unfold lower upper
  linarith [min_add_max t a, min_add_max t b]

theorem lower_join (t a b c : ℝ) : lower t a b + lower t b c = lower t a c := by
  unfold lower
  ring

theorem upper_join (t a b c : ℝ) : upper t a b + upper t b c = upper t a c := by
  unfold upper
  ring

@[simp] theorem sum_lower (t : ℝ) (s : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, lower t (s i) (s (i + 1)) = lower t (s 0) (s n) := by
  induction n with
  | zero => simp [lower]
  | succ n ih => rw [Finset.sum_range_succ, ih, lower_join]

@[simp] theorem sum_upper (t : ℝ) (s : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, upper t (s i) (s (i + 1)) = upper t (s 0) (s n) := by
  induction n with
  | zero => simp [upper]
  | succ n ih => rw [Finset.sum_range_succ, ih, upper_join]

/-- Positive upper mass cannot occur before a later interval with positive lower mass. -/
theorem separated {t a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    upper t a b = 0 ∨ lower t c d = 0 := by
  by_cases hb : b ≤ t
  · exact Or.inl (by simp [upper, max_eq_left hb, max_eq_left (hab.trans hb)])
  · have hc : t ≤ c := (le_of_not_ge hb).trans hbc
    exact Or.inr (by simp [lower, min_eq_left hc, min_eq_left (hc.trans hcd)])

theorem continuous_lower : Continuous (fun x : ℝ × ℝ × ℝ => lower x.1 x.2.1 x.2.2) :=
  (continuous_fst.min continuous_snd.snd).sub (continuous_fst.min continuous_snd.fst)

theorem continuous_upper : Continuous (fun x : ℝ × ℝ × ℝ => upper x.1 x.2.1 x.2.2) :=
  (continuous_fst.max continuous_snd.snd).sub (continuous_fst.max continuous_snd.fst)

/-- Cumulative weights give consecutive intervals for the ordered vertices. -/
def cumulativeWeight (w : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, w j

theorem cumulativeWeight_mono {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) : Monotone (cumulativeWeight w) := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [cumulativeWeight, Finset.sum_range_succ, le_add_iff_nonneg_right, hw]

theorem split_mass (w : ℕ → ℝ) (t : ℝ) (i : ℕ) :
    lower t (cumulativeWeight w i) (cumulativeWeight w (i + 1)) + upper t (cumulativeWeight w i) (cumulativeWeight w (i + 1)) = w i := by
  rw [lower_add_upper]
  simp [cumulativeWeight, Finset.sum_range_succ]

theorem split_marginals {w : ℕ → ℝ} {n : ℕ} (hw : cumulativeWeight w n = 1)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (∑ i ∈ Finset.range n, lower t (cumulativeWeight w i) (cumulativeWeight w (i + 1))) = t ∧
    (∑ i ∈ Finset.range n, upper t (cumulativeWeight w i) (cumulativeWeight w (i + 1))) = 1 - t := by
  rw [sum_lower, sum_upper, hw]
  simp [cumulativeWeight, lower, upper, min_eq_left ht₁, min_eq_right ht₀,
    max_eq_right ht₁, max_eq_left ht₀]

theorem split_support {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) {t : ℝ} {i j : ℕ} (h : i < j) :
    upper t (cumulativeWeight w i) (cumulativeWeight w (i + 1)) = 0 ∨
    lower t (cumulativeWeight w j) (cumulativeWeight w (j + 1)) = 0 :=
  separated (cumulativeWeight_mono hw (Nat.le_succ i)) (cumulativeWeight_mono hw h)
    (cumulativeWeight_mono hw (Nat.le_succ j))

/-- Extend finite barycentric weights by zero for the cumulative sums. -/
def extendWeights {n : ℕ} (w : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then w ⟨i, h⟩ else 0

def prismWeight {n : ℕ} (w : Fin n → ℝ) (t : ℝ) (v : Fin n × Fin 2) : ℝ :=
  let a := cumulativeWeight (extendWeights w) v.1.val
  let b := cumulativeWeight (extendWeights w) (v.1.val + 1)
  if v.2 = 0 then lower t a b else upper t a b

theorem extendWeights_nonneg {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (i : ℕ) : 0 ≤ extendWeights w i := by
  unfold extendWeights
  split
  · exact hw _
  · exact le_rfl

theorem prismWeight_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (t : ℝ) (v : Fin n × Fin 2) : 0 ≤ prismWeight w t v := by
  have h := cumulativeWeight_mono (extendWeights_nonneg hw) (Nat.le_succ v.1.val)
  unfold prismWeight
  split
  · exact lower_nonneg h
  · exact upper_nonneg h

theorem sum_prismWeight_row {n : ℕ} (w : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    ∑ j : Fin 2, prismWeight w t (i, j) = w i := by
  rw [Fin.sum_univ_two]
  simpa [prismWeight, extendWeights, i.isLt] using split_mass (extendWeights w) t i.val

def prismWeights {n : ℕ} (x : stdSimplex ℝ (Fin n) × unitInterval) :
    stdSimplex ℝ (Fin n × Fin 2) :=
  ⟨prismWeight x.1.val x.2.val, fun v => prismWeight_nonneg x.1.property.1 _ v, by
    rw [Fintype.sum_prod_type]
    simp only [sum_prismWeight_row]
    exact x.1.property.2⟩

theorem continuous_prismWeights (n : ℕ) :
    Continuous (prismWeights (n := n)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  have hg (i : ℕ) :
      Continuous (fun x : stdSimplex ℝ (Fin n) × unitInterval => extendWeights x.1.val i) := by
    by_cases h : i < n
    · simp only [extendWeights, dif_pos h]
      exact
        (continuous_apply (⟨i, h⟩ : Fin n)).comp (continuous_subtype_val.comp continuous_fst)
    · simp [extendWeights, h, continuous_const]
  have hc (i : ℕ) :
      Continuous (fun x : stdSimplex ℝ (Fin n) × unitInterval =>
        cumulativeWeight (extendWeights x.1.val) i) :=
    continuous_finsetSum _ (fun j _ => hg j)
  have ht : Continuous (fun x : stdSimplex ℝ (Fin n) × unitInterval => x.2.val) :=
    continuous_subtype_val.comp continuous_snd
  change Continuous (fun x : stdSimplex ℝ (Fin n) × unitInterval => prismWeight x.1.val x.2.val v)
  by_cases hv : v.2 = 0
  · simpa [prismWeight, hv, Function.comp_def] using
      continuous_lower.comp (ht.prodMk ((hc v.1.val).prodMk (hc (v.1.val + 1))))
  · simpa [prismWeight, hv, Function.comp_def] using
      continuous_upper.comp (ht.prodMk ((hc v.1.val).prodMk (hc (v.1.val + 1))))

theorem prismWeight_chain {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {t : ℝ} {a b : Fin n × Fin 2} (ha : prismWeight w t a ≠ 0) (hb : prismWeight w t b ≠ 0) :
    a ≤ b ∨ b ≤ a := by
  have ordered (a b : Fin n × Fin 2) (hab : a.1 ≤ b.1)
      (ha : prismWeight w t a ≠ 0) (hb : prismWeight w t b ≠ 0) : a ≤ b ∨ b ≤ a := by
    by_cases h : a.2 ≤ b.2
    · exact Or.inl ⟨hab, h⟩
    by_cases he : a.1 = b.1
    · exact Or.inr ⟨he.ge, le_of_not_ge h⟩
    have hlt : a.1.val < b.1.val := lt_of_le_of_ne hab (fun hv => he (Fin.ext hv))
    have ha1 : a.2 ≠ 0 := by intro h0; exact h (h0 ▸ Fin.zero_le _)
    have hb0 : b.2 = 0 := by
      have hh : b.2.val < a.2.val := lt_of_not_ge h
      exact Fin.ext (by omega)
    have hs := split_support (extendWeights_nonneg hw) hlt (t := t)
    rcases hs with hs | hs
    · exact (ha (by simp [prismWeight, ha1, hs])).elim
    · exact (hb (by simp [prismWeight, hb0, hs])).elim
  rcases le_total a.1 b.1 with h | h
  · exact ordered a b h ha hb
  · exact (ordered b a h hb ha).symm

/-- Ordered support forces the lower cumulative weights to be clipped at their total. -/
theorem cumulative_lower_eq_min {lo hi : ℕ → ℝ} {k n : ℕ} (hkn : k ≤ n)
    (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, 0 ≤ hi i)
    (horder : ∀ i j, i < j → hi i = 0 ∨ lo j = 0) :
    cumulativeWeight lo k =
      min (cumulativeWeight lo n) (cumulativeWeight (fun i => lo i + hi i) k) := by
  have hn := cumulativeWeight_mono hlo hkn
  have hk : cumulativeWeight lo k ≤ cumulativeWeight (fun i => lo i + hi i) k :=
    Finset.sum_le_sum (fun i _ => le_add_of_nonneg_right (hhi i))
  by_cases h : ∀ i < k, hi i = 0
  · have eq : cumulativeWeight (fun i => lo i + hi i) k = cumulativeWeight lo k := by
      apply Finset.sum_congr rfl
      intro i hi'
      simp [h i (Finset.mem_range.mp hi')]
    rw [eq, min_eq_right hn]
  · push Not at h
    obtain ⟨i, hik, hi0⟩ := h
    have eq : cumulativeWeight lo n = cumulativeWeight lo k :=
      (Finset.sum_subset (Finset.range_mono hkn) (fun j _ hjk =>
        (horder i j (hik.trans_le (Nat.le_of_not_gt (fun h => hjk (Finset.mem_range.mpr h))))).resolve_left hi0)).symm
    rw [eq, min_eq_left hk]

theorem lower_eq_of_ordered_support {lo hi : ℕ → ℝ} {n i : ℕ} (hin : i < n)
    (hlo : ∀ j, 0 ≤ lo j) (hhi : ∀ j, 0 ≤ hi j)
    (horder : ∀ j k, j < k → hi j = 0 ∨ lo k = 0) :
    lo i = lower (cumulativeWeight lo n)
      (cumulativeWeight (fun j => lo j + hi j) i)
      (cumulativeWeight (fun j => lo j + hi j) (i + 1)) := by
  unfold lower
  rw [← cumulative_lower_eq_min (Nat.succ_le_of_lt hin) hlo hhi horder,
    ← cumulative_lower_eq_min hin.le hlo hhi horder]
  simp [cumulativeWeight, Finset.sum_range_succ]

/-- Two ordered splits of the same row weights with the same lower total agree. -/
theorem ordered_split_unique {lo hi lo' hi' : ℕ → ℝ} {n i : ℕ} (hin : i < n)
    (hlo : ∀ j, 0 ≤ lo j) (hhi : ∀ j, 0 ≤ hi j)
    (hlo' : ∀ j, 0 ≤ lo' j) (hhi' : ∀ j, 0 ≤ hi' j)
    (horder : ∀ j k, j < k → hi j = 0 ∨ lo k = 0)
    (horder' : ∀ j k, j < k → hi' j = 0 ∨ lo' k = 0)
    (hrow : ∀ j, lo j + hi j = lo' j + hi' j)
    (htotal : cumulativeWeight lo n = cumulativeWeight lo' n) :
    lo i = lo' i ∧ hi i = hi' i := by
  have heq : lo i = lo' i := by
    rw [lower_eq_of_ordered_support hin hlo hhi horder,
      lower_eq_of_ordered_support hin hlo' hhi' horder', htotal]
    simp only [hrow]
  exact ⟨heq, by linarith [hrow i]⟩

noncomputable def pushWeights {m n : ℕ} (f : Fin m → Fin n) (w : Fin m → ℝ)
    (i : Fin n) : ℝ :=
  ∑ j : Fin m, if f j = i then w j else 0

theorem pushWeights_nonneg {m n : ℕ} (f : Fin m → Fin n) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (i : Fin n) : 0 ≤ pushWeights f w i := by
  apply Finset.sum_nonneg
  intro j _
  split <;> simp [hw j]

@[simp] theorem sum_pushWeights {m n : ℕ} (f : Fin m → Fin n) (w : Fin m → ℝ) :
    ∑ i, pushWeights f w i = ∑ j, w j := by
  unfold pushWeights
  rw [Finset.sum_comm]
  simp

theorem pushWeights_add {m n : ℕ} (f : Fin m → Fin n) (lo hi : Fin m → ℝ) (i : Fin n) :
    pushWeights f lo i + pushWeights f hi i = pushWeights f (fun j => lo j + hi j) i := by
  unfold pushWeights
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all

theorem pushWeights_nonzero {m n : ℕ} (f : Fin m → Fin n) (w : Fin m → ℝ) {i : Fin n}
    (h : pushWeights f w i ≠ 0) : ∃ j, f j = i ∧ w j ≠ 0 := by
  by_contra hn
  apply h
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : f j = i
  · have hw : w j = 0 := by
      by_contra hw
      exact hn ⟨j, hj, hw⟩
    simp [hj, hw]
  · simp [hj]

theorem pushWeights_ordered {m n : ℕ} {f : Fin m → Fin n} (hf : Monotone f)
    {lo hi : Fin m → ℝ} (h : ∀ i j, i < j → hi i = 0 ∨ lo j = 0)
    {i j : Fin n} (hij : i < j) : pushWeights f hi i = 0 ∨ pushWeights f lo j = 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨a, ha, ha0⟩ := pushWeights_nonzero f hi hn.1
  obtain ⟨b, hb, hb0⟩ := pushWeights_nonzero f lo hn.2
  have hab : a < b := by
    by_contra hc
    have hh := hf (le_of_not_gt hc)
    rw [ha, hb] at hh
    exact (not_le_of_gt hij) hh
  exact (h a b hab).elim ha0 hb0

@[simp] theorem cumulativeWeight_extendWeights {n : ℕ} (w : Fin n → ℝ) :
    cumulativeWeight (extendWeights w) n = ∑ j, w j := by
  have h := Fin.sum_univ_eq_sum_range (extendWeights w) n
  simpa [cumulativeWeight, extendWeights] using h.symm

theorem finite_ordered_split_unique {n : ℕ} {lo hi lo' hi' : Fin n → ℝ}
    (hlo : ∀ j, 0 ≤ lo j) (hhi : ∀ j, 0 ≤ hi j)
    (hlo' : ∀ j, 0 ≤ lo' j) (hhi' : ∀ j, 0 ≤ hi' j)
    (horder : ∀ j k, j < k → hi j = 0 ∨ lo k = 0)
    (horder' : ∀ j k, j < k → hi' j = 0 ∨ lo' k = 0)
    (hrow : ∀ j, lo j + hi j = lo' j + hi' j)
    (htotal : ∑ j, lo j = ∑ j, lo' j) (i : Fin n) :
    lo i = lo' i ∧ hi i = hi' i := by
  have extend_order (a b : Fin n → ℝ) (h : ∀ j k, j < k → b j = 0 ∨ a k = 0)
      (j k : ℕ) (hjk : j < k) : extendWeights b j = 0 ∨ extendWeights a k = 0 := by
    by_cases hk : k < n
    · have hj := hjk.trans hk
      simpa [extendWeights, hj, hk] using h ⟨j, hj⟩ ⟨k, hk⟩ hjk
    · exact Or.inr (by simp [extendWeights, hk])
  have hrow' (j : ℕ) : extendWeights lo j + extendWeights hi j =
      extendWeights lo' j + extendWeights hi' j := by
    by_cases hj : j < n
    · simpa [extendWeights, hj] using hrow ⟨j, hj⟩
    · simp [extendWeights, hj]
  simpa [extendWeights, i.isLt] using
    ordered_split_unique i.isLt (extendWeights_nonneg hlo) (extendWeights_nonneg hhi)
      (extendWeights_nonneg hlo') (extendWeights_nonneg hhi')
      (extend_order lo hi horder) (extend_order lo' hi' horder')
      hrow' (by simpa using htotal)

theorem sum_prismWeight_lower {n : ℕ} {w : Fin n → ℝ} (hw : ∑ j, w j = 1)
    (t : unitInterval) : ∑ j, prismWeight w t.val (j, 0) = t.val := by
  have h := (split_marginals (n := n) (w := extendWeights w)
    (by simpa using hw) t.property.1 t.property.2).1
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa [prismWeight] using h

theorem prismWeight_ordered {n : ℕ} {w : Fin n → ℝ} {t : ℝ} (hw : ∀ i, 0 ≤ w i)
    (i j : Fin n) (hij : i < j) : prismWeight w t (i, 1) = 0 ∨ prismWeight w t (j, 0) = 0 := by
  simpa [prismWeight] using split_support (extendWeights_nonneg hw) hij (t := t)

theorem pushWeights_prismWeight {m n : ℕ} {f : Fin m → Fin n} (hf : Monotone f)
    (w : stdSimplex ℝ (Fin m)) (t : unitInterval) (i : Fin n) (j : Fin 2) :
    pushWeights f (fun k => prismWeight w.val t.val (k, j)) i =
      prismWeight (pushWeights f w.val) t.val (i, j) := by
  let lo := fun k => prismWeight w.val t.val (k, (0 : Fin 2))
  let hi := fun k => prismWeight w.val t.val (k, (1 : Fin 2))
  have hrow (k : Fin n) : pushWeights f lo k + pushWeights f hi k =
      prismWeight (pushWeights f w.val) t.val (k, 0) +
        prismWeight (pushWeights f w.val) t.val (k, 1) := by
    rw [pushWeights_add]
    have hsum {d : ℕ} (a : Fin d → ℝ) (r : Fin d) :
        prismWeight a t.val (r, 0) + prismWeight a t.val (r, 1) = a r := by
      simpa only [Fin.sum_univ_two] using sum_prismWeight_row a t.val r
    simp [lo, hi, hsum]
  have h := finite_ordered_split_unique
    (pushWeights_nonneg f (fun k => prismWeight_nonneg w.property.1 _ (k, 0)))
    (pushWeights_nonneg f (fun k => prismWeight_nonneg w.property.1 _ (k, 1)))
    (fun k => prismWeight_nonneg (pushWeights_nonneg f w.property.1) _ (k, 0))
    (fun k => prismWeight_nonneg (pushWeights_nonneg f w.property.1) _ (k, 1))
    (fun _ _ h => pushWeights_ordered hf (prismWeight_ordered w.property.1) h)
    (prismWeight_ordered (pushWeights_nonneg f w.property.1))
    hrow (by
      rw [sum_pushWeights, sum_prismWeight_lower w.property.2,
        sum_prismWeight_lower (by simpa using w.property.2)]) i
  fin_cases j
  · exact h.1
  · exact h.2

end AlgebraicSimplex.Prism

open CategoryTheory
open scoped BigOperators

namespace AlgebraicSimplex

/-- Barycentric weights whose nonzero support is a chain in the vertex poset. -/
abbrev ChainSimplex (P : Type) [Preorder P] [Fintype P] :=
  {w : stdSimplex ℝ P // ∀ a b, w a ≠ 0 → w b ≠ 0 → a ≤ b ∨ b ≤ a}


def chainSSet (P : Type) [Preorder P] : SSet where
  obj m := Fin (m.unop.len + 1) →o P
  map f := ↾fun g => g.comp f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

theorem stdSimplex_map_nonzero {A P : Type} [Fintype A] [Fintype P]
    (f : A → P) (w : stdSimplex ℝ A) {a : P} (h : stdSimplex.map f w a ≠ 0) :
    ∃ i, f i = a ∧ w i ≠ 0 := by
  classical
  by_contra hn
  apply h
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have he : f i = a := by simpa using hi
  by_contra hw
  exact hn ⟨i, he, hw⟩

theorem stdSimplex_map_nonzero_at {A P : Type} [Fintype A] [Fintype P]
    (f : A → P) (w : stdSimplex ℝ A) {i : A} (h : w i ≠ 0) :
    stdSimplex.map f w (f i) ≠ 0 := by
  classical
  have hp : 0 < w i := lt_of_le_of_ne (w.property.1 i) (Ne.symm h)
  apply ne_of_gt
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact hp.trans_le (Finset.single_le_sum (fun j _ => w.property.1 j) (by simp))

noncomputable def chainChart {P : Type} [PartialOrder P] [Fintype P]
    {m : ℕ} (f : Fin m →o P) : C(stdSimplex ℝ (Fin m), ChainSimplex P) where
  toFun w := ⟨stdSimplex.map f w, by
    intro a b ha hb
    obtain ⟨i, rfl, _⟩ := stdSimplex_map_nonzero f w ha
    obtain ⟨j, rfl, _⟩ := stdSimplex_map_nonzero f w hb
    exact (le_total i j).imp (fun h => f.monotone h) (fun h => f.monotone h)⟩
  continuous_toFun := (stdSimplex.continuous_map f).subtype_mk _

theorem chainChart_natural {P : Type} [PartialOrder P] [Fintype P]
    {m n : ℕ} (f : Fin m →o Fin n) (g : Fin n →o P) (w : stdSimplex ℝ (Fin m)) :
    chainChart (g.comp f) w = chainChart g (stdSimplex.map f w) := by
  apply Subtype.ext
  exact (stdSimplex.map_comp_apply f g w).symm

noncomputable def chainSingularMap (P : Type) [PartialOrder P] [Fintype P] :
    chainSSet P ⟶ TopCat.toSSet.obj (TopCat.of (ChainSimplex P)) where
  app m := ↾fun f => ((TopCat.of (ChainSimplex P)).toSSetObjEquiv m).symm (chainChart f)
  naturality := by
    intro l m f
    ext : 2
    funext g
    change ((TopCat.of (ChainSimplex P)).toSSetObjEquiv m).symm
      (chainChart (g.comp f.unop.toOrderHom)) =
      (TopCat.toSSet.obj (TopCat.of (ChainSimplex P))).map f.unop.op
        (((TopCat.of (ChainSimplex P)).toSSetObjEquiv l).symm (chainChart g))
    rw [TopCat.toSSetObjEquiv_symm_naturality]
    congr 1
    apply ContinuousMap.ext
    intro w
    exact chainChart_natural f.unop.toOrderHom g w

noncomputable def chainRealizationMap (P : Type) [PartialOrder P] [Fintype P] :
    SSet.toTop.obj (chainSSet P) ⟶ TopCat.of (ChainSimplex P) :=
  (sSetTopAdj.homEquiv _ _).symm (chainSingularMap P)

noncomputable def realizedChart {S : SSet} {m : SimplexCategoryᵒᵖ} (a : S.obj m) :
    SimplexCategory.toTop.obj m.unop ⟶ SSet.toTop.obj S :=
  SSet.toTopSimplex.inv.app _ ≫ SSet.toTop.map (SSet.yonedaEquiv.symm a)

theorem chainRealizationMap_chart {P : Type} [PartialOrder P] [Fintype P]
    {m : SimplexCategoryᵒᵖ} (a : (chainSSet P).obj m)
    (w : stdSimplex ℝ (Fin (m.unop.len + 1))) :
    chainRealizationMap P (realizedChart a (ULift.up w)) = chainChart a w := by
  let F := chainRealizationMap P
  have he : sSetTopAdj.homEquiv _ _ F = chainSingularMap P :=
    (sSetTopAdj.homEquiv _ _).apply_symm_apply _
  have h := congrArg (fun η : chainSSet P ⟶ TopCat.toSSet.obj (TopCat.of (ChainSimplex P)) =>
    η.app m a) he
  rw [Adjunction.homEquiv_unit] at h
  have hdown := congrArg ULift.down h
  change ((sSetTopAdj.unit.app (chainSSet P)).app m a).down ≫ F =
    (((TopCat.of (ChainSimplex P)).toSSetObjEquiv m).symm (chainChart a)).down at hdown
  rw [sSetTopAdj_unit_app_app_down] at hdown
  exact ConcreteCategory.congr_hom hdown (ULift.up w)

theorem exists_chainChart {P : Type} [PartialOrder P] [Fintype P]
    (x : ChainSimplex P) : ∃ (m : ℕ) (f : Fin (m + 1) →o P)
      (w : stdSimplex ℝ (Fin (m + 1))), Function.Injective f ∧ (∀ i, w i ≠ 0) ∧ chainChart f w = x := by
  classical
  let A := {i : P // x.val i ≠ 0}
  let : LinearOrder A := Relation.linearOrderOfSymmGen fun a b => x.property a b a.property b.property
  have hn : Nonempty A := by
    by_contra h
    have hz (i : P) : x.val i = 0 := by
      by_contra hi
      exact h ⟨⟨i, hi⟩⟩
    have hs : ∑ i : P, x.val i = 1 := x.val.property.2
    simp [hz] at hs
  let m := Fintype.card A - 1
  have hm : Fintype.card A = m + 1 := by
    have hp := Fintype.card_pos_iff.mpr hn
    dsimp [m]
    omega
  let e := Fintype.orderIsoFinOfCardEq A hm
  let f : Fin (m + 1) →o P := ⟨fun i => (e i).val, fun _ _ h => e.monotone h⟩
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let w : stdSimplex ℝ (Fin (m + 1)) := ⟨fun i => x.val (f i), fun i => x.val.property.1 (f i), by
    change ∑ i, x.val (e i).val = 1
    refine (e.toEquiv.sum_comp (fun i : A => x.val i.val)).trans ?_
    rw [← Finset.sum_subtype (Finset.univ.filter (fun i : P => x.val i ≠ 0))
      (fun i => by simp) (fun i : P => x.val i)]
    rw [Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl ?_) x.val.property.2
    intro i _
    change (if x.val i ≠ 0 then x.val i else 0) = x.val i
    by_cases h : x.val i = 0 <;> simp [h]⟩
  refine ⟨m, f, w, hf, fun i => (e i).property, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext a
  change stdSimplex.map f w a = x.val a
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  by_cases ha : x.val a = 0
  · rw [ha]
    apply Finset.sum_eq_zero
    intro i hi
    have he : f i = a := by simpa using hi
    change x.val (f i) = 0
    rw [he, ha]
  · let i := e.symm ⟨a, ha⟩
    have he : f i = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)
    rw [Finset.sum_eq_single i]
    · change x.val (f i) = x.val a
      rw [he]
    · intro j hj hji
      have hja : f j = a := by simpa using hj
      exact (hji (hf (hja.trans he.symm))).elim
    · simp [he]

theorem chainRealizationMap_surjective (P : Type) [PartialOrder P] [Fintype P] :
    Function.Surjective (chainRealizationMap P) := by
  intro x
  obtain ⟨m, f, w, _, _, hx⟩ := exists_chainChart x
  refine ⟨realizedChart (m := Opposite.op (SimplexCategory.mk m)) f (ULift.up w), ?_⟩
  exact (chainRealizationMap_chart (m := Opposite.op (SimplexCategory.mk m)) f w).trans hx

open CategoryTheory.Limits

theorem realizedChart_cover {S : SSet.{0}} (x : SSet.toTop.obj S) :
    ∃ (m : SimplexCategoryᵒᵖ) (a : S.obj m) (w : SimplexCategory.toTop.obj m.unop),
      realizedChart a w = x := by
  let : Category (CostructuredArrow SSet.stdSimplex.{0} S) :=
    CategoryTheory.instCategoryCostructuredArrow_1 SSet.stdSimplex S
  let c := (Functor.LeftExtension.mk SSet.toTop.{0} SSet.toTopSimplex.inv).coconeAt S
  have hc : IsColimit c :=
    Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension SSet.toTop SSet.toTopSimplex.inv S
  let U := forget TopCat.{0}
  have hu : IsColimit (U.mapCocone c) := isColimitOfPreserves U hc
  obtain ⟨j, w, hw⟩ := Types.jointly_surjective_of_isColimit hu x
  change (SSet.toTopSimplex.inv.app j.left ≫ SSet.toTop.map j.hom) w = x at hw
  exact ⟨Opposite.op j.left, SSet.yonedaEquiv j.hom, w, by
    simpa [realizedChart] using hw⟩

theorem realizedChart_comp {S : SSet} {l m : SimplexCategory}
    (f : l ⟶ m) (a : S.obj (Opposite.op m)) (w : SimplexCategory.toTop.obj l) :
    realizedChart (S.map f.op a) w =
      realizedChart a (SimplexCategory.toTop.map f w) := by
  have he : SSet.yonedaEquiv.symm (S.map f.op a) =
      SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm a := by
    exact (SSet.yonedaEquiv_symm_naturality_left f a).symm
  unfold realizedChart
  simp only [he, Functor.map_comp]
  exact ConcreteCategory.congr_hom (SSet.toTopSimplex.inv.naturality_assoc f _).symm w

theorem realizedChainChart_reduce {P : Type} [PartialOrder P] [Fintype P]
    {m : ℕ} (a : (chainSSet P).obj (Opposite.op (SimplexCategory.mk m)))
    (w : stdSimplex ℝ (Fin (m + 1))) :
    ∃ (l : ℕ) (b : (chainSSet P).obj (Opposite.op (SimplexCategory.mk l)))
      (v : stdSimplex ℝ (Fin (l + 1))), (∀ i, v i ≠ 0) ∧
        realizedChart b (ULift.up v) = realizedChart a (ULift.up w) := by
  let x : ChainSimplex (Fin (m + 1)) := ⟨w, fun i j _ _ => le_total i j⟩
  obtain ⟨l, f, v, _, hv, he⟩ := exists_chainChart x
  let u := SimplexCategory.mkHom f
  refine ⟨l, (chainSSet P).map u.op a, v, hv, ?_⟩
  refine (realizedChart_comp u a (ULift.up v)).trans ?_
  have hw : stdSimplex.map f v = w := congrArg Subtype.val he
  exact congrArg (fun z : stdSimplex ℝ (Fin (m + 1)) => realizedChart a (ULift.up z)) hw

theorem realizedChainChart_eq_of_weights {P : Type} [PartialOrder P] [Fintype P]
    {m n : ℕ} (a : Fin (m + 1) →o P) (b : Fin (n + 1) →o P)
    (w : stdSimplex ℝ (Fin (m + 1))) (v : stdSimplex ℝ (Fin (n + 1)))
    (hw : ∀ i, w i ≠ 0) (hb : Function.Injective b)
    (he : chainChart a w = chainChart b v) :
    realizedChart (m := Opposite.op (SimplexCategory.mk m)) (S := chainSSet P) a (ULift.up w) =
      realizedChart (m := Opposite.op (SimplexCategory.mk n)) (S := chainSSet P) b (ULift.up v) := by
  classical
  have hmap : stdSimplex.map a w = stdSimplex.map b v := congrArg Subtype.val he
  have hfactor (i : Fin (m + 1)) : ∃ j, b j = a i := by
    have h := stdSimplex_map_nonzero_at a w (hw i)
    rw [hmap] at h
    obtain ⟨j, hj, _⟩ := stdSimplex_map_nonzero b v h
    exact ⟨j, hj⟩
  choose q hq using hfactor
  let f : Fin (m + 1) →o Fin (n + 1) := ⟨q, by
    intro i j hij
    by_contra hn
    have hlt : q j < q i := lt_of_not_ge hn
    have hle : b (q j) ≤ b (q i) := b.monotone hlt.le
    have har : b (q i) ≤ b (q j) := by
      rw [hq, hq]
      exact a.monotone hij
    exact hlt.ne (hb (le_antisymm hle har))⟩
  have hbf : b ∘ f = a := funext hq
  have hpush : stdSimplex.map f w = v := by
    have hs : stdSimplex.map b (stdSimplex.map f w) = stdSimplex.map b v := by
      rw [stdSimplex.map_comp_apply, hbf, hmap]
    let r := Function.invFun b
    have hr : r ∘ b = id := funext (Function.leftInverse_invFun hb)
    have hback (z : stdSimplex ℝ (Fin (n + 1))) :
        stdSimplex.map r (stdSimplex.map b z) = z := by
      rw [stdSimplex.map_comp_apply, hr, stdSimplex.map_id_apply]
    have h := congrArg (stdSimplex.map r) hs
    simpa only [hback] using h
  let u := SimplexCategory.mkHom f
  have ha : (chainSSet P).map u.op b = a := by
    change b.comp f = a
    exact OrderHom.ext _ _ (funext hq)
  refine (congrArg (fun c : (chainSSet P).obj (Opposite.op (SimplexCategory.mk m)) =>
      realizedChart c (ULift.up w)) ha.symm).trans ?_
  refine (realizedChart_comp (S := chainSSet P) u b (ULift.up w)).trans ?_
  exact congrArg (fun z : stdSimplex ℝ (Fin (n + 1)) => realizedChart (m := Opposite.op (SimplexCategory.mk n)) (S := chainSSet P) b (ULift.up z)) hpush

theorem chainRealizationMap_injective (P : Type) [PartialOrder P] [Fintype P] :
    Function.Injective (chainRealizationMap P) := by
  intro x y he
  obtain ⟨n, b, v, hb, _, hc⟩ := exists_chainChart (chainRealizationMap P x)
  have canonical (z : SSet.toTop.obj (chainSSet P))
      (hz : chainRealizationMap P z = chainRealizationMap P x) :
      z = realizedChart (m := Opposite.op (SimplexCategory.mk n)) (S := chainSSet P) b (ULift.up v) := by
    obtain ⟨m, a, w, h⟩ := realizedChart_cover z
    obtain ⟨l, c, u, hu, heq⟩ := realizedChainChart_reduce (m := m.unop.len) a w.down
    have hc' : chainChart c u = chainChart b v := calc
      _ = chainRealizationMap P (realizedChart c (ULift.up u)) :=
        (chainRealizationMap_chart c u).symm
      _ = chainRealizationMap P z := congrArg (chainRealizationMap P) (heq.trans h)
      _ = chainRealizationMap P x := hz
      _ = _ := hc.symm
    exact (heq.trans h).symm.trans (realizedChainChart_eq_of_weights c b u v hu hb hc')
  exact (canonical x rfl).trans (canonical y he.symm).symm

theorem chainRealization_compact (P : Type) [PartialOrder P] [Fintype P] :
    CompactSpace (SSet.toTop.obj (chainSSet P)) := by
  let I := Σ n : Fin (Fintype.card P), Fin (n.val + 1) →o P
  let : Finite I := by
    change Finite (Σ n : Fin (Fintype.card P), Fin (n.val + 1) →o P)
    let (n : Fin (Fintype.card P)) : Finite (Fin (n.val + 1) →o P) :=
      Finite.of_injective _ DFunLike.coe_injective
    infer_instance
  let chart (i : I) (w : stdSimplex ℝ (Fin (i.1.val + 1))) :
      SSet.toTop.obj (chainSSet P) :=
    realizedChart (m := Opposite.op (SimplexCategory.mk i.1.val)) (S := chainSSet P) i.2 (ULift.up w)
  have hc : IsCompact (⋃ i : I, Set.range (chart i)) := by
    apply isCompact_iUnion
    intro i
    have hcont : Continuous (chart i) :=
      (realizedChart (m := Opposite.op (SimplexCategory.mk i.1.val))
        (S := chainSSet P) i.2).hom.continuous.comp Homeomorph.ulift.symm.continuous
    have hc' : CompactSpace (stdSimplex ℝ (Fin (i.1.val + 1))) :=
      isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ _)
    exact @isCompact_range _ _ _ _ hc' (chart i) hcont
  have he : (⋃ i : I, Set.range (chart i)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, f, w, hf, _, hw⟩ := exists_chainChart (chainRealizationMap P x)
    have hn : n < Fintype.card P := by
      have hh := Fintype.card_le_of_injective f hf
      simpa using hh
    refine Set.mem_iUnion.mpr ⟨⟨⟨n, hn⟩, f⟩, w, ?_⟩
    apply chainRealizationMap_injective P
    exact (chainRealizationMap_chart (m := Opposite.op (SimplexCategory.mk n)) f w).trans hw
  exact ⟨he ▸ hc⟩

noncomputable def chainRealizationHomeomorph (P : Type) [PartialOrder P] [Fintype P] :
    (SSet.toTop.obj (chainSSet P)) ≃ₜ ChainSimplex P := by
  letI := chainRealization_compact P
  exact (Equiv.ofBijective (chainRealizationMap P)
    ⟨chainRealizationMap_injective P, chainRealizationMap_surjective P⟩).toHomeomorphOfContinuousClosed
      (chainRealizationMap P).hom.continuous
      (fun s hs => (hs.isCompact.image (chainRealizationMap P).hom.continuous).isClosed)

theorem realizedChart_postcomp {S T : SSet} (g : S ⟶ T) {m : SimplexCategoryᵒᵖ}
    (a : S.obj m) (w : SimplexCategory.toTop.obj m.unop) :
    realizedChart (g.app m a) w = SSet.toTop.map g (realizedChart a w) := by
  have he : SSet.yonedaEquiv.symm (g.app m a) = SSet.yonedaEquiv.symm a ≫ g :=
    (SSet.yonedaEquiv_symm_comp a g).symm
  simp [realizedChart, he, Functor.map_comp]

def chainMap {P Q : Type} [Preorder P] [Preorder Q] (f : P →o Q) :
    chainSSet P ⟶ chainSSet Q where
  app _ := ↾fun a => f.comp a
  naturality := by
    intro l m g
    ext : 2
    funext a
    rfl

set_option maxHeartbeats 800000 in
theorem chainRealizationMap_map {P Q : Type} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (f : P →o Q) (z : SSet.toTop.obj (chainSSet P)) :
    (chainRealizationMap Q (SSet.toTop.map (chainMap f) z)).val =
      stdSimplex.map f (chainRealizationMap P z).val := by
  obtain ⟨m, a, w, rfl⟩ := realizedChart_cover z
  have hp := realizedChart_postcomp (chainMap f) a w
  have hq := chainRealizationMap_chart ((chainMap f).app m a) w.down
  have hs := chainRealizationMap_chart a w.down
  change (chainRealizationMap Q (SSet.toTop.map (chainMap f) (realizedChart a w))).val =
    stdSimplex.map f (chainRealizationMap P (realizedChart a w)).val
  erw [← hp, hq, hs]
  exact (stdSimplex.map_comp_apply (show Fin (m.unop.len + 1) →o P from a) f w.down).symm

end AlgebraicSimplex

open CategoryTheory
open scoped MonoidalCategory Simplicial

namespace AlgebraicSimplex

/-- A simplex of the product is a monotone string of pairs of vertices. -/
def prismChainEquiv (n : SimplexCategory) (m : SimplexCategoryᵒᵖ) :
    ((SSet.stdSimplex.obj n ⊗ Δ[1] : SSet).obj m) ≃
      (Fin (m.unop.len + 1) →o (Fin (n.len + 1) × Fin 2)) where
  toFun x := ⟨fun i => ((SSet.stdSimplex.objEquiv x.1).toOrderHom i,
      (SSet.stdSimplex.objEquiv x.2).toOrderHom i),
    fun _ _ h => ⟨(SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h,
      (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h⟩⟩
  invFun x :=
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i => (x i).1, fun _ _ h => (x.monotone h).1⟩),
     SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i => (x i).2, fun _ _ h => (x.monotone h).2⟩))
  left_inv x := by
    apply Prod.ext
    · apply SSet.stdSimplex.objEquiv.injective
      simp only [Equiv.apply_symm_apply]
      ext i : 3
      rfl
    · apply SSet.stdSimplex.objEquiv.injective
      simp only [Equiv.apply_symm_apply]
      ext i : 3
      rfl
  right_inv x := by
    apply OrderHom.ext
    funext i
    rfl

def prismChainIso (n : SimplexCategory) :
    SSet.stdSimplex.obj n ⊗ Δ[1] ≅ chainSSet (Fin (n.len + 1) × Fin 2) :=
  NatIso.ofComponents (fun m => (prismChainEquiv n m).toIso) (by
    intro l m f
    ext : 2
    funext a
    change prismChainEquiv n m
      (((SSet.stdSimplex.obj n).map f a.1), ((Δ[1] : SSet).map f a.2)) =
      (prismChainEquiv n l a).comp f.unop.toOrderHom
    rw [SSet.stdSimplex.map_apply, SSet.stdSimplex.map_apply]
    apply OrderHom.ext
    funext i
    rfl)

noncomputable def standardPrismMap (n : SimplexCategory) :
    C(stdSimplex ℝ (Fin (n.len + 1)) × unitInterval,
      SSet.toTop.obj (SSet.stdSimplex.obj n ⊗ Δ[1])) where
  toFun x := SSet.toTop.map (prismChainIso n).inv
    ((chainRealizationHomeomorph _).symm
      ⟨Prism.prismWeights (x.1, unitInterval.symm x.2),
        fun _ _ => Prism.prismWeight_chain x.1.property.1⟩)
  continuous_toFun := by
    apply (SSet.toTop.map (prismChainIso n).inv).hom.continuous.comp
    apply (chainRealizationHomeomorph _).symm.continuous.comp
    apply Continuous.subtype_mk
    exact (Prism.continuous_prismWeights _).comp
      (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))

theorem prismWeights_endpoint {n : ℕ} (w : stdSimplex ℝ (Fin n)) (k : Fin 2) (i : Fin n)
    (j : Fin 2) :
    Prism.prismWeight w.val (1 - (k.val : ℝ)) (i, j) = if j = k then w i else 0 := by
  let a := Prism.cumulativeWeight (Prism.extendWeights w.val) i.val
  let b := Prism.cumulativeWeight (Prism.extendWeights w.val) (i.val + 1)
  have hmono := Prism.cumulativeWeight_mono (Prism.extendWeights_nonneg w.property.1)
  have ha₀ : 0 ≤ a := by
    simpa [a, Prism.cumulativeWeight] using hmono (Nat.zero_le i.val)
  have hab : a ≤ b := hmono (Nat.le_succ i.val)
  have hb₁ : b ≤ 1 := by
    simpa [Prism.cumulativeWeight_extendWeights, w.property.2] using hmono i.isLt
  have hw : b - a = w.val i := by
    simp [a, b, Prism.cumulativeWeight, Finset.sum_range_succ, Prism.extendWeights, i.isLt]
  change (if j = 0 then Prism.lower (1 - (k.val : ℝ)) a b
    else Prism.upper (1 - (k.val : ℝ)) a b) = if j = k then w.val i else 0
  fin_cases k <;> fin_cases j <;>
    simp [Prism.lower, Prism.upper,
      min_eq_right (hab.trans hb₁), min_eq_right hb₁,
      max_eq_left (hab.trans hb₁), max_eq_left hb₁, min_eq_left ha₀,
      min_eq_left (ha₀.trans hab), max_eq_right ha₀, max_eq_right (ha₀.trans hab), hw]

def prismVertexMap {l m : SimplexCategory} (f : l ⟶ m) :
    (Fin (l.len + 1) × Fin 2) →o (Fin (m.len + 1) × Fin 2) :=
  ⟨fun p => (f.toOrderHom p.1, p.2), fun _ _ h => ⟨f.toOrderHom.monotone h.1, h.2⟩⟩

theorem prismChainIso_natural {l m : SimplexCategory} (f : l ⟶ m) :
    (SSet.stdSimplex.map f ▷ Δ[1]) ≫ (prismChainIso m).hom =
      (prismChainIso l).hom ≫ chainMap (prismVertexMap f) := by
  apply NatTrans.ext
  funext k
  ext : 2
  funext x
  change prismChainEquiv m k (((SSet.stdSimplex.map f).app k x.1), x.2) =
    (prismVertexMap f).comp (prismChainEquiv l k x)
  obtain ⟨a, ha⟩ := SSet.stdSimplex.objEquiv.symm.surjective x.1
  rw [← ha, ← SSet.stdSimplex.objEquiv_symm_comp]
  apply OrderHom.ext
  funext i
  change ((SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm (a ≫ f))).toOrderHom i,
    (SSet.stdSimplex.objEquiv x.2).toOrderHom i) =
    (f.toOrderHom ((SSet.stdSimplex.objEquiv x.1).toOrderHom i),
      (SSet.stdSimplex.objEquiv x.2).toOrderHom i)
  rw [← ha, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

noncomputable def standardPrismCoordinates (n : SimplexCategory) :
    SSet.toTop.obj (SSet.stdSimplex.obj n ⊗ Δ[1]) → ChainSimplex (Fin (n.len + 1) × Fin 2) :=
  fun x => chainRealizationMap _ (SSet.toTop.map (prismChainIso n).hom x)

theorem standardPrismCoordinates_injective (n : SimplexCategory) :
    Function.Injective (standardPrismCoordinates n) := by
  intro x y h
  have he := chainRealizationMap_injective _ h
  have h' := congrArg (fun w => SSet.toTop.map (prismChainIso n).inv w) he
  simpa [← TopCat.comp_app, ← Functor.map_comp] using h'

theorem standardPrismCoordinates_map (n : SimplexCategory)
    (x : stdSimplex ℝ (Fin (n.len + 1)) × unitInterval) :
    (standardPrismCoordinates n (standardPrismMap n x)).val =
      Prism.prismWeights (x.1, unitInterval.symm x.2) := by
  change (chainRealizationHomeomorph _ (SSet.toTop.map (prismChainIso n).hom
    (SSet.toTop.map (prismChainIso n).inv
      ((chainRealizationHomeomorph _).symm _)))).val = _
  rw [← TopCat.comp_app, ← Functor.map_comp, Iso.inv_hom_id]
  erw [SSet.toTop.map_id]
  exact
    congrArg Subtype.val ((chainRealizationHomeomorph _).apply_symm_apply
      ⟨Prism.prismWeights (x.1, unitInterval.symm x.2),
        fun _ _ => Prism.prismWeight_chain x.1.property.1⟩)

theorem prismWeights_push {l m : SimplexCategory} (f : l ⟶ m)
    (w : stdSimplex ℝ (Fin (l.len + 1))) (t : unitInterval) :
    stdSimplex.map (prismVertexMap f) (Prism.prismWeights (w, t)) =
      Prism.prismWeights (stdSimplex.map f.toOrderHom w, t) := by
  classical
  have hmap : (stdSimplex.map f.toOrderHom w).val = Prism.pushWeights f.toOrderHom w.val := by
    funext i
    change stdSimplex.map f.toOrderHom w i = _
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    rfl
  apply Subtype.ext
  funext p
  change stdSimplex.map (prismVertexMap f) (Prism.prismWeights (w, t)) p =
    Prism.prismWeight (stdSimplex.map f.toOrderHom w).val t.val p
  rw [hmap]
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
    Fintype.sum_prod_type]
  have hrow (i : Fin (l.len + 1)) :
      (∑ j : Fin 2, if prismVertexMap f (i, j) = p then Prism.prismWeight w.val t.val (i, j) else 0) =
        if f.toOrderHom i = p.1 then Prism.prismWeight w.val t.val (i, p.2) else 0 := by
    change (∑ j : Fin 2, if (f.toOrderHom i, j) = p then
      Prism.prismWeight w.val t.val (i, j) else 0) = _
    simp only [Prod.ext_iff]
    by_cases h : f.toOrderHom i = p.1 <;> simp [h]
  change (∑ i, ∑ j : Fin 2, if prismVertexMap f (i, j) = p then
    Prism.prismWeight w.val t.val (i, j) else 0) = _
  simp only [hrow]
  exact Prism.pushWeights_prismWeight f.toOrderHom.monotone w t p.1 p.2

theorem standardPrismCoordinates_natural {l m : SimplexCategory} (f : l ⟶ m)
    (z : SSet.toTop.obj (SSet.stdSimplex.obj l ⊗ Δ[1])) :
    (standardPrismCoordinates m (SSet.toTop.map (SSet.stdSimplex.map f ▷ Δ[1]) z)).val =
      stdSimplex.map (prismVertexMap f) (standardPrismCoordinates l z).val := by
  unfold standardPrismCoordinates
  have h := ConcreteCategory.congr_hom
    (congrArg (fun g => SSet.toTop.map g) (prismChainIso_natural f)) z
  simp only [Functor.map_comp, TopCat.comp_app] at h
  erw [h]
  exact chainRealizationMap_map (prismVertexMap f) (SSet.toTop.map (prismChainIso l).hom z)

theorem standardPrismMap_natural {l m : SimplexCategory} (f : l ⟶ m)
    (w : stdSimplex ℝ (Fin (l.len + 1))) (t : unitInterval) :
    SSet.toTop.map (SSet.stdSimplex.map f ▷ Δ[1]) (standardPrismMap l (w, t)) =
      standardPrismMap m (stdSimplex.map f.toOrderHom w, t) := by
  apply standardPrismCoordinates_injective m
  apply Subtype.ext
  rw [standardPrismCoordinates_natural, standardPrismCoordinates_map, standardPrismCoordinates_map]
  exact prismWeights_push f w (unitInterval.symm t)

noncomputable def standardPrismEndpoint (n : SimplexCategory) (k : Fin 2) :
    SSet.stdSimplex.obj n ⟶ SSet.stdSimplex.obj n ⊗ Δ[1] :=
  if k = 0 then SSet.ι₀ else SSet.ι₁

def prismEndpointVertices (n : SimplexCategory) (k : Fin 2) :
    Fin (n.len + 1) →o (Fin (n.len + 1) × Fin 2) :=
  ⟨fun i => (i, k), fun _ _ h => ⟨h, le_rfl⟩⟩

theorem standardPrismEndpoint_chart (n : ℕ) (k : Fin 2) :
    (SSet.yonedaEquiv ((standardPrismEndpoint (SimplexCategory.mk n) k) ≫
      (prismChainIso (SimplexCategory.mk n)).hom)) =
      prismEndpointVertices (SimplexCategory.mk n) k := by
  change prismChainEquiv (SimplexCategory.mk n) _
    ((standardPrismEndpoint (SimplexCategory.mk n) k).app _
      (SSet.stdSimplex.objEquiv.symm (𝟙 (SimplexCategory.mk n)))) = _
  apply OrderHom.ext
  funext i
  fin_cases k
  · change ((SSet.stdSimplex.objEquiv ((SSet.ι₀.app _ _).1)).toOrderHom i,
      (SSet.stdSimplex.objEquiv ((SSet.ι₀.app _ _).2)).toOrderHom i) = (i, 0)
    rfl
  · change ((SSet.stdSimplex.objEquiv ((SSet.ι₁.app _ _).1)).toOrderHom i,
      (SSet.stdSimplex.objEquiv ((SSet.ι₁.app _ _).2)).toOrderHom i) = (i, 1)
    rfl

theorem standardPrismMap_endpoint (n : ℕ) (k : Fin 2) (w : stdSimplex ℝ (Fin (n + 1))) :
    standardPrismMap (SimplexCategory.mk n) (w, ⟨k.val, by exact ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ k.isLt⟩⟩) =
      SSet.toTop.map (standardPrismEndpoint (SimplexCategory.mk n) k)
        (SSet.toTopSimplex.inv.app (SimplexCategory.mk n) (ULift.up w)) := by
  apply standardPrismCoordinates_injective
  apply Subtype.ext
  rw [standardPrismCoordinates_map]
  let g := standardPrismEndpoint (SimplexCategory.mk n) k ≫
    (prismChainIso (SimplexCategory.mk n)).hom
  have he : realizedChart (SSet.yonedaEquiv g) (ULift.up w) =
      SSet.toTop.map g (SSet.toTopSimplex.inv.app (SimplexCategory.mk n) (ULift.up w)) := by
    simp [realizedChart, Function.comp_def]
  have h := chainRealizationMap_chart (SSet.yonedaEquiv g) w
  rw [he] at h
  have hc : (standardPrismCoordinates (SimplexCategory.mk n)
      (SSet.toTop.map (standardPrismEndpoint (SimplexCategory.mk n) k)
        (SSet.toTopSimplex.inv.app (SimplexCategory.mk n) (ULift.up w)))).val =
        stdSimplex.map (prismEndpointVertices (SimplexCategory.mk n) k) w := by
    have hh := congrArg Subtype.val h
    change _ = (chainChart (SSet.yonedaEquiv g) w).val at hh
    erw [standardPrismEndpoint_chart n k] at hh
    unfold standardPrismCoordinates
    simp only [g, Functor.map_comp, TopCat.comp_app] at hh
    exact hh
  rw [hc]
  apply Subtype.ext
  funext p
  change Prism.prismWeight w.val (1 - (k.val : ℝ)) p =
    stdSimplex.map (prismEndpointVertices (SimplexCategory.mk n) k) w p
  rw [prismWeights_endpoint w k p.1 p.2, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_filter]
  classical
  change (if p.2 = k then w p.1 else 0) =
    ∑ i : Fin (n + 1), if (i, k) = p then w i else 0
  by_cases hk : p.2 = k
  · symm
    rw [if_pos hk, Finset.sum_eq_single p.1]
    · simp [Prod.ext_iff, hk]
    · intro i _ hi
      simp [Prod.ext_iff, hi]
    · simp
  · rw [if_neg hk]
    symm
    apply Finset.sum_eq_zero
    intro i _
    simp [Prod.ext_iff, Ne.symm hk]

noncomputable def prismChart {S : SSet} {m : SimplexCategoryᵒᵖ} (a : S.obj m) :
    C(stdSimplex ℝ (Fin (m.unop.len + 1)) × unitInterval, SSet.toTop.obj (S ⊗ Δ[1])) :=
  (SSet.toTop.map (SSet.yonedaEquiv.symm a ▷ Δ[1])).hom.comp (standardPrismMap m.unop)

theorem prismChart_natural {S : SSet} {l m : SimplexCategoryᵒᵖ} (f : l ⟶ m)
    (a : S.obj l) (w : stdSimplex ℝ (Fin (m.unop.len + 1))) (t : unitInterval) :
    prismChart (S.map f a) (w, t) = prismChart a (stdSimplex.map f.unop.toOrderHom w, t) := by
  have he : SSet.yonedaEquiv.symm (S.map f a) =
      SSet.stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm a :=
    (SSet.yonedaEquiv_symm_naturality_left f.unop a).symm
  unfold prismChart
  simp only [ContinuousMap.comp_apply, he, MonoidalCategory.comp_whiskerRight, Functor.map_comp,
    TopCat.hom_comp, ContinuousMap.comp_apply]
  exact congrArg (fun z => SSet.toTop.map (SSet.yonedaEquiv.symm a ▷ Δ[1]) z)
    (standardPrismMap_natural f.unop w t)

noncomputable def prismPathSingularMap (S : SSet) :
    S ⟶ TopCat.toSSet.obj (TopCat.of C(unitInterval, SSet.toTop.obj (S ⊗ Δ[1]))) where
  app m := ↾fun a => (TopCat.toSSetObjEquiv _ m).symm (prismChart a).curry
  naturality := by
    intro l m f
    ext : 2
    funext a
    let X := TopCat.of C(unitInterval, SSet.toTop.obj (S ⊗ Δ[1]))
    change (TopCat.toSSetObjEquiv X m).symm (prismChart (S.map f a)).curry =
      (TopCat.toSSet.obj X).map f.unop.op ((TopCat.toSSetObjEquiv X l).symm (prismChart a).curry)
    rw [TopCat.toSSetObjEquiv_symm_naturality]
    congr 1
    apply ContinuousMap.ext
    intro w
    apply ContinuousMap.ext
    intro t
    exact prismChart_natural f a w t

noncomputable def realizationPrism (S : SSet) :
    C((SSet.toTop.obj S) × unitInterval, SSet.toTop.obj (S ⊗ Δ[1])) :=
  ((sSetTopAdj.homEquiv _ _).symm (prismPathSingularMap S)).hom.uncurry

theorem realizationPrism_chart {S : SSet} {m : SimplexCategoryᵒᵖ} (a : S.obj m)
    (w : stdSimplex ℝ (Fin (m.unop.len + 1))) (t : unitInterval) :
    realizationPrism S (realizedChart a (ULift.up w), t) = prismChart a (w, t) := by
  let F := (sSetTopAdj.homEquiv _ _).symm (prismPathSingularMap S)
  have he : sSetTopAdj.homEquiv _ _ F = prismPathSingularMap S :=
    (sSetTopAdj.homEquiv _ _).apply_symm_apply _
  have h := congrArg (fun η : S ⟶ TopCat.toSSet.obj
    (TopCat.of C(unitInterval, SSet.toTop.obj (S ⊗ Δ[1]))) => η.app m a) he
  rw [Adjunction.homEquiv_unit] at h
  have hdown := congrArg ULift.down h
  change ((sSetTopAdj.unit.app S).app m a).down ≫ F =
    ((TopCat.toSSetObjEquiv _ m).symm (prismChart a).curry).down at hdown
  rw [sSetTopAdj_unit_app_app_down] at hdown
  exact congrArg (fun g : C(unitInterval, SSet.toTop.obj (S ⊗ Δ[1])) => g t)
    (ConcreteCategory.congr_hom hdown (ULift.up w))

noncomputable def prismEndpoint (S : SSet) (k : Fin 2) : S ⟶ S ⊗ Δ[1] :=
  if k = 0 then SSet.ι₀ else SSet.ι₁

def prismEndpointTime (k : Fin 2) : unitInterval :=
  ⟨k.val, Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ k.isLt⟩

theorem prismEndpoint_natural {S T : SSet} (g : S ⟶ T) (k : Fin 2) :
    prismEndpoint S k ≫ g ▷ Δ[1] = g ≫ prismEndpoint T k := by
  by_cases hk : k = 0 <;> simp [prismEndpoint, hk]

theorem realizationPrism_endpoint (S : SSet) (k : Fin 2) (z : SSet.toTop.obj S) :
    realizationPrism S (z, prismEndpointTime k) = SSet.toTop.map (prismEndpoint S k) z := by
  obtain ⟨m, a, w, rfl⟩ := realizedChart_cover z
  have he := realizationPrism_chart a w.down (prismEndpointTime k)
  change realizationPrism S (realizedChart a w, prismEndpointTime k) = _ at he
  rw [he]
  have h := standardPrismMap_endpoint m.unop.len k w.down
  change standardPrismMap m.unop (w.down, prismEndpointTime k) =
    SSet.toTop.map (prismEndpoint (SSet.stdSimplex.obj m.unop) k)
      (SSet.toTopSimplex.inv.app m.unop w) at h
  unfold prismChart realizedChart
  simp only [ContinuousMap.comp_apply]
  erw [h]
  have hn := ConcreteCategory.congr_hom (congrArg (fun g => SSet.toTop.map g)
    (prismEndpoint_natural (SSet.yonedaEquiv.symm a) k)) (SSet.toTopSimplex.inv.app m.unop w)
  simpa only [Functor.map_comp, TopCat.comp_app] using hn

noncomputable def realizeHomotopy {S T : SSet} {f g : S ⟶ T} (H : SSet.Homotopy f g) :
    ContinuousMap.Homotopy (SSet.toTop.map f).hom (SSet.toTop.map g).hom where
  toContinuousMap := (SSet.toTop.map H.h).hom.comp
    ((realizationPrism S).comp ⟨Prod.swap, continuous_snd.prodMk continuous_fst⟩)
  map_zero_left z := by
    change SSet.toTop.map H.h (realizationPrism S (z, 0)) = SSet.toTop.map f z
    have ht : prismEndpointTime 0 = 0 := by
      apply Subtype.ext
      norm_num [prismEndpointTime]
    rw [← ht, realizationPrism_endpoint]
    erw [← TopCat.comp_app, ← SSet.toTop.map_comp]
    exact ConcreteCategory.congr_hom (congrArg (fun f => SSet.toTop.map f) H.h₀) z
  map_one_left z := by
    change SSet.toTop.map H.h (realizationPrism S (z, 1)) = SSet.toTop.map g z
    have ht : prismEndpointTime 1 = 1 := by
      apply Subtype.ext
      norm_num [prismEndpointTime]
    rw [← ht, realizationPrism_endpoint]
    erw [← TopCat.comp_app, ← SSet.toTop.map_comp]
    exact ConcreteCategory.congr_hom (congrArg (fun f => SSet.toTop.map f) H.h₁) z

end AlgebraicSimplex

open CategoryTheory

namespace AlgebraicSimplex

noncomputable def vertexRealizationEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv (SSet.toTop.obj (tupleSimplicialSet.{0} n))
      (SSet.toTop.obj (vertexSimplicialSet n)) where
  toFun := (SSet.toTop.map (vertexSelection n)).hom
  invFun := (SSet.toTop.map (affineSection n)).hom
  left_inv := by
    have h := (realizeHomotopy (interpolationHomotopy n)).symm
    have hi := congrArg TopCat.Hom.hom (SSet.toTop.map_id (tupleSimplicialSet.{0} n))
    erw [hi] at h
    change Nonempty (((SSet.toTop.map (affineSection n)).hom.comp
      (SSet.toTop.map (vertexSelection n)).hom).Homotopy
       (TopCat.Hom.hom (𝟙 (SSet.toTop.obj (tupleSimplicialSet.{0} n)))))
    simpa only [Functor.map_comp, TopCat.hom_comp] using Nonempty.intro h
  right_inv := by
    have h := congrArg (fun f => (SSet.toTop.map f).hom) (affineSection_vertexSelection n)
    have hi := congrArg TopCat.Hom.hom (SSet.toTop.map_id (vertexSimplicialSet n))
    simp only [Functor.map_comp, TopCat.hom_comp] at h
    rw [h.trans hi]
    exact ⟨ContinuousMap.Homotopy.refl _⟩

/-- A point on the topological simplex boundary has a zero barycentric coordinate. -/
abbrev SimplexBoundary (n : ℕ) :=
  {w : stdSimplex ℝ (Fin (n + 1)) // ∃ i, w i = 0}

noncomputable def boundaryChart {m n : ℕ} (a : VertexTuple m n) :
    C(stdSimplex ℝ (Fin (m + 1)), SimplexBoundary n) where
  toFun w := ⟨stdSimplex.map a.val w, by
    obtain ⟨i, hi⟩ := a.property
    refine ⟨i, ?_⟩
    by_contra hn
    obtain ⟨j, hj, _⟩ := stdSimplex_map_nonzero a.val w hn
    exact hi j hj⟩
  continuous_toFun := (stdSimplex.continuous_map a.val).subtype_mk _

theorem boundaryChart_natural {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (a : VertexTuple m n) (w : stdSimplex ℝ (Fin (l + 1))) :
    boundaryChart (VertexTuple.pullback f a) w = boundaryChart a (stdSimplex.map f w) := by
  apply Subtype.ext
  exact (stdSimplex.map_comp_apply f a.val w).symm

noncomputable def boundarySingularMap (n : ℕ) :
    vertexSimplicialSet n ⟶ TopCat.toSSet.obj (TopCat.of (SimplexBoundary n)) where
  app m := ↾fun a => (TopCat.toSSetObjEquiv (TopCat.of (SimplexBoundary n)) m).symm (boundaryChart a)
  naturality := by
    intro l m f
    ext : 2
    funext a
    let X := TopCat.of (SimplexBoundary n)
    change (X.toSSetObjEquiv m).symm (boundaryChart (VertexTuple.pullback f.unop.toOrderHom a)) =
      (TopCat.toSSet.obj X).map f.unop.op ((X.toSSetObjEquiv l).symm (boundaryChart a))
    rw [TopCat.toSSetObjEquiv_symm_naturality]
    congr 1
    apply ContinuousMap.ext
    intro w
    exact boundaryChart_natural f.unop.toOrderHom a w

noncomputable def boundaryRealizationMap (n : ℕ) :
    SSet.toTop.obj (vertexSimplicialSet n) ⟶ TopCat.of (SimplexBoundary n) :=
  (sSetTopAdj.homEquiv _ _).symm (boundarySingularMap n)

theorem boundaryRealizationMap_chart {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (a : (vertexSimplicialSet n).obj m) (w : stdSimplex ℝ (Fin (m.unop.len + 1))) :
    boundaryRealizationMap n (realizedChart a (ULift.up w)) = boundaryChart a w := by
  let X := TopCat.of (SimplexBoundary n)
  let F := boundaryRealizationMap n
  have he : sSetTopAdj.homEquiv _ _ F = boundarySingularMap n :=
    (sSetTopAdj.homEquiv _ _).apply_symm_apply _
  have h := congrArg (fun η : vertexSimplicialSet n ⟶ TopCat.toSSet.obj X => η.app m a) he
  rw [Adjunction.homEquiv_unit] at h
  have hdown := congrArg ULift.down h
  change ((sSetTopAdj.unit.app (vertexSimplicialSet n)).app m a).down ≫ F =
    ((X.toSSetObjEquiv m).symm (boundaryChart a)).down at hdown
  rw [sSetTopAdj_unit_app_app_down] at hdown
  exact ConcreteCategory.congr_hom hdown (ULift.up w)

theorem exists_increasing_boundaryChart {n : ℕ} (x : SimplexBoundary n) :
    ∃ (m : ℕ) (f : Fin (m + 1) →o Fin (n + 1)) (h : ∃ i, ∀ j, f j ≠ i)
      (w : stdSimplex ℝ (Fin (m + 1))), Function.Injective f ∧ (∀ j, w j ≠ 0) ∧
        boundaryChart (⟨f, h⟩ : VertexTuple m n) w = x := by
  let y : ChainSimplex (Fin (n + 1)) := ⟨x.val, fun i j _ _ => le_total i j⟩
  obtain ⟨m, f, w, hf, hw, he⟩ := exists_chainChart y
  have he' : stdSimplex.map f w = x.val := congrArg Subtype.val he
  obtain ⟨i, hi⟩ := x.property
  have h : ∀ j, f j ≠ i := by
    intro j hj
    have hn := stdSimplex_map_nonzero_at f w (hw j)
    rw [he', hj] at hn
    exact hn hi
  refine ⟨m, f, ⟨i, h⟩, w, hf, hw, ?_⟩
  exact Subtype.ext he'

theorem boundaryRealizationMap_surjective (n : ℕ) :
    Function.Surjective (boundaryRealizationMap n) := by
  intro x
  obtain ⟨m, f, h, w, _, _, he⟩ := exists_increasing_boundaryChart x
  let a : (vertexSimplicialSet n).obj (Opposite.op (SimplexCategory.mk m)) := ⟨f, h⟩
  exact ⟨realizedChart a (ULift.up w), (boundaryRealizationMap_chart a w).trans he⟩

noncomputable def vertexChartPoint {m n : ℕ} (a : VertexTuple m n)
    (w : stdSimplex ℝ (Fin (m + 1))) : SSet.toTop.obj (vertexSimplicialSet n) :=
  realizedChart (m := Opposite.op (SimplexCategory.mk m)) (S := vertexSimplicialSet n) a (ULift.up w)

theorem vertexChartPoint_comp {l m n : ℕ} (f : Fin (l + 1) →o Fin (m + 1))
    (a : VertexTuple m n) (w : stdSimplex ℝ (Fin (l + 1))) :
    vertexChartPoint (VertexTuple.pullback f a) w = vertexChartPoint a (stdSimplex.map f w) :=
  realizedChart_comp (S := vertexSimplicialSet n) (SimplexCategory.mkHom f) a (ULift.up w)

theorem vertexChartPoint_reduce {m : ℕ}
    (w : stdSimplex ℝ (Fin (m + 1))) :
    ∃ (l : ℕ) (f : Fin (l + 1) →o Fin (m + 1)) (v : stdSimplex ℝ (Fin (l + 1))),
      (∀ i, v i ≠ 0) ∧ stdSimplex.map f v = w := by
  let x : ChainSimplex (Fin (m + 1)) := ⟨w, fun i j _ _ => le_total i j⟩
  obtain ⟨l, f, v, _, hv, he⟩ := exists_chainChart x
  exact ⟨l, f, v, hv, congrArg Subtype.val he⟩

theorem vertexChartPoint_eq_of_weights {m l n : ℕ}
    (a : VertexTuple m n) (b : VertexTuple l n)
    (w : stdSimplex ℝ (Fin (m + 1))) (v : stdSimplex ℝ (Fin (l + 1)))
    (ha : Monotone a.val) (hbM : Monotone b.val) (hb : Function.Injective b.val)
    (hw : ∀ i, w i ≠ 0) (he : boundaryChart a w = boundaryChart b v) :
    vertexChartPoint a w = vertexChartPoint b v := by
  classical
  have hmap : stdSimplex.map a.val w = stdSimplex.map b.val v := congrArg Subtype.val he
  have hfactor (i : Fin (m + 1)) : ∃ j, b.val j = a.val i := by
    have h := stdSimplex_map_nonzero_at a.val w (hw i)
    rw [hmap] at h
    obtain ⟨j, hj, _⟩ := stdSimplex_map_nonzero b.val v h
    exact ⟨j, hj⟩
  choose q hq using hfactor
  let f : Fin (m + 1) →o Fin (l + 1) := ⟨q, by
    intro i j hij
    by_contra hn
    have hlt : q j < q i := lt_of_not_ge hn
    have hle : b.val (q j) ≤ b.val (q i) := hbM hlt.le
    have har : b.val (q i) ≤ b.val (q j) := by
      rw [hq, hq]
      exact ha hij
    exact hlt.ne (hb (le_antisymm hle har))⟩
  have hbf : b.val ∘ f = a.val := funext hq
  have hpush : stdSimplex.map f w = v := by
    have hs : stdSimplex.map b.val (stdSimplex.map f w) = stdSimplex.map b.val v := by
      rw [stdSimplex.map_comp_apply, hbf, hmap]
    let r := Function.invFun b.val
    have hr : r ∘ b.val = id := funext (Function.leftInverse_invFun hb)
    have hback (z : stdSimplex ℝ (Fin (l + 1))) :
        stdSimplex.map r (stdSimplex.map b.val z) = z := by
      rw [stdSimplex.map_comp_apply, hr, stdSimplex.map_id_apply]
    have h := congrArg (stdSimplex.map r) hs
    simpa only [hback] using h
  have hae : VertexTuple.pullback f b = a := Subtype.ext hbf
  rw [← hae, vertexChartPoint_comp, hpush]

theorem exists_increasing_boundaryRepresentative {n : ℕ} (x : SimplexBoundary n) :
    ∃ z : SSet.toTop.obj (vertexSimplicialSet n),
      ∃ (m : ℕ) (b : VertexTuple m n) (v : stdSimplex ℝ (Fin (m + 1))),
        Monotone b.val ∧ Function.Injective b.val ∧ boundaryChart b v = x ∧ vertexChartPoint b v = z := by
  obtain ⟨m, f, h, v, hf, _, he⟩ := exists_increasing_boundaryChart x
  exact ⟨vertexChartPoint ⟨f, h⟩ v, m, ⟨f, h⟩, v, f.monotone, hf, he, rfl⟩

noncomputable def boundarySection {n : ℕ} (x : SimplexBoundary n) :
    SSet.toTop.obj (vertexSimplicialSet n) :=
  Classical.choose (exists_increasing_boundaryRepresentative x)

theorem boundarySection_chart {m n : ℕ} (a : VertexTuple m n)
    (w : stdSimplex ℝ (Fin (m + 1))) (ha : Monotone a.val) :
    boundarySection (boundaryChart a w) = vertexChartPoint a w := by
  obtain ⟨l, b, v, hbM, hb, hv, he⟩ :=
    Classical.choose_spec (exists_increasing_boundaryRepresentative (boundaryChart a w))
  change vertexChartPoint b v = boundarySection (boundaryChart a w) at he
  rw [← he]
  obtain ⟨k, f, u, hu, hw⟩ := vertexChartPoint_reduce w
  have hh : boundaryChart (VertexTuple.pullback f a) u = boundaryChart b v := by
    rw [boundaryChart_natural, hw, hv]
  have h := vertexChartPoint_eq_of_weights (VertexTuple.pullback f a) b u v
    (ha.comp f.monotone) hbM hb hu hh
  rw [vertexChartPoint_comp, hw] at h
  exact h.symm

theorem boundarySection_rightInverse {n : ℕ} :
    Function.RightInverse (boundarySection (n := n)) (boundaryRealizationMap n) := by
  intro x
  obtain ⟨m, b, v, _, _, hv, he⟩ :=
    Classical.choose_spec (exists_increasing_boundaryRepresentative x)
  change vertexChartPoint b v = boundarySection x at he
  rw [← he]
  exact (boundaryRealizationMap_chart (m := Opposite.op (SimplexCategory.mk m)) b v).trans hv

theorem continuous_vertexChartPoint {m n : ℕ} (a : VertexTuple m n) :
    Continuous (vertexChartPoint a) :=
  (realizedChart (m := Opposite.op (SimplexCategory.mk m))
    (S := vertexSimplicialSet n) a).hom.continuous.comp Homeomorph.ulift.symm.continuous

theorem continuous_boundarySection (n : ℕ) : Continuous (boundarySection (n := n)) := by
  let I := Σ m : Fin (n + 1), {a : VertexTuple m.val n // Monotone a.val}
  let : Finite I := by
    change Finite (Σ m : Fin (n + 1), {a : VertexTuple m.val n // Monotone a.val})
    infer_instance
  rw [continuous_iff_isClosed]
  intro s hs
  let piece (i : I) := (boundaryChart i.2.val) '' (vertexChartPoint i.2.val ⁻¹' s)
  have he : boundarySection ⁻¹' s = ⋃ i : I, piece i := by
    ext x
    constructor
    · intro hx
      obtain ⟨m, f, h, v, hf, _, hv⟩ := exists_increasing_boundaryChart x
      have hm : m < n + 1 := by
        have hcard := Fintype.card_le_of_injective f hf
        simpa using hcard
      let a : VertexTuple m n := ⟨f, h⟩
      refine Set.mem_iUnion.mpr ⟨⟨⟨m, hm⟩, ⟨a, f.monotone⟩⟩, v, ?_, hv⟩
      change vertexChartPoint a v ∈ s
      rw [← boundarySection_chart a v f.monotone, hv]
      exact hx
    · intro hx
      obtain ⟨i, v, hv, rfl⟩ := Set.mem_iUnion.mp hx
      change boundarySection (boundaryChart i.2.val v) ∈ s
      rw [boundarySection_chart _ _ i.2.property]
      exact hv
  rw [he]
  apply IsCompact.isClosed
  apply isCompact_iUnion
  intro i
  have hc : CompactSpace (stdSimplex ℝ (Fin (i.1.val + 1))) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ _)
  have hs' := hs.preimage (continuous_vertexChartPoint i.2.val)
  exact (hs'.isCompact).image (boundaryChart i.2.val).continuous

def joinedTuple {m l n : ℕ} (a : VertexTuple m n) (b : VertexTuple l n)
    (h : ∃ i, (∀ j, a.val j ≠ i) ∧ (∀ j, b.val j ≠ i)) : VertexTuple (m + 1 + l) n :=
  ⟨Fin.append (m := m + 1) (n := l + 1) a.val b.val, by
    obtain ⟨i, ha, hb⟩ := h
    refine ⟨i, fun j => Fin.addCases (m := m + 1) (n := l + 1) ?_ ?_ j⟩
    · intro k
      simpa using ha k
    · intro k
      simpa using hb k⟩

noncomputable def joinedWeights {m l : ℕ} (w : stdSimplex ℝ (Fin m))
    (v : stdSimplex ℝ (Fin l)) (t : unitInterval) : stdSimplex ℝ (Fin (m + l)) :=
  let w' := stdSimplex.map (Fin.castAdd l) w
  let v' := stdSimplex.map (Fin.natAdd m) v
  ⟨(1 - t.val) • w'.val + t.val • v'.val,
    convex_stdSimplex ℝ _ w'.property v'.property (sub_nonneg.mpr t.property.2)
      t.property.1 (sub_add_cancel _ _)⟩

theorem continuous_joinedWeights (m l : ℕ) :
    Continuous (fun x : stdSimplex ℝ (Fin m) × stdSimplex ℝ (Fin l) × unitInterval =>
      joinedWeights x.1 x.2.1 x.2.2) := by
  apply Continuous.subtype_mk
  have hw := continuous_subtype_val.comp
    ((stdSimplex.continuous_map (S := ℝ) (Fin.castAdd l)).comp
      (continuous_fst : Continuous (Prod.fst :
        stdSimplex ℝ (Fin m) × stdSimplex ℝ (Fin l) × unitInterval → stdSimplex ℝ (Fin m))))
  have hv := continuous_subtype_val.comp
    ((stdSimplex.continuous_map (S := ℝ) (Fin.natAdd m)).comp
      (continuous_snd.fst : Continuous (fun x : stdSimplex ℝ (Fin m) ×
        stdSimplex ℝ (Fin l) × unitInterval => x.2.1)))
  have ht : Continuous (fun x : stdSimplex ℝ (Fin m) × stdSimplex ℝ (Fin l) × unitInterval =>
      x.2.2.val) := continuous_subtype_val.comp continuous_snd.snd
  exact ((continuous_const.sub ht).smul hw).add (ht.smul hv)

@[simp] theorem joinedWeights_zero {m l : ℕ} (w : stdSimplex ℝ (Fin m))
    (v : stdSimplex ℝ (Fin l)) :
    joinedWeights w v 0 = stdSimplex.map (Fin.castAdd l) w := by
  apply Subtype.ext
  change (1 - (0 : ℝ)) • _ + (0 : ℝ) • _ = _
  simp

@[simp] theorem joinedWeights_one {m l : ℕ} (w : stdSimplex ℝ (Fin m))
    (v : stdSimplex ℝ (Fin l)) :
    joinedWeights w v 1 = stdSimplex.map (Fin.natAdd m) v := by
  apply Subtype.ext
  change (1 - (1 : ℝ)) • _ + (1 : ℝ) • _ = _
  simp

theorem map_joinedWeights {m l m' l' : ℕ} (f : Fin m → Fin m') (g : Fin l → Fin l')
    (h : Fin (m + l) → Fin (m' + l')) (hf : h ∘ Fin.castAdd l = Fin.castAdd l' ∘ f)
    (hg : h ∘ Fin.natAdd m = Fin.natAdd m' ∘ g)
    (w : stdSimplex ℝ (Fin m)) (v : stdSimplex ℝ (Fin l)) (t : unitInterval) :
    stdSimplex.map h (joinedWeights w v t) =
      joinedWeights (stdSimplex.map f w) (stdSimplex.map g v) t := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ h
    ((1 - t.val) • (stdSimplex.map (Fin.castAdd l) w).val +
      t.val • (stdSimplex.map (Fin.natAdd m) v).val) =
    (1 - t.val) • (stdSimplex.map (Fin.castAdd l') (stdSimplex.map f w)).val +
      t.val • (stdSimplex.map (Fin.natAdd m') (stdSimplex.map g v)).val
  simp only [map_add, map_smul]
  change (1 - t.val) • (stdSimplex.map h (stdSimplex.map (Fin.castAdd l) w)).val +
    t.val • (stdSimplex.map h (stdSimplex.map (Fin.natAdd m) v)).val = _
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply, hf, hg,
    ← stdSimplex.map_comp_apply, ← stdSimplex.map_comp_apply]

noncomputable def joinedChart {m l n : ℕ} (a : VertexTuple m n) (b : VertexTuple l n)
    (h : ∃ i, (∀ j, a.val j ≠ i) ∧ (∀ j, b.val j ≠ i)) :
    C(stdSimplex ℝ (Fin (m + 1)) × stdSimplex ℝ (Fin (l + 1)) × unitInterval,
      SSet.toTop.obj (vertexSimplicialSet n)) :=
  ⟨fun x => vertexChartPoint (joinedTuple a b h) (joinedWeights (m := m + 1) (l := l + 1) x.1 x.2.1 x.2.2),
    (continuous_vertexChartPoint (joinedTuple a b h)).comp (continuous_joinedWeights _ _)⟩

theorem joinedChart_zero {m l n : ℕ} (a : VertexTuple m n) (b : VertexTuple l n)
    (h : ∃ i, (∀ j, a.val j ≠ i) ∧ (∀ j, b.val j ≠ i))
    (w : stdSimplex ℝ (Fin (m + 1))) (v : stdSimplex ℝ (Fin (l + 1))) :
    joinedChart a b h (w, v, 0) = vertexChartPoint a w := by
  let f := (Fin.castAddOrderEmb (n := m + 1) (l + 1)).toOrderHom
  have ha : VertexTuple.pullback f (joinedTuple a b h) = a := by
    apply Subtype.ext
    funext j
    exact Fin.append_left a.val b.val j
  change vertexChartPoint (joinedTuple a b h) (joinedWeights (m := m + 1) (l := l + 1) w v 0) = _
  rw [joinedWeights_zero]
  exact (vertexChartPoint_comp f (joinedTuple a b h) w).symm.trans
    (congrArg (fun c => vertexChartPoint c w) ha)

theorem joinedChart_one {m l n : ℕ} (a : VertexTuple m n) (b : VertexTuple l n)
    (h : ∃ i, (∀ j, a.val j ≠ i) ∧ (∀ j, b.val j ≠ i))
    (w : stdSimplex ℝ (Fin (m + 1))) (v : stdSimplex ℝ (Fin (l + 1))) :
    joinedChart a b h (w, v, 1) = vertexChartPoint b v := by
  let f := (Fin.natAddOrderEmb (m := l + 1) (m + 1)).toOrderHom
  have hb : VertexTuple.pullback f (joinedTuple a b h) = b := by
    apply Subtype.ext
    funext j
    exact Fin.append_right a.val b.val j
  change vertexChartPoint (joinedTuple a b h) (joinedWeights (m := m + 1) (l := l + 1) w v 1) = _
  rw [joinedWeights_one]
  exact (vertexChartPoint_comp f (joinedTuple a b h) v).symm.trans
    (congrArg (fun c => vertexChartPoint c v) hb)

def joinedOrderHom {m l m' l' : ℕ} (f : Fin m →o Fin m') (g : Fin l →o Fin l') :
    Fin (m + l) →o Fin (m' + l') where
  toFun := Fin.append (Fin.castAdd l' ∘ f) (Fin.natAdd m' ∘ g)
  monotone' := by
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases
    case left.left i j =>
      intro h
      simp only [Fin.append_left, Function.comp_apply]
      exact (Fin.strictMono_castAdd l').monotone (f.monotone h)
    case left.right i j =>
      intro _
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply]
      change (f i).val ≤ m' + (g j).val
      have := (f i).isLt
      omega
    case right.left i j =>
      intro h
      change m + i.val ≤ j.val at h
      omega
    case right.right i j =>
      intro h
      simpa using g.monotone (by simpa using h)

@[simp] theorem joinedOrderHom_left {m l m' l' : ℕ} (f : Fin m →o Fin m')
    (g : Fin l →o Fin l') (i : Fin m) :
    joinedOrderHom f g (Fin.castAdd l i) = Fin.castAdd l' (f i) :=
  Fin.append_left _ _ i

@[simp] theorem joinedOrderHom_right {m l m' l' : ℕ} (f : Fin m →o Fin m')
    (g : Fin l →o Fin l') (i : Fin l) :
    joinedOrderHom f g (Fin.natAdd m i) = Fin.natAdd m' (g i) :=
  Fin.append_right _ _ i

theorem joinedChart_natural {m l m' l' n : ℕ}
    (f : Fin (m + 1) →o Fin (m' + 1)) (g : Fin (l + 1) →o Fin (l' + 1))
    (a : VertexTuple m' n) (b : VertexTuple l' n)
    (h : ∃ i, (∀ j, a.val j ≠ i) ∧ (∀ j, b.val j ≠ i))
    (h' : ∃ i, (∀ j, (VertexTuple.pullback f a).val j ≠ i) ∧
      (∀ j, (VertexTuple.pullback g b).val j ≠ i))
    (w : stdSimplex ℝ (Fin (m + 1))) (v : stdSimplex ℝ (Fin (l + 1))) (t : unitInterval) :
    joinedChart (VertexTuple.pullback f a) (VertexTuple.pullback g b) h' (w, v, t) =
      joinedChart a b h (stdSimplex.map f w, stdSimplex.map g v, t) := by
  let u := joinedOrderHom f g
  have he : VertexTuple.pullback u (joinedTuple a b h) =
      joinedTuple (VertexTuple.pullback f a) (VertexTuple.pullback g b) h' := by
    apply Subtype.ext
    funext j
    refine Fin.addCases (m := m + 1) (n := l + 1) ?_ ?_ j
    · intro i
      change Fin.append a.val b.val (u (Fin.castAdd (l + 1) i)) =
        Fin.append (a.val ∘ f) (b.val ∘ g) (Fin.castAdd (l + 1) i)
      simp [u]
    · intro i
      change Fin.append a.val b.val (u (Fin.natAdd (m + 1) i)) =
        Fin.append (a.val ∘ f) (b.val ∘ g) (Fin.natAdd (m + 1) i)
      simp [u]
  change vertexChartPoint _ (joinedWeights (m := m + 1) (l := l + 1) w v t) =
    vertexChartPoint _ (joinedWeights (m := m' + 1) (l := l' + 1) _ _ t)
  rw [← he, vertexChartPoint_comp]
  congr 1
  apply map_joinedWeights f g u
  · funext j
    simp [u]
  · funext j
    simp [u]

structure SortedLabels {m n : ℕ} (a : VertexTuple m n) where
  len : ℕ
  tuple : VertexTuple len n
  increasing : StrictMono tuple.val
  factor : Fin (m + 1) → Fin (len + 1)
  factor_spec : tuple.val ∘ factor = a.val
  occurs : ∀ i, ∃ j, a.val j = tuple.val i

noncomputable def sortedLabels {m n : ℕ} (a : VertexTuple m n) : SortedLabels a := by
  classical
  let A := Set.range a.val
  letI : Fintype A := Fintype.ofFinite A
  have hn : Nonempty A := ⟨⟨a.val 0, ⟨0, rfl⟩⟩⟩
  let l := Fintype.card A - 1
  have hl : Fintype.card A = l + 1 := by
    have := Fintype.card_pos_iff.mpr hn
    dsimp [l]
    omega
  let e := Fintype.orderIsoFinOfCardEq A hl
  let b : VertexTuple l n := ⟨fun i => (e i).val, by
    obtain ⟨i, hi⟩ := a.property
    refine ⟨i, fun j hj => ?_⟩
    obtain ⟨k, hk⟩ := (e j).property
    exact hi k (hk.trans hj)⟩
  refine ⟨l, b, fun _ _ h => e.strictMono h, fun j => e.symm ⟨a.val j, ⟨j, rfl⟩⟩,
    ?_, fun i => (e i).property⟩
  funext j
  exact congrArg Subtype.val (e.apply_symm_apply ⟨a.val j, ⟨j, rfl⟩⟩)

theorem sortedLabels_share_missing {m n : ℕ} (a : VertexTuple m n) :
    ∃ i, (∀ j, a.val j ≠ i) ∧ (∀ j, (sortedLabels a).tuple.val j ≠ i) := by
  obtain ⟨i, hi⟩ := a.property
  refine ⟨i, hi, fun j hj => ?_⟩
  obtain ⟨k, hk⟩ := (sortedLabels a).occurs j
  exact hi k (hk.trans hj)

theorem sortedRefinement_exists {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (a : VertexTuple m n) (i : Fin ((sortedLabels (VertexTuple.pullback f a)).len + 1)) :
    ∃ j, (sortedLabels a).tuple.val j = (sortedLabels (VertexTuple.pullback f a)).tuple.val i := by
  obtain ⟨k, hk⟩ := (sortedLabels (VertexTuple.pullback f a)).occurs i
  exact ⟨(sortedLabels a).factor (f k),
    (congr_fun (sortedLabels a).factor_spec (f k)).trans hk⟩

noncomputable def sortedRefinement {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1)) (a : VertexTuple m n) :
    Fin ((sortedLabels (VertexTuple.pullback f a)).len + 1) →o Fin ((sortedLabels a).len + 1) :=
  ⟨fun i => Classical.choose (sortedRefinement_exists f a i), by
    intro i j hij
    apply (sortedLabels a).increasing.le_iff_le.mp
    rw [Classical.choose_spec (sortedRefinement_exists f a i),
      Classical.choose_spec (sortedRefinement_exists f a j)]
    exact (sortedLabels (VertexTuple.pullback f a)).increasing.monotone hij⟩

theorem sortedRefinement_spec {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1)) (a : VertexTuple m n) :
    VertexTuple.pullback (sortedRefinement f a) (sortedLabels a).tuple =
      (sortedLabels (VertexTuple.pullback f a)).tuple := by
  classical
  apply Subtype.ext
  funext i
  exact Classical.choose_spec (sortedRefinement_exists f a i)

theorem sortedRefinement_factor {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1)) (a : VertexTuple m n) :
    sortedRefinement f a ∘ (sortedLabels (VertexTuple.pullback f a)).factor =
      (sortedLabels a).factor ∘ f := by
  funext i
  apply (sortedLabels a).increasing.injective
  have h := congrArg (fun z : VertexTuple _ n => z.val
    ((sortedLabels (VertexTuple.pullback f a)).factor i)) (sortedRefinement_spec f a)
  exact h.trans ((congr_fun (sortedLabels (VertexTuple.pullback f a)).factor_spec i).trans
    (congr_fun (sortedLabels a).factor_spec (f i)).symm)

noncomputable def sortedChartHomotopy {m n : ℕ} (a : VertexTuple m n) :
    C(stdSimplex ℝ (Fin (m + 1)) × unitInterval, SSet.toTop.obj (vertexSimplicialSet n)) :=
  ⟨fun x => joinedChart a (sortedLabels a).tuple (sortedLabels_share_missing a)
      (x.1, stdSimplex.map (sortedLabels a).factor x.1, x.2),
    (joinedChart a (sortedLabels a).tuple (sortedLabels_share_missing a)).continuous.comp
      (continuous_fst.prodMk (((stdSimplex.continuous_map (sortedLabels a).factor).comp
        continuous_fst).prodMk continuous_snd))⟩

theorem sortedChartHomotopy_natural {l m n : ℕ} (f : Fin (l + 1) →o Fin (m + 1))
    (a : VertexTuple m n) (w : stdSimplex ℝ (Fin (l + 1))) (t : unitInterval) :
    sortedChartHomotopy (VertexTuple.pullback f a) (w, t) =
      sortedChartHomotopy a (stdSimplex.map f w, t) := by
  let g := sortedRefinement f a
  let b := sortedLabels a
  let c := sortedLabels (VertexTuple.pullback f a)
  have he : VertexTuple.pullback g b.tuple = c.tuple := sortedRefinement_spec f a
  have hw : stdSimplex.map g (stdSimplex.map c.factor w) =
      stdSimplex.map b.factor (stdSimplex.map f w) := by
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
    exact congrArg (fun q => stdSimplex.map q w) (sortedRefinement_factor f a)
  have h' : ∃ i, (∀ j, (VertexTuple.pullback f a).val j ≠ i) ∧
      (∀ j, (VertexTuple.pullback g b.tuple).val j ≠ i) := by
    rw [he]
    exact sortedLabels_share_missing (VertexTuple.pullback f a)
  have hn := joinedChart_natural f g a b.tuple (sortedLabels_share_missing a) h'
    w (stdSimplex.map c.factor w) t
  rw [hw] at hn
  change joinedChart (VertexTuple.pullback f a) c.tuple _ (w, stdSimplex.map c.factor w, t) = _
  have hh : joinedTuple (VertexTuple.pullback f a) (VertexTuple.pullback g b.tuple) h' =
      joinedTuple (VertexTuple.pullback f a) c.tuple (sortedLabels_share_missing _) := by
    apply Subtype.ext
    exact congrArg (fun z : VertexTuple c.len n => Fin.append (VertexTuple.pullback f a).val z.val) he
  change vertexChartPoint _ (joinedWeights (m := l + 1) (l := c.len + 1)
    w (stdSimplex.map c.factor w) t) = _ at hn ⊢
  rw [hh] at hn
  exact hn

noncomputable abbrev VertexRealization (n : ℕ) := SSet.toTop.obj (vertexSimplicialSet n)

noncomputable def sortedChartSingularMap (n : ℕ) :
    vertexSimplicialSet n ⟶ TopCat.toSSet.obj (TopCat.of C(unitInterval, VertexRealization n)) where
  app m := ↾fun a => (TopCat.toSSetObjEquiv (TopCat.of C(unitInterval, VertexRealization n)) m).symm
    (sortedChartHomotopy a).curry
  naturality := by
    intro l m f
    ext : 2
    funext a
    let X := TopCat.of C(unitInterval, VertexRealization n)
    change (X.toSSetObjEquiv m).symm (sortedChartHomotopy (VertexTuple.pullback f.unop.toOrderHom a)).curry =
      (TopCat.toSSet.obj X).map f.unop.op ((X.toSSetObjEquiv l).symm (sortedChartHomotopy a).curry)
    rw [TopCat.toSSetObjEquiv_symm_naturality]
    congr 1
    apply ContinuousMap.ext
    intro w
    apply ContinuousMap.ext
    intro t
    exact sortedChartHomotopy_natural f.unop.toOrderHom a w t

noncomputable def sortedRealizationHomotopy (n : ℕ) :
    C(VertexRealization n × unitInterval, VertexRealization n) :=
  ((sSetTopAdj.homEquiv _ _).symm (sortedChartSingularMap n)).hom.uncurry

theorem sortedRealizationHomotopy_chart {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (a : (vertexSimplicialSet n).obj m) (w : stdSimplex ℝ (Fin (m.unop.len + 1))) (t : unitInterval) :
    sortedRealizationHomotopy n (realizedChart a (ULift.up w), t) = sortedChartHomotopy a (w, t) := by
  let X := TopCat.of C(unitInterval, VertexRealization n)
  let F := (sSetTopAdj.homEquiv _ _).symm (sortedChartSingularMap n)
  have he : sSetTopAdj.homEquiv _ _ F = sortedChartSingularMap n :=
    (sSetTopAdj.homEquiv _ _).apply_symm_apply _
  have h := congrArg (fun η : vertexSimplicialSet n ⟶ TopCat.toSSet.obj X => η.app m a) he
  rw [Adjunction.homEquiv_unit] at h
  have hdown := congrArg ULift.down h
  change ((sSetTopAdj.unit.app (vertexSimplicialSet n)).app m a).down ≫ F =
    ((X.toSSetObjEquiv m).symm (sortedChartHomotopy a).curry).down at hdown
  rw [sSetTopAdj_unit_app_app_down] at hdown
  exact congrArg (fun g : C(unitInterval, VertexRealization n) => g t)
    (ConcreteCategory.congr_hom hdown (ULift.up w))

theorem sortedChartHomotopy_one {m n : ℕ} (a : VertexTuple m n)
    (w : stdSimplex ℝ (Fin (m + 1))) :
    sortedChartHomotopy a (w, 1) = boundarySection (boundaryChart a w) := by
  let b := sortedLabels a
  change joinedChart a b.tuple (sortedLabels_share_missing a) (w, stdSimplex.map b.factor w, 1) = _
  rw [joinedChart_one]
  have he : VertexTuple.pullback b.factor b.tuple = a := Subtype.ext b.factor_spec
  have hw := boundaryChart_natural b.factor b.tuple w
  rw [he] at hw
  rw [hw, boundarySection_chart _ _ b.increasing.monotone]

noncomputable def boundaryRealizationEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv (VertexRealization n) (SimplexBoundary n) where
  toFun := (boundaryRealizationMap n).hom
  invFun := ⟨boundarySection, continuous_boundarySection n⟩
  left_inv := by
    refine ⟨ContinuousMap.Homotopy.symm ?_⟩
    refine { toContinuousMap := (sortedRealizationHomotopy n).comp
                ⟨Prod.swap, continuous_snd.prodMk continuous_fst⟩
             map_zero_left := ?_
             map_one_left := ?_ }
    · intro z
      obtain ⟨m, a, w, rfl⟩ := realizedChart_cover z
      change sortedRealizationHomotopy n (realizedChart a w, 0) = realizedChart a w
      exact (sortedRealizationHomotopy_chart a w.down 0).trans
        (joinedChart_zero a (sortedLabels a).tuple (sortedLabels_share_missing a) w.down _)
    · intro z
      obtain ⟨m, a, w, rfl⟩ := realizedChart_cover z
      change sortedRealizationHomotopy n (realizedChart a w, 1) =
        boundarySection (boundaryRealizationMap n (realizedChart a w))
      calc
        _ = sortedChartHomotopy a (w.down, 1) := sortedRealizationHomotopy_chart a w.down 1
        _ = boundarySection (boundaryChart a w.down) := sortedChartHomotopy_one a w.down
        _ = _ := congrArg boundarySection (boundaryRealizationMap_chart a w.down).symm
  right_inv := by
    have h : (boundaryRealizationMap n).hom.comp
        ⟨boundarySection, continuous_boundarySection n⟩ = ContinuousMap.id (SimplexBoundary n) := by
      apply ContinuousMap.ext
      exact boundarySection_rightInverse
    rw [h]

noncomputable def algebraicBoundaryRealizationEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv
      (SSet.toTop.obj (schemes.{0}.op ⋙ yoneda.obj (boundaryScheme.{0} n)))
      (SimplexBoundary n) :=
  (TopCat.homeoOfIso (SSet.toTop.mapIso (boundarySingularIso n))).toHomotopyEquiv.trans
    ((vertexRealizationEquiv n).trans (boundaryRealizationEquiv n))

end AlgebraicSimplex

open Set Metric
open scoped BigOperators

namespace AlgebraicSimplex

abbrev EuclideanCoordinates (k : ℕ) := EuclideanSpace ℝ (Fin k)

noncomputable def coordinateSum (k : ℕ) : EuclideanCoordinates k →L[ℝ] ℝ :=
  ∑ i : Fin k, PiLp.proj 2 (fun _ : Fin k => ℝ) i

@[simp] theorem coordinateSum_apply {k : ℕ} (x : EuclideanCoordinates k) :
    coordinateSum k x = ∑ i, x i := by
  simp [coordinateSum]

def simplexRegion (k : ℕ) : Set (EuclideanCoordinates k) :=
  {x | (∀ i, 0 ≤ x i) ∧ coordinateSum k x ≤ 1}

theorem simplexRegion_eq (k : ℕ) :
    simplexRegion k = (⋂ i : Fin k, (fun x : EuclideanCoordinates k => x i) ⁻¹' Ici 0) ∩
      (coordinateSum k) ⁻¹' Iic 1 := by
  ext x
  simp [simplexRegion]

theorem simplexRegion_convex (k : ℕ) : Convex ℝ (simplexRegion k) := by
  rw [simplexRegion_eq]
  exact (convex_iInter fun i => convex_halfSpace_ge
    (PiLp.proj 2 (fun _ : Fin k => ℝ) i).toLinearMap.isLinear 0).inter
    (convex_halfSpace_le (coordinateSum k).toLinearMap.isLinear 1)

theorem simplexRegion_closed (k : ℕ) : IsClosed (simplexRegion k) := by
  rw [simplexRegion_eq]
  exact (isClosed_iInter fun i => isClosed_Ici.preimage (PiLp.continuous_apply 2 _ i)).inter
    (isClosed_Iic.preimage (coordinateSum k).continuous)

noncomputable def dropFirst (k : ℕ) : stdSimplex ℝ (Fin (k + 1)) ≃ₜ simplexRegion k where
  toFun w := ⟨WithLp.toLp 2 (fun i => w i.succ), fun i => w.property.1 i.succ, by
    rw [coordinateSum_apply]
    have hw := w.property.2
    rw [Fin.sum_univ_succ] at hw
    change (∑ i : Fin k, w.val i.succ) ≤ 1
    linarith [w.property.1 0]⟩
  invFun x := ⟨Fin.cases (1 - coordinateSum k x.val) (fun i => x.val i), by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact sub_nonneg.mpr x.property.2
    · exact x.property.1 j, by
    rw [Fin.sum_univ_succ]
    simp [coordinateSum_apply]⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    change 1 - coordinateSum k (WithLp.toLp 2 (fun j => w j.succ)) = w 0
    rw [coordinateSum_apply]
    have hw := w.property.2
    rw [Fin.sum_univ_succ] at hw
    exact sub_eq_of_eq_add hw.symm
  right_inv x := by
    apply Subtype.ext
    exact WithLp.toLp_ofLp _ _
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).symm.continuous.comp
    exact continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const.sub ((coordinateSum k).continuous.comp continuous_subtype_val)
    · exact (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val

theorem coordinateSum_surjective (n : ℕ) : Function.Surjective (coordinateSum (n + 1)) := by
  intro r
  refine ⟨WithLp.toLp 2 (Pi.single (0 : Fin (n + 1)) r), ?_⟩
  rw [coordinateSum_apply]
  change ∑ i, Pi.single (0 : Fin (n + 1)) r i = r
  simp

theorem interior_simplexRegion (n : ℕ) :
    interior (simplexRegion (n + 1)) =
      {x | (∀ i, 0 < x i) ∧ coordinateSum (n + 1) x < 1} := by
  rw [simplexRegion_eq, interior_inter, interior_iInter_of_finite]
  have hcoord (i : Fin (n + 1)) :
      interior ((fun x : EuclideanCoordinates (n + 1) => x i) ⁻¹' Ici 0) =
        (fun x : EuclideanCoordinates (n + 1) => x i) ⁻¹' Ioi 0 := by
    rw [← IsOpenMap.preimage_interior_eq_interior_preimage
      (PiLp.isOpenMap_apply 2 (fun _ : Fin (n + 1) => ℝ) i) (PiLp.continuous_apply 2 _ i)
      (Ici (0 : ℝ)), interior_Ici]
  simp_rw [hcoord]
  rw [← IsOpenMap.preimage_interior_eq_interior_preimage
    ((coordinateSum (n + 1)).isOpenMap (coordinateSum_surjective n))
    (coordinateSum (n + 1)).continuous (Iic (1 : ℝ)), interior_Iic]
  ext x
  simp

theorem simplexRegion_interior_nonempty (n : ℕ) :
    (interior (simplexRegion (n + 1))).Nonempty := by
  rw [interior_simplexRegion]
  refine ⟨WithLp.toLp 2 (fun _ => 1 / ((n : ℝ) + 2)), ?_⟩
  refine ⟨fun _ => by change 0 < 1 / ((n : ℝ) + 2); positivity, ?_⟩
  rw [coordinateSum_apply]
  change (∑ _ : Fin (n + 1), 1 / ((n : ℝ) + 2)) < 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, mul_one_div]
  exact (div_lt_one (by positivity)).mpr (by linarith)

theorem simplexRegion_isCompact (k : ℕ) : IsCompact (simplexRegion k) := by
  have hc : CompactSpace (simplexRegion k) := (dropFirst k).compactSpace
  exact isCompact_iff_compactSpace.mpr hc

theorem dropFirst_mem_frontier {n : ℕ} (w : stdSimplex ℝ (Fin (n + 1 + 1))) :
    (∃ i, w i = 0) ↔ (dropFirst (n + 1) w).val ∈ frontier (simplexRegion (n + 1)) := by
  let x := dropFirst (n + 1) w
  rw [frontier, (simplexRegion_closed (n + 1)).closure_eq, interior_simplexRegion]
  change (∃ i, w i = 0) ↔ x.val ∈ simplexRegion (n + 1) ∧
    ¬ ((∀ i, 0 < x.val i) ∧ coordinateSum (n + 1) x.val < 1)
  have he : coordinateSum (n + 1) x.val = 1 - w 0 := by
    have hh := w.property.2
    rw [Fin.sum_univ_succ] at hh
    change coordinateSum (n + 1) (WithLp.toLp 2 (fun i => w i.succ)) = _
    rw [coordinateSum_apply]
    change (∑ i : Fin (n + 1), w.val i.succ) = 1 - w.val 0
    linarith
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨x.property, fun hx => ?_⟩
    revert hi
    refine Fin.cases ?_ (fun j => ?_) i
    · intro h
      rw [he, h, sub_zero] at hx
      exact lt_irrefl _ hx.2
    · intro h
      have hh := hx.1 j
      change 0 < w j.succ at hh
      exact hh.ne' h
  · rintro ⟨_, hx⟩
    by_contra hn
    push Not at hn
    apply hx
    refine ⟨fun j => lt_of_le_of_ne (w.property.1 j.succ) (Ne.symm (hn j.succ)), ?_⟩
    rw [he]
    exact sub_lt_self _ (lt_of_le_of_ne (w.property.1 0) (Ne.symm (hn 0)))

noncomputable def boundaryFrontierHomeomorph (n : ℕ) :
    SimplexBoundary (n + 1) ≃ₜ frontier (simplexRegion (n + 1)) where
  toFun w := ⟨(dropFirst (n + 1) w.val).val, (dropFirst_mem_frontier w.val).mp w.property⟩
  invFun x := by
    have hx : x.val ∈ simplexRegion (n + 1) := by
      have hf := frontier_subset_closure x.property
      rwa [(simplexRegion_closed (n + 1)).closure_eq] at hf
    let w := (dropFirst (n + 1)).symm ⟨x.val, hx⟩
    refine ⟨w, (dropFirst_mem_frontier w).mpr ?_⟩
    simp [w, x.property]
  left_inv w := by
    apply Subtype.ext
    exact (dropFirst (n + 1)).symm_apply_apply w.val
  right_inv x := by
    apply Subtype.ext
    exact congrArg (fun y : simplexRegion (n + 1) => y.val) ((dropFirst (n + 1)).apply_symm_apply _)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp ((dropFirst (n + 1)).continuous.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply (dropFirst (n + 1)).symm.continuous.comp
    exact continuous_subtype_val.subtype_mk _

noncomputable def boundarySphereHomeomorph (n : ℕ) :
    SimplexBoundary (n + 1) ≃ₜ sphere (0 : EuclideanCoordinates (n + 1)) 1 := by
  let h := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (simplexRegion_convex (n + 1)) (simplexRegion_interior_nonempty n)
    (simplexRegion_isCompact (n + 1)).isBounded
  exact (boundaryFrontierHomeomorph n).trans
    ((Classical.choose h).image _ |>.trans (Homeomorph.setCongr (Classical.choose_spec h).2.2))

end AlgebraicSimplex

open CategoryTheory
open scoped BigOperators

namespace AlgebraicSimplex

universe v

noncomputable def lowerRing (m : ℕ) : CoordinateRing.{v} m ≃+* CoordinateRing.{0} m :=
  MvPolynomial.mapEquiv (Fin m) (ULift.ringEquiv.trans ULift.ringEquiv.symm)

@[simp] theorem lowerRing_barycentric (m : ℕ) (i : Fin (m + 1)) :
    lowerRing.{v} m (barycentric m i) = barycentric m i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [lowerRing, barycentric, map_sum]
  · simp [lowerRing, barycentric]

@[simp] theorem lowerRing_fiberCoordinate {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (i : Fin (n + 1)) :
    lowerRing.{v} m (fiberCoordinate f i) = fiberCoordinate f i := by
  simp only [fiberCoordinate, map_sum, apply_ite (lowerRing.{v} m), map_zero, lowerRing_barycentric]

theorem lowerRing_pullback {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (x : CoordinateRing.{v} n) :
    lowerRing m (pullback f x) = pullback f (lowerRing n x) := by
  have he : (lowerRing.{v} m).toRingHom.comp (pullback f) =
      (pullback f).comp (lowerRing.{v} n).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [pullback, lowerRing]
    · intro j
      change lowerRing.{v} m (pullback f (barycentric n j.succ)) =
        pullback f (lowerRing.{v} n (barycentric n j.succ))
      simp
  exact DFunLike.congr_fun he x

noncomputable def lowerBoundaryTuple (m n : ℕ) :
    BoundaryTuple.{v} m n ≃ BoundaryTuple.{0} m n where
  toFun a := ⟨fun i => lowerRing m (a.val i),
    by rw [← map_sum, a.property.1, map_one], by
      obtain ⟨i, hi⟩ := a.property.2
      exact ⟨i, by simp [hi]⟩⟩
  invFun a := ⟨fun i => (lowerRing m).symm (a.val i),
    by rw [← map_sum, a.property.1, map_one], by
      obtain ⟨i, hi⟩ := a.property.2
      exact ⟨i, by simp [hi]⟩⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    exact (lowerRing m).symm_apply_apply (a.val i)
  right_inv a := by
    apply Subtype.ext
    funext i
    exact (lowerRing m).apply_symm_apply (a.val i)

noncomputable def boundaryTupleULiftIso (n : ℕ) :
    tupleSimplicialSet.{v} n ≅ SSet.uliftFunctor.{v, 0}.obj (tupleSimplicialSet.{0} n) :=
  NatIso.ofComponents (fun m => ((lowerBoundaryTuple.{v} m.unop.len n).trans Equiv.ulift.symm).toIso)
    (by
      intro l m f
      ext : 2
      funext a
      apply ULift.ext
      apply Subtype.ext
      funext i
      exact lowerRing_pullback f.unop.toOrderHom (a.val i))

/-- Degreewise universe lifting changes only the type of the stored simplex. -/
def liftedElementsEquiv (S : SSet.{0}) :
    S.Elements ≌ (SSet.uliftFunctor.{v, 0}.obj S).Elements where
  functor :=
    { obj a := ⟨a.fst, ULift.up a.snd⟩
      map {a b} f := ⟨f.val, congrArg ULift.up f.property⟩ }
  inverse :=
    { obj a := ⟨a.fst, a.snd.down⟩
      map {a b} f := ⟨f.val, congrArg ULift.down f.property⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

local instance simplexIndexCategory (S : SSet.{v}) :
    Category (CostructuredArrow SSet.stdSimplex S) :=
  CategoryTheory.instCategoryCostructuredArrow_1 SSet.stdSimplex S

def liftedSimplexIndexEquiv (S : SSet.{0}) :
    CostructuredArrow SSet.stdSimplex.{0} S ≌
      CostructuredArrow SSet.stdSimplex.{v} (SSet.uliftFunctor.{v, 0}.obj S) :=
  (CategoryOfElements.costructuredArrowULiftYonedaEquivalence.{0} S).symm.trans
    ((liftedElementsEquiv.{v} S).op.trans
      (CategoryOfElements.costructuredArrowULiftYonedaEquivalence.{v}
        (SSet.uliftFunctor.{v, 0}.obj S)))

def liftedSimplexIndexProjIso (S : SSet.{0}) :
    (liftedSimplexIndexEquiv.{v} S).functor ⋙ CostructuredArrow.proj _ _ ≅
      CostructuredArrow.proj SSet.stdSimplex S :=
  Iso.refl _

noncomputable def liftedTopologicalSimplexIso :
    SimplexCategory.toTop.{0} ⋙ TopCat.uliftFunctor.{v, 0} ≅ SimplexCategory.toTop.{v} :=
  NatIso.ofComponents (fun _ =>
    TopCat.isoOfHomeo (Homeomorph.ulift.trans (Homeomorph.ulift.trans Homeomorph.ulift.symm)))
    (by intro l m f; rfl)

open CategoryTheory.Limits

noncomputable def liftedRealizationIso (S : SSet.{0}) :
    SSet.toTop.{v}.obj (SSet.uliftFunctor.{v, 0}.obj S) ≅
      TopCat.uliftFunctor.{v, 0}.obj (SSet.toTop.{0}.obj S) := by
  let T := SSet.uliftFunctor.{v, 0}.obj S
  let e := liftedSimplexIndexEquiv.{v} S
  let c₀ := (Functor.LeftExtension.mk SSet.toTop.{0} SSet.toTopSimplex.inv).coconeAt S
  let c₁ := (Functor.LeftExtension.mk SSet.toTop.{v} SSet.toTopSimplex.inv).coconeAt T
  have h₀ : IsColimit c₀ := Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension
    SSet.toTop.{0} SSet.toTopSimplex.inv S
  have h₁ : IsColimit c₁ := Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension
    SSet.toTop.{v} SSet.toTopSimplex.inv T
  let c := TopCat.uliftFunctor.{v, 0}.mapCocone c₀
  let d := c₁.whisker e.functor
  have α : (CostructuredArrow.proj SSet.stdSimplex S ⋙ SimplexCategory.toTop.{0}) ⋙
      TopCat.uliftFunctor.{v, 0} ≅
        e.functor ⋙ (CostructuredArrow.proj SSet.stdSimplex T ⋙ SimplexCategory.toTop.{v}) :=
    Functor.isoWhiskerLeft (CostructuredArrow.proj SSet.stdSimplex S) liftedTopologicalSimplexIso
  have hc : IsColimit c := isColimitOfPreserves TopCat.uliftFunctor.{v, 0} h₀
  have hd : IsColimit d := h₁.whiskerEquivalence e
  exact ((IsColimit.precomposeHomEquiv α d).symm hd).coconePointUniqueUpToIso hc

end AlgebraicSimplex

open CategoryTheory

namespace AlgebraicSimplex

universe u

theorem exists_algebraic_spheres :
    ∃ (D : CosimplicialObject AlgebraicGeometry.Scheme.{u})
      (S : ℕ+ → AlgebraicGeometry.Scheme.{u}),
      ∀ n : ℕ+, Nonempty (ContinuousMap.HomotopyEquiv
        (SSet.toTop.obj (D.op ⋙ yoneda.obj (S n)))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin ((n : ℕ) + 1))) 1)) := by
  refine ⟨schemes.{u}, fun n => boundaryScheme.{u} ((n : ℕ) + 1), fun n => ?_⟩
  let k := (n : ℕ) + 1
  let e := (boundarySingularIso.{u} k).trans (boundaryTupleULiftIso.{u} k)
  let h := (SSet.toTop.mapIso e).trans (liftedRealizationIso.{u} (tupleSimplicialSet.{0} k))
  let h₀ : (SSet.toTop.obj (schemes.{u}.op ⋙
      yoneda.obj (boundaryScheme.{u} k))) ≃ₜ SSet.toTop.obj (tupleSimplicialSet.{0} k) :=
    (TopCat.homeoOfIso h).trans Homeomorph.ulift
  exact ⟨h₀.toHomotopyEquiv.trans ((vertexRealizationEquiv k).trans
    ((boundaryRealizationEquiv k).trans (boundarySphereHomeomorph (n : ℕ)).toHomotopyEquiv))⟩

end AlgebraicSimplex

universe u

theorem OMA.solution : type_of% @OMA.S_mo_393635.main :=
  AlgebraicSimplex.exists_algebraic_spheres
