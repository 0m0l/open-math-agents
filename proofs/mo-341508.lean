import OMAStatements.S_mo_341508

namespace OMA.S_mo_341508

open CategoryTheory Opposite
open scoped Simplicial ContinuousMap

private abbrev TestObject : FinPointed := pointedEdges ⦋1⦌

private abbrev Coslice := StructuredArrow TestObject i

private def markedEdge : Option (Edge ⦋1⦌) :=
  some ⟨𝟙 _, fun v => ⟨v, rfl⟩⟩

private noncomputable def marking (X : Coslice) : Option (Edge X.right.unop) :=
  X.hom.hom.toFun markedEdge

private lemma marking_map {X Y : Coslice} (h : X ⟶ Y) :
    marking Y = pullEdge h.right.unop (marking X) := by
  exact (congrArg (fun k : TestObject ⟶ i.obj Y.right => k.hom.toFun markedEdge) h.w).symm

private def cutValue {d : SimplexCategory} (e : Option (Edge d)) (v : Fin (d.len + 1)) : ℤ :=
  e.elim 0 (fun e => (e.val.toOrderHom v).val)

private lemma cut_constant {d : SimplexCategory} (c : d ⟶ ⦋1⦌)
    (h : ¬ Function.Surjective c.toOrderHom) (v : Fin (d.len + 1)) :
    c.toOrderHom v = c.toOrderHom 0 := by
  by_contra hne
  have hlt := lt_of_le_of_ne (c.toOrderHom.monotone (Fin.zero_le v)) (Ne.symm hne)
  have hzero : c.toOrderHom 0 = 0 := by
    apply Fin.ext
    simp only [Fin.lt_def] at hlt
    simp
    omega
  have hone : c.toOrderHom v = 1 := by
    apply Fin.ext
    simp only [Fin.lt_def] at hlt
    simp
    omega
  apply h
  intro j
  fin_cases j
  · exact ⟨0, hzero⟩
  · exact ⟨v, hone⟩

/-- Normalizing a restricted cut subtracts its value at the first vertex. -/
private lemma cut_restrict {d d' : SimplexCategory} (f : d' ⟶ d) (e : Option (Edge d))
    (v : Fin (d'.len + 1)) :
    cutValue e (f.toOrderHom v) =
      cutValue e (f.toOrderHom 0) + cutValue (pullEdge f e) v := by
  classical
  cases e with
  | none => simp [cutValue, pullEdge]
  | some e =>
    let c := f ≫ e.val
    change ((c.toOrderHom v).val : ℤ) = ((c.toOrderHom 0).val : ℤ) + cutValue (pullEdge f (some e)) v
    by_cases h : Function.Surjective c.toOrderHom
    · obtain ⟨k, hk⟩ := h 0
      have hzero : c.toOrderHom 0 = 0 :=
        le_antisymm ((c.toOrderHom.monotone (Fin.zero_le k)).trans_eq hk) (Fin.zero_le _)
      have h' : Function.Surjective (f ≫ e.val).toOrderHom := h
      rw [show pullEdge f (some e) = some ⟨f ≫ e.val, h'⟩ by simp only [pullEdge, Option.elim, dif_pos h']]
      change ((c.toOrderHom v).val : ℤ) = ((c.toOrderHom 0).val : ℤ) + ((c.toOrderHom v).val : ℤ)
      rw [hzero]
      simp
    · have heq := cut_constant c h v
      have h' : ¬ Function.Surjective (f ≫ e.val).toOrderHom := h
      rw [heq]
      simp only [pullEdge, Option.elim, dif_neg h', cutValue, add_zero]

/-- The weight is one when the marked edge lies to the left of the image of the first vertex. -/
private noncomputable def weight {X Y : Coslice} (h : X ⟶ Y) : ℤ :=
  cutValue (marking X) (h.right.unop.toOrderHom 0)

private lemma weight_id (X : Coslice) : weight (𝟙 X) = 0 := by
  change cutValue (marking X) 0 = 0
  cases marking X with
  | none => rfl
  | some e =>
    obtain ⟨v, hv⟩ := e.property 0
    have hzero : e.val.toOrderHom 0 = 0 :=
      le_antisymm ((e.val.toOrderHom.monotone (Fin.zero_le v)).trans_eq hv) (Fin.zero_le _)
    simp [cutValue, hzero]

private lemma weight_comp {X Y Z : Coslice} (h : X ⟶ Y) (k : Y ⟶ Z) :
    weight (h ≫ k) = weight h + weight k := by
  change cutValue (marking X) (h.right.unop.toOrderHom (k.right.unop.toOrderHom 0)) =
    cutValue (marking X) (h.right.unop.toOrderHom 0) +
      cutValue (marking Y) (k.right.unop.toOrderHom 0)
  rw [marking_map h]
  exact cut_restrict _ _ _

private noncomputable def potential {n : ℕ} (s : ComposableArrows Coslice n) (v : Fin (n + 1)) : ℤ :=
  weight (s.map (homOfLE (Fin.zero_le v)))

private lemma potential_restrict {a b : SimplexCategory} (f : a ⟶ b)
    (s : ComposableArrows Coslice b.len) (v : Fin (a.len + 1)) :
    potential s (f.toOrderHom v) =
      potential s (f.toOrderHom 0) + potential ((nerve Coslice).map f.op s) v := by
  let h : (0 : Fin (b.len + 1)) ⟶ f.toOrderHom 0 := homOfLE (Fin.zero_le _)
  let k : f.toOrderHom 0 ⟶ f.toOrderHom v := homOfLE (f.toOrderHom.monotone (Fin.zero_le v))
  let F : Fin (b.len + 1) ⥤ Coslice := s
  change weight (F.map (h ≫ k)) = weight (F.map h) + weight (F.map k)
  rw [Functor.map_comp, weight_comp]

private abbrev Circle := AddCircle (1 : ℝ)

private def project : C(ℝ, Circle) :=
  ⟨fun r => (r : Circle), AddCircle.continuous_mk' _⟩

private lemma project_int (z : ℤ) : project (z : ℝ) = 0 := by
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).2
  exact ⟨z, by simp⟩

private noncomputable def affineLift {n : ℕ} (s : ComposableArrows Coslice n) :
    C(stdSimplex ℝ (Fin (n + 1)), ℝ) :=
  ⟨fun t => ∑ v, t v * (potential s v : ℝ), by
    exact continuous_finsetSum _ (fun v _ =>
      ((continuous_apply v).comp continuous_subtype_val).mul continuous_const)⟩

private lemma affineLift_restrict {a b : SimplexCategory} (f : a ⟶ b)
    (s : ComposableArrows Coslice b.len) (t : stdSimplex ℝ (Fin (a.len + 1))) :
    affineLift s (stdSimplex.map f t) =
      (potential s (f.toOrderHom 0) : ℝ) + affineLift ((nerve Coslice).map f.op s) t := by
  classical
  change ∑ j, stdSimplex.map f t j * (potential s j : ℝ) = _
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  calc
    _ = ∑ j, t j * (potential s (f.toOrderHom j) : ℝ) := by
      trans ∑ x, ∑ j with f.toOrderHom j = x, t j * (potential s (f.toOrderHom j) : ℝ)
      · apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : f.toOrderHom j = x := (Finset.mem_filter.mp hj).2
        rw [hj']
      · simpa using Finset.sum_fiberwise Finset.univ f.toOrderHom
          (fun j => t j * (potential s (f.toOrderHom j) : ℝ))
    _ = ∑ j, t j * ((potential s (f.toOrderHom 0) : ℝ) +
        (potential ((nerve Coslice).map f.op s) j : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Int.cast_add, ← potential_restrict]
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, stdSimplex.sum_eq_one,
        one_mul, affineLift, ContinuousMap.coe_mk]

/-- Barycentric interpolation of the integer potentials defines a circle-valued map. -/
private noncomputable def circleSimplices : nerve Coslice ⟶ TopCat.toSSet.obj (TopCat.of Circle) where
  app d := ↾fun s => (TopCat.toSSetObjEquiv _ d).symm (project.comp (affineLift s))
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro s
    apply (TopCat.toSSetObjEquiv _ b).injective
    ext t
    let σ : ComposableArrows Coslice a.unop.len := s
    let σ' : ComposableArrows Coslice b.unop.len := (nerve Coslice).map f σ
    change project (affineLift σ' t) = project (affineLift σ (stdSimplex.map f.unop t))
    symm
    calc
      _ = project ((potential σ (f.unop.toOrderHom 0) : ℝ) + affineLift σ' t) :=
        congrArg project (affineLift_restrict f.unop σ t)
      _ = project (potential σ (f.unop.toOrderHom 0) : ℝ) + project (affineLift σ' t) :=
        AddCircle.coe_add _ _ _
      _ = project (affineLift σ' t) :=
        (congrArg (· + project (affineLift σ' t)) (project_int _)).trans (zero_add _)

private noncomputable abbrev Space := SSet.toTop.obj (nerve Coslice)

private noncomputable def windingMap : Space ⟶ TopCat.of Circle :=
  (sSetTopAdj.homEquiv _ _).symm circleSimplices

private noncomputable def realizeSimplex {d : SimplexCategory} (s : ComposableArrows Coslice d.len) :
    C(stdSimplex ℝ (Fin (d.len + 1)), Space) :=
  (SSet.toTop.map ((SSet.yonedaEquiv (X := nerve Coslice) (n := d)).symm s)).hom.comp
    ⟨d.toTopHomeo.symm, d.toTopHomeo.symm.continuous⟩

private lemma realizeSimplex_restrict {a b : SimplexCategory} (f : a ⟶ b)
    (s : ComposableArrows Coslice b.len) (t : stdSimplex ℝ (Fin (a.len + 1))) :
    realizeSimplex (d := b) s (stdSimplex.map f t) =
      realizeSimplex (d := a) ((nerve Coslice).map f.op s) t := by
  change SSet.toTop.map (SSet.yonedaEquiv.symm s) (b.toTopHomeo.symm (stdSimplex.map f t)) =
    SSet.toTop.map (SSet.yonedaEquiv.symm ((nerve Coslice).map f.op s)) (a.toTopHomeo.symm t)
  rw [SimplexCategory.toTopHomeo_symm_naturality_apply, ← TopCat.comp_app, ← Functor.map_comp]
  exact congrArg (fun g : SSet.stdSimplex.obj a ⟶ nerve Coslice =>
    SSet.toTop.map g (a.toTopHomeo.symm t))
    (SSet.yonedaEquiv_symm_naturality_left f (show (nerve Coslice).obj (op b) from s))

private lemma windingMap_realizeSimplex {d : SimplexCategory} (s : ComposableArrows Coslice d.len)
    (t : stdSimplex ℝ (Fin (d.len + 1))) :
    windingMap (realizeSimplex (d := d) s t) = project (affineLift s t) := by
  have h : (sSetTopAdj.unit.app (nerve Coslice) ≫ TopCat.toSSet.map windingMap).app (op d) s =
      circleSimplices.app (op d) s := by
    have h := (sSetTopAdj.homEquiv _ _).apply_symm_apply circleSimplices
    rw [Adjunction.homEquiv_unit] at h
    exact congrArg (fun z : nerve Coslice ⟶ TopCat.toSSet.obj (TopCat.of Circle) =>
      z.app (op d) s) h
  replace h := congrArg (fun x => (TopCat.toSSetObjEquiv _ (op d)) x t) h
  let u : SimplexCategory.toTop.obj d ⟶ Space :=
    ((sSetTopAdj.unit.app (nerve Coslice)).app (op d) s).down
  have hu : u = SSet.toTopSimplex.inv.app d ≫ SSet.toTop.map (SSet.yonedaEquiv.symm s) :=
    sSetTopAdj_unit_app_app_down (nerve Coslice) (op d) s
  calc
    windingMap (realizeSimplex (d := d) s t) =
        windingMap ((SSet.toTopSimplex.inv.app d ≫ SSet.toTop.map (SSet.yonedaEquiv.symm s))
          (ULift.up t)) := rfl
    _ = windingMap (u (ULift.up t)) :=
      congrArg (fun g : SimplexCategory.toTop.obj d ⟶ Space => windingMap (g (ULift.up t))) hu.symm
    _ = _ := h

private noncomputable def realizeVertex (X : Coslice) : Space :=
  realizeSimplex (d := ⦋0⦌) (ComposableArrows.mk₀ X) (stdSimplex.vertex 0)

private noncomputable def realizeArrow {X Y : Coslice} (h : X ⟶ Y) :
    Path (realizeVertex X) (realizeVertex Y) where
  toFun t := realizeSimplex (d := ⦋1⦌) (ComposableArrows.mk₁ h) (stdSimplexHomeomorphUnitInterval.symm t)
  continuous_toFun := (realizeSimplex (d := ⦋1⦌) (ComposableArrows.mk₁ h)).continuous.comp
    stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := by
    rw [← stdSimplexHomeomorphUnitInterval_zero, Homeomorph.symm_apply_apply]
    change realizeSimplex (d := ⦋1⦌) (ComposableArrows.mk₁ h) (stdSimplex.vertex 0) = realizeVertex X
    rw [show (stdSimplex.vertex (0 : Fin 2) : stdSimplex ℝ _) =
      stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) (stdSimplex.vertex 0) by
        rw [stdSimplex.map_vertex]
        rfl, realizeSimplex_restrict]
    unfold realizeVertex
    exact congrArg (fun s : ComposableArrows Coslice 0 =>
      realizeSimplex (d := ⦋0⦌) s (stdSimplex.vertex 0)) (ComposableArrows.ext₀ rfl)
  target' := by
    rw [← stdSimplexHomeomorphUnitInterval_one, Homeomorph.symm_apply_apply]
    change realizeSimplex (d := ⦋1⦌) (ComposableArrows.mk₁ h) (stdSimplex.vertex 1) = realizeVertex Y
    rw [show (stdSimplex.vertex (1 : Fin 2) : stdSimplex ℝ _) =
      stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) (stdSimplex.vertex 0) by
        rw [stdSimplex.map_vertex]
        rfl, realizeSimplex_restrict]
    unfold realizeVertex
    exact congrArg (fun s : ComposableArrows Coslice 0 =>
      realizeSimplex (d := ⦋0⦌) s (stdSimplex.vertex 0)) (ComposableArrows.ext₀ rfl)

private lemma windingMap_realizeArrow {X Y : Coslice} (h : X ⟶ Y) (t : unitInterval) :
    windingMap (realizeArrow h t) = project ((t : ℝ) * (weight h : ℝ)) := by
  change windingMap (realizeSimplex (d := ⦋1⦌) (ComposableArrows.mk₁ h)
    (stdSimplexHomeomorphUnitInterval.symm t)) = _
  rw [windingMap_realizeSimplex]
  congr 1
  have hzero : potential (ComposableArrows.mk₁ h) 0 = 0 := by
    let F : Fin 2 ⥤ Coslice := ComposableArrows.mk₁ h
    change weight (F.map (homOfLE (Fin.zero_le (0 : Fin 2)))) = 0
    rw [show homOfLE (Fin.zero_le (0 : Fin 2)) = 𝟙 0 by subsingleton, F.map_id, weight_id]
  have hone : potential (ComposableArrows.mk₁ h) 1 = weight h := rfl
  have ht : (stdSimplexHomeomorphUnitInterval.symm t) 1 = (t : ℝ) := rfl
  simp [affineLift, Fin.sum_univ_two, hzero, hone, ht]

private noncomputable def edgeObject : Coslice :=
  StructuredArrow.mk (Y := op ⦋1⦌) (𝟙 TestObject)

private noncomputable def vertexObject : Coslice :=
  StructuredArrow.mk (Y := op ⦋0⦌) (⟨⟨fun _ => none, rfl⟩⟩ : TestObject ⟶ i.obj (op ⦋0⦌))

private noncomputable def endArrow (v : Fin 2) : edgeObject ⟶ vertexObject :=
  StructuredArrow.homMk (show ⦋0⦌ ⟶ ⦋1⦌ from SimplexCategory.Hom.mk (OrderHom.const (Fin 1) v)).op (by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext e
    cases e with
    | none => rfl
    | some e =>
      change pullEdge (SimplexCategory.Hom.mk (OrderHom.const (Fin 1) v)) (some e) = none
      have h : ¬ Function.Surjective
          ((SimplexCategory.Hom.mk (OrderHom.const (Fin 1) v)) ≫ e.val).toOrderHom := by
        intro hs
        have := Fintype.card_le_of_surjective _ hs
        simp at this
      simp only [pullEdge, Option.elim, dif_neg h])

private lemma endArrow_weight (v : Fin 2) : weight (endArrow v) = (v.val : ℤ) := rfl

private noncomputable def linearPath (r : ℝ) : Path (0 : ℝ) r where
  toFun t := (t : ℝ) * r
  continuous_toFun := continuous_subtype_val.mul continuous_const
  source' := by simp
  target' := by simp

private lemma liftedEndpoint {x y : Circle} {r : ℝ} (p : Path x y)
    (hx : project 0 = x) (hy : project r = y)
    (hp : ∀ t, p t = project (linearPath r t)) :
    ((AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy
      (Path.Homotopic.Quotient.mk p) ⟨0, hx⟩).val = r := by
  have h := (AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy_eq_of_map_eq
    (ex := ⟨0, hx⟩) (ey := ⟨r, hy⟩) (γ := Path.Homotopic.Quotient.mk p)
    (Path.Homotopic.Quotient.mk (linearPath r)) (by
      change Path.Homotopic.Quotient.mk ((linearPath r).map project.continuous) =
        (Path.Homotopic.Quotient.mk p).cast hx hy
      rw [← Path.Homotopic.Quotient.mk_cast]
      apply congrArg Path.Homotopic.Quotient.mk
      ext t
      exact (hp t).symm)
  exact congrArg Subtype.val h

private lemma different_path_classes : ¬ SimplyConnectedSpace Space := by
  intro h
  let a := realizeArrow (endArrow 0)
  let b := realizeArrow (endArrow 1)
  let p := a.map windingMap.hom.continuous
  let q := b.map windingMap.hom.continuous
  have hpq : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q :=
    Quotient.sound ((SimplyConnectedSpace.paths_homotopic a b).map windingMap.hom)
  have affineEnd (v : Fin 2) (t : unitInterval) :
      windingMap (realizeArrow (endArrow v) t) = project (linearPath (v.val : ℝ) t) := by
    rw [windingMap_realizeArrow, endArrow_weight]
    simp [linearPath]
  have hx : project 0 = windingMap (realizeVertex edgeObject) := by
    simpa [linearPath, (realizeArrow (endArrow 0)).source] using (affineEnd 0 0).symm
  have hy (v : Fin 2) : project (v.val : ℝ) = windingMap (realizeVertex vertexObject) := by
    simpa [linearPath, (realizeArrow (endArrow v)).target] using (affineEnd v 1).symm
  have hp : ((AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy
      (Path.Homotopic.Quotient.mk p) ⟨0, hx⟩).val = 0 := by
    refine liftedEndpoint p hx (by simpa using hy 0) (fun t => ?_)
    change windingMap (realizeArrow (endArrow 0) t) = project (linearPath 0 t)
    simpa [linearPath] using affineEnd 0 t
  have hq : ((AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy
      (Path.Homotopic.Quotient.mk q) ⟨0, hx⟩).val = 1 := by
    refine liftedEndpoint q hx (by simpa using hy 1) (fun t => ?_)
    change windingMap (realizeArrow (endArrow 1) t) = project (linearPath 1 t)
    simpa [linearPath] using affineEnd 1 t
  rw [hpq, hq] at hp
  exact one_ne_zero hp

end OMA.S_mo_341508

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_341508.main) := by
  intro h
  exact OMA.S_mo_341508.different_path_classes (h OMA.S_mo_341508.TestObject).1
