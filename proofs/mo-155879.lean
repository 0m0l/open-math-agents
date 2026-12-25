import OMAStatements.S_mo_155879

namespace OMA.P_mo_155879

open CategoryTheory CategoryTheory.Limits Simplicial Opposite PartialOrder

noncomputable section

abbrev Points (n : ℕ) := ULift.{0} (Fin (n + 1))
abbrev Chain (n : ℕ) := NonemptyFiniteChains (Points n)
abbrev ord (n : ℕ) : PartOrd.{0} := PartOrd.of (Points n)
abbrev chainOrd (n : ℕ) : PartOrd.{0} := PartOrd.of (Chain n)
abbrev nerves := PartOrd.nerveFunctor.{0}
abbrev D (n : ℕ) := SSet.stdSimplex.{0}.obj ⦋n⦌

/- Initial segments and maxima give a retraction for each subdivided standard simplex. -/

def initial (n : ℕ) (i : Points n) : Chain n where
  finset := Finset.univ.filter (fun j : Points n => j ≤ i)
  nonempty := ⟨i, by simp⟩
  comparable := fun a b => le_total a.val b.val

@[simp]
lemma mem_initial {n : ℕ} (i j : Points n) : j ∈ (initial n i).finset ↔ j ≤ i := by
  simp [initial]

def initialSegment (n : ℕ) : ord n ⟶ chainOrd n :=
  PartOrd.ofHom (X := Points n) (Y := Chain n) {
    toFun := initial n
    monotone' := by
      intro a b h j hj
      exact (mem_initial b j).mpr (((mem_initial a j).mp hj).trans h) }

def maximum (n : ℕ) : chainOrd n ⟶ ord n :=
  PartOrd.ofHom (X := Chain n) (Y := Points n) {
    toFun s := s.finset.max' s.nonempty
    monotone' := by
      intro a b h
      exact Finset.le_max' _ _ (h (Finset.max'_mem _ _)) }

lemma initialSegment_maximum (n : ℕ) : initialSegment n ≫ maximum n = 𝟙 (ord n) := by
  apply PartOrd.ext
  intro i
  change (initial n i).finset.max' (initial n i).nonempty = i
  apply le_antisymm
  · exact (mem_initial i _).mp (Finset.max'_mem _ _)
  · exact Finset.le_max' _ _ ((mem_initial _ _).mpr le_rfl)

def faceMap (n : ℕ) : ⦋n⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom Fin.castSuccOrderEmb.toOrderHom

def facePoints (n : ℕ) : Points n →o Points (n + 1) where
  toFun x := ULift.up x.down.castSucc
  monotone' := fun _ _ h => h

abbrev ordFace (n : ℕ) : ord n ⟶ ord (n + 1) := PartOrd.ofHom (facePoints n)

abbrev faceChains (n : ℕ) : chainOrd n ⟶ chainOrd (n + 1) :=
  PartOrd.ofHom (NonemptyFiniteChains.orderHomMap (facePoints n))

abbrev face (n : ℕ) : D n ⟶ D (n + 1) := SSet.stdSimplex.map (faceMap n)

lemma maximum_face (n : ℕ) :
    faceChains n ≫ maximum (n + 1) = maximum n ≫ ordFace n := by
  apply PartOrd.ext
  intro s
  let t : Chain (n + 1) := s.map (facePoints n)
  change t.finset.max' t.nonempty = facePoints n (s.finset.max' s.nonempty)
  apply le_antisymm
  · obtain ⟨a, ha, he⟩ := (NonemptyFiniteChains.mem_map_iff s (facePoints n) _).mp
      (Finset.max'_mem t.finset t.nonempty)
    rw [← he]
    exact (facePoints n).monotone (Finset.le_max' _ _ ha)
  · apply Finset.le_max'
    exact (NonemptyFiniteChains.mem_map_iff s (facePoints n) _).mpr
      ⟨_, Finset.max'_mem s.finset s.nonempty, rfl⟩

lemma initialSegment_face (n : ℕ) :
    initialSegment n ≫ faceChains n = ordFace n ≫ initialSegment (n + 1) := by
  apply PartOrd.ext
  intro i
  apply NonemptyFiniteChains.ext
  ext j
  change j ∈ ((initial n i).map (facePoints n)).finset ↔
    j ∈ (initial (n + 1) (facePoints n i)).finset
  simp only [NonemptyFiniteChains.mem_map_iff, mem_initial]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (facePoints n).monotone hx
  · intro h
    have h' : j.down.val ≤ i.down.val := h
    have hj : j.down.val < n + 1 := h'.trans_lt i.down.isLt
    exact ⟨ULift.up ⟨j.down.val, hj⟩, h', by ext; rfl⟩

abbrev simplexNerve (n : ℕ) : D n ≅ nerves.obj (ord n) :=
  SSet.stdSimplex.isoNerve n

lemma simplexNerve_face (n : ℕ) :
    face n ≫ (simplexNerve (n + 1)).hom = (simplexNerve n).hom ≫ nerves.map (ordFace n) := by
  ext d : 1
  apply ConcreteCategory.hom_ext
  intro x
  apply nerve.ext_of_isThin
  funext i
  rfl

abbrev sdNerve (n : ℕ) : SSet.sd.obj (D n) ≅ nerves.obj (chainOrd n) :=
  SSet.stdSimplex.sdIso.app ⦋n⦌

def sectionMap (n : ℕ) : D n ⟶ SSet.sd.obj (D n) :=
  (simplexNerve n).hom ≫ nerves.map (initialSegment n) ≫ (sdNerve n).inv

def retraction (n : ℕ) : SSet.sd.obj (D n) ⟶ D n :=
  (sdNerve n).hom ≫ nerves.map (maximum n) ≫ (simplexNerve n).inv

lemma section_retraction (n : ℕ) : sectionMap n ≫ retraction n = 𝟙 _ := by
  simp only [sectionMap, retraction, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp_assoc, initialSegment_maximum, CategoryTheory.Functor.map_id nerves, Category.id_comp]
  exact Iso.hom_inv_id _

lemma sdNerve_face (n : ℕ) :
    SSet.sd.map (face n) ≫ (sdNerve (n + 1)).hom =
      (sdNerve n).hom ≫ nerves.map (faceChains n) :=
  SSet.stdSimplex.sdIso.hom.naturality (faceMap n)

lemma section_face (n : ℕ) :
    sectionMap n ≫ SSet.sd.map (face n) = face n ≫ sectionMap (n + 1) := by
  apply (cancel_mono (sdNerve (n + 1)).hom).mp
  simp only [sectionMap, Category.assoc, sdNerve_face, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc (face n), simplexNerve_face, Category.assoc,
    ← Functor.map_comp, initialSegment_face, Functor.map_comp]

lemma retraction_face (n : ℕ) :
    SSet.sd.map (face n) ≫ retraction (n + 1) = retraction n ≫ face n := by
  apply (cancel_mono (simplexNerve (n + 1)).hom).mp
  simp only [retraction, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    simplexNerve_face, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (SSet.sd.map (face n)), sdNerve_face, Category.assoc,
    ← Functor.map_comp, maximum_face, Functor.map_comp]

abbrev twice := SSet.sd.{0} ⋙ SSet.sd.{0}

def sectionTwice (n : ℕ) : D n ⟶ twice.obj (D n) :=
  sectionMap n ≫ SSet.sd.map (sectionMap n)

def retractTwice (n : ℕ) : twice.obj (D n) ⟶ D n :=
  SSet.sd.map (retraction n) ≫ retraction n

lemma sectionTwice_retract (n : ℕ) : sectionTwice n ≫ retractTwice n = 𝟙 _ := by
  simp [sectionTwice, retractTwice, ← Functor.map_comp_assoc, section_retraction]

lemma sectionTwice_face (n : ℕ) :
    sectionTwice n ≫ twice.map (face n) = face n ≫ sectionTwice (n + 1) := by
  change sectionMap n ≫ SSet.sd.map (sectionMap n) ≫
    SSet.sd.map (SSet.sd.map (face n)) = _
  rw [← Functor.map_comp, section_face, Functor.map_comp, ← Category.assoc, section_face, Category.assoc]
  rfl

lemma retractTwice_face (n : ℕ) :
    twice.map (face n) ≫ retractTwice (n + 1) = retractTwice n ≫ face n := by
  change SSet.sd.map (SSet.sd.map (face n)) ≫
    SSet.sd.map (retraction (n + 1)) ≫ retraction (n + 1) = _
  rw [← Functor.map_comp_assoc, retraction_face, Functor.map_comp, Category.assoc,
    retraction_face]
  rfl

instance : Subsingleton (Chain 0) := by
  constructor
  intro a b
  apply NonemptyFiniteChains.ext
  ext x
  have mem_all (c : NonemptyFiniteChains (ULift (Fin 1))) : x ∈ c.finset := by
    obtain ⟨y, hy⟩ := c.nonempty
    have hxy : x = y := by
      apply ULift.ext
      exact @Subsingleton.elim (Fin 1) inferInstance _ _
    rwa [hxy]
  exact iff_of_true (mem_all a) (mem_all b)

def zeroIso : SSet.sd.obj (D 0) ≅ D 0 where
  hom := retraction 0
  inv := sectionMap 0
  hom_inv_id := by
    have h : maximum 0 ≫ initialSegment 0 = 𝟙 (chainOrd 0) := by
      apply PartOrd.ext
      intro s
      exact @Subsingleton.elim (Chain 0) inferInstance _ _
    simp only [retraction, sectionMap, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Functor.map_comp_assoc, h, CategoryTheory.Functor.map_id nerves, Category.id_comp]
    exact Iso.hom_inv_id _
  inv_hom_id := section_retraction 0

instance : Subsingleton ((twice.obj (D 0)).obj (op ⦋0⦌)) := by
  let iso := SSet.sd.mapIso zeroIso ≪≫ zeroIso
  have : Subsingleton (⦋0⦌ ⟶ ⦋0⦌) := by
    constructor
    intro f g
    apply SimplexCategory.Hom.ext_zero_left
    change (_ : Fin 1) = _
    exact Subsingleton.elim _ _
  have : Subsingleton ((D 0).obj (op ⦋0⦌)) :=
    SSet.stdSimplex.objEquiv.injective.subsingleton
  exact (injective_of_mono (iso.hom.app (op ⦋0⦌))).subsingleton

lemma pushout_separates {A B C P : Type} {f : A ⟶ B} {g : A ⟶ C}
    {q : B ⟶ P} {r : C ⟶ P} (h : IsPushout f g q r) {a b : B}
    (ha : a ∉ Set.range f) (hab : a ≠ b) : q a ≠ q b := by
  let l : B ⟶ Prop := ↾fun x => x = a
  let k : C ⟶ Prop := ↾fun _ => False
  have w : f ≫ l = g ≫ k := by
    ext x
    exact iff_false_intro (fun hx => ha ⟨x, hx⟩)
  intro eq
  have h' (x : B) : h.desc l k w (q x) = (x = a) :=
    ConcreteCategory.congr_hom (h.inl_desc l k w) x
  have he := congrArg (fun x => h.desc l k w x) eq
  rw [h' a, h' b] at he
  exact hab ((he.mp rfl).symm)

/- Collapse the face on vertices zero and one of the standard triangle. -/

abbrev collapse : D 1 ⟶ D 0 := SSet.stdSimplex.map (⦋1⦌.const ⦋0⦌ 0)
abbrev exampleSet : SSet.{0} := pushout (face 1) collapse
abbrev q : twice.obj (D 2) ⟶ twice.obj exampleSet :=
  twice.map (pushout.inl (face 1) collapse)
abbrev j : twice.obj (D 0) ⟶ twice.obj exampleSet :=
  twice.map (pushout.inr (face 1) collapse)

lemma square : IsPushout (twice.map (face 1)) (twice.map collapse) q j :=
  (IsPushout.of_hasPushout (face 1) collapse).map twice

def edge₂ (i : Fin 3) : (D 2).obj (op ⦋1⦌) :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe i (Fin.last 2) (Fin.le_last i))

def vertex (n : ℕ) (i : Fin (n + 1)) : (D n).obj (op ⦋0⦌) :=
  SSet.stdSimplex.objEquiv.symm (⦋0⦌.const ⦋n⦌ i)

lemma faces_edge (i : Fin 3) :
    (D 2).δ 0 (edge₂ i) = vertex 2 2 ∧ (D 2).δ 1 (edge₂ i) = vertex 2 i := by
  constructor
  · apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext_zero_left
    change SimplexCategory.mkOfLe i (Fin.last 2) (Fin.le_last i)
      (SimplexCategory.δ (0 : Fin 2) 0) = 2
    rw [show SimplexCategory.δ (0 : Fin 2) 0 = 1 by decide]
    rfl
  · apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext_zero_left
    change SimplexCategory.mkOfLe i (Fin.last 2) (Fin.le_last i)
      (SimplexCategory.δ (1 : Fin 2) 0) = i
    rw [show SimplexCategory.δ (1 : Fin 2) 0 = 0 by decide]
    rfl

lemma face_vertex (i : Fin 2) :
    (face 1).app (op ⦋0⦌) (vertex 1 i) = vertex 2 i.castSucc := rfl

lemma edge_distinct : edge₂ 0 ≠ edge₂ 1 := by
  intro h
  have hh := congrArg (fun x : (D 2).obj (op ⦋1⦌) =>
    (SSet.stdSimplex.objEquiv x : ⦋1⦌ ⟶ ⦋2⦌) 0) h
  exact (by decide : (0 : Fin 3) ≠ 1) hh

lemma edge_outside (x : (D 1).obj (op ⦋1⦌)) :
    (face 1).app (op ⦋1⦌) x ≠ edge₂ 0 := by
  intro h
  have hh := congrArg (fun x : (D 2).obj (op ⦋1⦌) =>
    ((SSet.stdSimplex.objEquiv x : ⦋1⦌ ⟶ ⦋2⦌) 1).val) h
  change ((SSet.stdSimplex.objEquiv x : ⦋1⦌ ⟶ ⦋1⦌) 1).val = 2 at hh
  have hb := ((SSet.stdSimplex.objEquiv x : ⦋1⦌ ⟶ ⦋1⦌) 1).isLt
  change ((SSet.stdSimplex.objEquiv x : ⦋1⦌ ⟶ ⦋1⦌) 1).val < 2 at hb
  omega

section PushoutEdges

variable {A B C P : SSet.{0}} {i : A ⟶ B} {c : A ⟶ C}
  {q' : B ⟶ P} {j' : C ⟶ P}
variable (sq : IsPushout i c q' j') {s : D 2 ⟶ B} {s₁ : D 1 ⟶ A}
  {p : B ⟶ D 2} {p₁ : A ⟶ D 1}

include sq

/- The two edges to the third vertex remain distinct in the pushout. -/
lemma edge_images_distinct (hsp : s ≫ p = 𝟙 _) (hp : i ≫ p = p₁ ≫ face 1) :
    (s ≫ q').app (op ⦋1⦌) (edge₂ 0) ≠ (s ≫ q').app (op ⦋1⦌) (edge₂ 1) := by
  let d := op ⦋1⦌
  let a := s.app d (edge₂ 0)
  let b := s.app d (edge₂ 1)
  have sep (x : (D 2).obj d) : p.app d (s.app d x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hsp d) x
  have ha : a ∉ Set.range (i.app d) := by
    rintro ⟨x, hx⟩
    have hy : p.app d (i.app d x) = (face 1).app d (p₁.app d x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hp d) x
    rw [hx, sep (edge₂ 0)] at hy
    exact edge_outside _ hy.symm
  have hab : a ≠ b := by
    intro h
    apply edge_distinct
    rw [← sep (edge₂ 0), ← sep (edge₂ 1)]
    exact congrArg (fun x => p.app d x) h
  exact pushout_separates (sq.map (SSet.evaluation.obj d)) ha hab

lemma vertex_images_equal (hs : face 1 ≫ s = s₁ ≫ i)
    (hC : Subsingleton (C.obj (op ⦋0⦌))) :
    (s ≫ q').app (op ⦋0⦌) (vertex 2 0) = (s ≫ q').app (op ⦋0⦌) (vertex 2 1) := by
  have hf : face 1 ≫ (s ≫ q') = s₁ ≫ c ≫ j' := by
    rw [← Category.assoc, hs, Category.assoc, sq.w]
  have h (k : Fin 2) :
      (s ≫ q').app (op ⦋0⦌) (vertex 2 k.castSucc) =
        j'.app (op ⦋0⦌) (c.app (op ⦋0⦌) (s₁.app (op ⦋0⦌) (vertex 1 k))) := by
    rw [← face_vertex]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) (vertex 1 k)
  exact (h 0).trans ((congrArg (fun x => j'.app (op ⦋0⦌) x)
    (Subsingleton.elim _ _)).trans (h 1).symm)

end PushoutEdges

lemma nerve_edges_ext {V : Type} [PartialOrder V] {x y : (nerve V).obj (op ⦋1⦌)}
    (h₀ : (nerve V).δ 0 x = (nerve V).δ 0 y)
    (h₁ : (nerve V).δ 1 x = (nerve V).δ 1 y) : x = y := by
  apply nerve.ext_of_isThin
  funext i
  fin_cases i
  · exact congrArg (fun f : (nerve V).obj (op ⦋0⦌) => f.obj 0) h₁
  · exact congrArg (fun f : (nerve V).obj (op ⦋0⦌) => f.obj 0) h₀

lemma parallel_edges_impossible {P : SSet.{0}} {V : Type} [PartialOrder V]
    (f : P ⟶ nerve V) [Mono f] (e : D 2 ⟶ P)
    (hd : e.app (op ⦋1⦌) (edge₂ 0) ≠ e.app (op ⦋1⦌) (edge₂ 1))
    (hv : e.app (op ⦋0⦌) (vertex 2 0) = e.app (op ⦋0⦌) (vertex 2 1)) : False := by
  apply hd
  apply injective_of_mono (f.app (op ⦋1⦌))
  change (e ≫ f).app _ (edge₂ 0) = (e ≫ f).app _ (edge₂ 1)
  apply nerve_edges_ext
  · change (nerve V).map (SimplexCategory.δ (0 : Fin 2)).op _ =
      (nerve V).map (SimplexCategory.δ (0 : Fin 2)).op _
    simp only [← NatTrans.naturality_apply]
    exact congrArg ((e ≫ f).app (op ⦋0⦌)) ((faces_edge 0).1.trans (faces_edge 1).1.symm)
  · change (nerve V).map (SimplexCategory.δ (1 : Fin 2)).op _ =
      (nerve V).map (SimplexCategory.δ (1 : Fin 2)).op _
    simp only [← NatTrans.naturality_apply]
    change f.app _ (e.app _ ((D 2).δ 1 (edge₂ 0))) =
      f.app _ (e.app _ ((D 2).δ 1 (edge₂ 1)))
    rw [(faces_edge 0).2, (faces_edge 1).2, hv]

lemma impossible {V : Type} [PartialOrder V] (f : twice.obj exampleSet ⟶ nerve V)
    [Mono f] : False :=
  parallel_edges_impossible f (sectionTwice 2 ≫ q)
    (edge_images_distinct square (sectionTwice_retract 2) (retractTwice_face 1))
    (vertex_images_equal square (sectionTwice_face 1).symm inferInstance)

end

end OMA.P_mo_155879

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155879.main) := by
  intro h
  obtain ⟨V, inst, f, hf⟩ := h OMA.P_mo_155879.exampleSet
  exact OMA.P_mo_155879.impossible f
