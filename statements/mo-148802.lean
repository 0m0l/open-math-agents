import Mathlib

namespace OMA.S_mo_148802

open CategoryTheory Opposite
open scoped unitInterval

universe u

abbrev SimpSpace := SimplexCategoryᵒᵖ ⥤ TopCat.{u}

abbrev kTopology (X : TopCat.{u}) : TopologicalSpace X :=
  TopologicalSpace.compactlyGenerated.{u} X

def kSpace (X : TopCat.{u}) : TopCat.{u} :=
  TopCat.of (WithTopology X (kTopology X))

def compactProbe {X : TopCat.{u}} {K : CompHaus.{u}} (g : C(K, X)) : C(K, kSpace X) where
  toFun x := WithTopology.toTopology (kTopology X) (g x)
  continuous_toFun := by
    let ProbeIndex := (S : CompHaus.{u}) × C(S, X)
    let Carrier (i : ProbeIndex) : Type u := i.1
    let Probes := Sigma Carrier
    let eval : Probes → X := fun ⟨⟨_, a⟩, x⟩ => a x
    let i : ProbeIndex := ⟨K, g⟩
    have hg : @Continuous K X K.toTop.str (kTopology X) g :=
      @Continuous.comp K Probes X _ _ (kTopology X) (@Sigma.mk ProbeIndex Carrier i) eval
        (continuous_coinduced_rng (f := eval)) (@continuous_sigmaMk ProbeIndex Carrier _ i)
    exact @Continuous.comp K X (kSpace X) _ (kTopology X) _
      g (WithTopology.toTopology (kTopology X))
      (WithTopology.continuous_toTopology (kTopology X)) hg

def forgetK (X : TopCat.{u}) : C(kSpace X, X) :=
  ⟨WithTopology.ofTopology, by
    have h : @Continuous X X (kTopology X) X.str id :=
      @continuous_from_compactlyGenerated X X X.str X.str id (fun _ g => g.continuous)
    exact @Continuous.comp (kSpace X) X X _ (kTopology X) X.str
      WithTopology.ofTopology id h (WithTopology.continuous_ofTopology (kTopology X))⟩

def kLift {X Y : TopCat.{u}} (f : C(kSpace X, Y)) : C(kSpace X, kSpace Y) where
  toFun x := WithTopology.toTopology (kTopology Y) (f x)
  continuous_toFun := by
    apply continuous_coinduced_dom.mpr
    apply continuous_from_compactlyGenerated
    intro K g
    exact (compactProbe (f.comp (compactProbe g))).continuous

def kProduct (X Y : TopCat.{u}) : TopCat.{u} :=
  kSpace (TopCat.of (X × Y))

def kFunctor : TopCat.{u} ⥤ TopCat.{u} where
  obj := kSpace
  map {X Y} f := TopCat.ofHom (kLift (f.hom.comp (forgetK X)))
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

noncomputable abbrev realizedLevels (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : SimpSpace.{u} :=
  X ⋙ SSet.toTop ⋙ kFunctor

structure LevelPoint (X : SimpSpace.{u}) where
  pt : ∀ n, X.obj n
  natural : ∀ {n m} (a : n ⟶ m), X.map a (pt n) = pt m

abbrev simplex (n : SimplexCategory) := stdSimplex ℝ (Fin (n.len + 1))

noncomputable def simplexMap {n m : SimplexCategory} (a : n ⟶ m) :
    C(simplex n, simplex m) :=
  ⟨stdSimplex.map a.toOrderHom, stdSimplex.continuous_map _⟩

abbrev RealizationCell (X : SimpSpace.{u}) :=
  Σ n : SimplexCategory, X.obj (op n) × simplex n

inductive RealizationRel (X : SimpSpace.{u}) :
    RealizationCell X → RealizationCell X → Prop
  | glue {n m : SimplexCategory} (a : n ⟶ m) (x : X.obj (op m)) (t : simplex n) :
      RealizationRel X ⟨n, (X.map a.op x, t)⟩ ⟨m, (x, simplexMap a t)⟩

def realize (X : SimpSpace.{u}) : TopCat.{u} :=
  TopCat.of (Quot (RealizationRel X))

def cell {X : SimpSpace.{u}} (n : SimplexCategory) :
    C(X.obj (op n) × simplex n, realize X) :=
  ⟨fun p => Quot.mk _ ⟨n, p⟩, continuous_quot_mk.comp continuous_sigmaMk⟩

def realizeLift {X : SimpSpace.{u}} {Y : TopCat.{u}}
    (f : ∀ n : SimplexCategory, C(X.obj (op n) × simplex n, Y))
    (h : ∀ {n m : SimplexCategory} (a : n ⟶ m) (x : X.obj (op m)) (t : simplex n),
      f n (X.map a.op x, t) = f m (x, simplexMap a t)) : C(realize X, Y) :=
  ⟨Quot.lift (fun p => f p.1 p.2) (by rintro _ _ ⟨a, x, t⟩; exact h a x t),
   continuous_quot_lift _ (continuous_sigma_iff.mpr fun n => (f n).continuous)⟩

def realizeMap {X Y : SimpSpace.{u}} (f : X ⟶ Y) : C(realize X, realize Y) :=
  realizeLift (fun n => (cell n).comp ((f.app (op n)).hom.prodMap (ContinuousMap.id _))) <| by
    intro n m a x t
    change Quot.mk (RealizationRel Y) ⟨n, (f.app (op n) (X.map a.op x), t)⟩ =
      Quot.mk (RealizationRel Y) ⟨m, (f.app (op m) x, simplexMap a t)⟩
    have h := ConcreteCategory.congr_hom (f.naturality a.op) x
    simp only [CategoryTheory.comp_apply] at h
    rw [h]
    exact Quot.sound (RealizationRel.glue a _ _)

noncomputable def realizePoint {X : SimpSpace.{u}} (b : LevelPoint X) : realize X :=
  cell (SimplexCategory.mk 0) (b.pt _, stdSimplex.vertex 0)

abbrev fiberSubtype {X Y : TopCat.{u}} (f : C(X, Y)) (b : Y) :=
  {p : X × C(I, Y) // p.2 0 = f p.1 ∧ p.2 1 = b}

def hofib {X Y : TopCat.{u}} (f : C(X, Y)) (b : Y) : TopCat.{u} :=
  kSpace (TopCat.of (fiberSubtype f b))

def fiberPoint {X Y : TopCat.{u}} {f : C(X, Y)} {b : Y} (x : X) (h : f x = b) :
    hofib f b :=
  WithTopology.toTopology _ ⟨(x, ContinuousMap.const _ b), ⟨h.symm, rfl⟩⟩

def fiberMap {X Y X' Y' : TopCat.{u}} {f : C(X, Y)} {g : C(X', Y')}
    {b : Y} {b' : Y'} (a : C(X, X')) (c : C(Y, Y'))
    (h : ∀ x, c (f x) = g (a x)) (hb : c b = b') : C(hofib f b, hofib g b') :=
  kLift (((⟨fun p : fiberSubtype f b =>
      ⟨(a p.val.1, c.comp p.val.2), by
        change c (p.val.2 0) = g (a p.val.1) ∧ c (p.val.2 1) = b'
        rw [p.property.1, p.property.2, h, hb]
        exact ⟨rfl, rfl⟩⟩,
    ((a.continuous.comp continuous_fst).prodMk
      ((ContinuousMap.continuous_postcomp c).comp continuous_snd)
      |>.comp continuous_subtype_val).subtype_mk _⟩ :
      C(fiberSubtype f b, fiberSubtype g b')).comp (forgetK _)))

def levelFiber {X Y : SimpSpace.{u}} (f : X ⟶ Y) (b : LevelPoint Y) : SimpSpace.{u} where
  obj n := hofib (f.app n).hom (b.pt n)
  map a := TopCat.ofHom (fiberMap (X.map a).hom (Y.map a).hom
    (fun x => (ConcreteCategory.congr_hom (f.naturality a) x).symm) (b.natural a))
  map_id n := by
    ext p : 1
    apply WithTopology.ofTopology_injective
    apply Subtype.ext
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (X.map_id n) (WithTopology.ofTopology p).val.1
    · ext t
      exact ConcreteCategory.congr_hom (Y.map_id n) ((WithTopology.ofTopology p).val.2 t)
  map_comp a c := by
    ext p : 1
    apply WithTopology.ofTopology_injective
    apply Subtype.ext
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (X.map_comp a c) (WithTopology.ofTopology p).val.1
    · ext t
      exact ConcreteCategory.congr_hom (Y.map_comp a c) ((WithTopology.ofTopology p).val.2 t)

def levelFiberPoint {X Y : SimpSpace.{u}} {f : X ⟶ Y} (a : LevelPoint X) (b : LevelPoint Y)
    (h : ∀ n, f.app n (a.pt n) = b.pt n) : LevelPoint (levelFiber f b) where
  pt n := fiberPoint (a.pt n) (h n)
  natural c := by
    apply WithTopology.ofTopology_injective
    apply Subtype.ext
    apply Prod.ext
    · exact a.natural c
    · ext t
      exact b.natural c

noncomputable def compareCell {X Y : SimpSpace.{u}} (f : X ⟶ Y) (b : LevelPoint Y)
    (n : SimplexCategory) :
    C((levelFiber f b).obj (op n) × simplex n,
      fiberSubtype (realizeMap f) (realizePoint b)) := by
  let pr : C((levelFiber f b).obj (op n) × simplex n, X.obj (op n)) :=
    ⟨fun p => (WithTopology.ofTopology p.1).val.1,
      continuous_fst.comp (continuous_subtype_val.comp ((forgetK _).continuous.comp continuous_fst))⟩
  let path : C((levelFiber f b).obj (op n) × simplex n, C(I, Y.obj (op n))) :=
    ⟨fun p => (WithTopology.ofTopology p.1).val.2,
      continuous_snd.comp (continuous_subtype_val.comp ((forgetK _).continuous.comp continuous_fst))⟩
  let coord : C((levelFiber f b).obj (op n) × simplex n, simplex n) := ⟨Prod.snd, continuous_snd⟩
  let eval : C(((levelFiber f b).obj (op n) × simplex n) × I, Y.obj (op n)) :=
    ⟨fun p => path p.1 p.2,
      continuous_eval.comp ((path.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let movedPath := ((cell n).comp (eval.prodMk (coord.comp ⟨Prod.fst, continuous_fst⟩))).curry
  let pair := ((cell n).comp (pr.prodMk coord)).prodMk movedPath
  have endpoints (p : (levelFiber f b).obj (op n) × simplex n) :
      (pair p).2 0 = realizeMap f (pair p).1 ∧ (pair p).2 1 = realizePoint b := by
    refine ⟨?_, ?_⟩
    · change cell n ((WithTopology.ofTopology p.1).val.2 0, p.2) =
        cell n (f.app (op n) (WithTopology.ofTopology p.1).val.1, p.2)
      rw [(WithTopology.ofTopology p.1).property.1]
    · change cell n ((WithTopology.ofTopology p.1).val.2 1, p.2) = realizePoint b
      rw [(WithTopology.ofTopology p.1).property.2]
      let a := SimplexCategory.const n (SimplexCategory.mk 0) 0
      have ht : simplexMap a p.2 = stdSimplex.vertex 0 := Subsingleton.elim _ _
      change Quot.mk (RealizationRel Y) ⟨n, (b.pt (op n), p.2)⟩ =
        Quot.mk (RealizationRel Y) ⟨SimplexCategory.mk 0, (b.pt _, stdSimplex.vertex 0)⟩
      rw [← ht, ← b.natural a.op]
      exact Quot.sound (RealizationRel.glue a (b.pt _) p.2)
  exact ⟨fun p => ⟨pair p, endpoints p⟩, pair.continuous.subtype_mk endpoints⟩

noncomputable def comparison {X Y : SimpSpace.{u}} (f : X ⟶ Y) (b : LevelPoint Y) :
    C(kSpace (realize (levelFiber f b)), hofib (realizeMap f) (realizePoint b)) :=
  kLift ((realizeLift (Y := TopCat.of _) (compareCell f b) (by
    intro n m a p t
    apply Subtype.ext
    apply Prod.ext
    · let x := (WithTopology.ofTopology p).val.1
      change cell n (X.map a.op x, t) = cell m (x, simplexMap a t)
      exact Quot.sound (RealizationRel.glue a x t)
    · ext s
      let y := (WithTopology.ofTopology p).val.2 s
      change cell n (Y.map a.op y, t) = cell m (y, simplexMap a t)
      exact Quot.sound (RealizationRel.glue a y t)
    )).comp (forgetK _))

def disc (T : Type u) : TopCat.{u} :=
  TopCat.of (WithTopology T ⊥)

def discPoint {T : Type u} (x : T) : disc T :=
  WithTopology.toTopology ⊥ x

def fromDisc {T : Type u} {X : TopCat.{u}} (f : T → X) : C(disc T, X) :=
  ⟨f ∘ WithTopology.ofTopology, by
    apply continuous_coinduced_dom.mpr
    exact continuous_bot⟩

def componentMap {X Y : TopCat.{u}} (f : C(X, Y)) :
    C(disc (ZerothHomotopy X), disc (ZerothHomotopy Y)) :=
  fromDisc (ZerothHomotopy.lift (fun x => discPoint (ZerothHomotopy.mk (f x)))
    (fun {_ _} p => congrArg discPoint (ZerothHomotopy.sound (p.map f.continuous))))

def components : TopCat.{u} ⥤ TopCat.{u} where
  obj X := disc (ZerothHomotopy X)
  map f := TopCat.ofHom (componentMap f.hom)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rcases ZerothHomotopy.mk_surjective (WithTopology.ofTopology x) with ⟨y, hy⟩
    rw [← WithTopology.toTopology_ofTopology ⊥ x, ← hy]
    rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rcases ZerothHomotopy.mk_surjective (WithTopology.ofTopology x) with ⟨y, hy⟩
    rw [← WithTopology.toTopology_ofTopology ⊥ x, ← hy]
    rfl

def levelComponents (X : SimpSpace.{u}) : SimpSpace.{u} := X ⋙ components

def levelComponentsMap {X Y : SimpSpace.{u}} (f : X ⟶ Y) :
    levelComponents X ⟶ levelComponents Y :=
  Functor.whiskerRight f components

def componentPoint {X : SimpSpace.{u}} (a : LevelPoint X) : LevelPoint (levelComponents X) where
  pt n := discPoint (ZerothHomotopy.mk (a.pt n))
  natural c := by
    change discPoint (ZerothHomotopy.mk (X.map c (a.pt _))) =
      discPoint (ZerothHomotopy.mk (a.pt _))
    rw [a.natural c]

def fiberComponentPoint {X Y : TopCat.{u}} (f : C(X, Y)) (b : Y) (p : hofib f b) :
    hofib (componentMap f) (discPoint (ZerothHomotopy.mk b)) :=
  fiberPoint (discPoint (ZerothHomotopy.mk (WithTopology.ofTopology p).val.1)) (by
    let q := WithTopology.ofTopology p
    change discPoint (ZerothHomotopy.mk (f q.val.1)) = discPoint (ZerothHomotopy.mk b)
    exact congrArg discPoint (ZerothHomotopy.sound
      (⟨q.val.2, q.property.1, q.property.2⟩ : Path (f q.val.1) b)))

def correctedLevelMap {X Y : SimpSpace.{u}} (f : X ⟶ Y) (b : LevelPoint Y) :
    levelComponents (levelFiber f b) ⟶ levelFiber (levelComponentsMap f) (componentPoint b) where
  app n := TopCat.ofHom (fromDisc (ZerothHomotopy.lift (fiberComponentPoint (f.app n).hom (b.pt n))
    (fun {_ _} p => by
      apply WithTopology.ofTopology_injective
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg discPoint (ZerothHomotopy.sound (p.map (continuous_fst.comp
          (continuous_subtype_val.comp (forgetK _).continuous))))
      · rfl)))
  naturality := by
    intro n m a
    apply ConcreteCategory.hom_ext
    intro x
    rcases ZerothHomotopy.mk_surjective (WithTopology.ofTopology x) with ⟨p, hp⟩
    rw [← WithTopology.toTopology_ofTopology ⊥ x, ← hp]
    apply WithTopology.ofTopology_injective
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · ext t
      change discPoint (ZerothHomotopy.mk (b.pt m)) =
        discPoint (ZerothHomotopy.mk (Y.map a (b.pt n)))
      rw [b.natural a]

noncomputable def componentComparison {X Y : SimpSpace.{u}} (f : X ⟶ Y) (b : LevelPoint Y) :
    C(kSpace (realize (levelComponents (levelFiber f b))),
      hofib (realizeMap (levelComponentsMap f)) (realizePoint (componentPoint b))) :=
  (comparison (levelComponentsMap f) (componentPoint b)).comp
    (kLift ((realizeMap (correctedLevelMap f b)).comp (forgetK _)))

def kPair {X Y : TopCat.{u}} (x : X) (y : Y) : kProduct X Y :=
  WithTopology.toTopology _ (x, y)

def HasHomotopy {X Y : TopCat.{u}} (f g : X → Y) : Prop :=
  ∃ H : C(kProduct (TopCat.of (ULift.{u} I)) X, Y),
    (∀ x, H (kPair (ULift.up (0 : I)) x) = f x) ∧
    (∀ x, H (kPair (ULift.up (1 : I)) x) = g x)

structure GroupCompleteHSpace (X : SimpSpace.{u}) where
  unit : LevelPoint X
  mul : ∀ n, C(kProduct (X.obj n) (X.obj n), X.obj n)
  natural_mul : ∀ {n m} (a : n ⟶ m) (x y : X.obj n),
    X.map a (mul n (kPair x y)) = mul m (kPair (X.map a x) (X.map a y))
  left_unit : ∀ n, HasHomotopy (fun x => mul n (kPair (unit.pt n) x)) id
  right_unit : ∀ n, HasHomotopy (fun x => mul n (kPair x (unit.pt n))) id
  component_group : ∀ n, Group (ZerothHomotopy (X.obj n))
  component_one : ∀ n, letI := component_group n
    ZerothHomotopy.mk (unit.pt n) = 1
  component_mul : ∀ n (x y : X.obj n), letI := component_group n
    ZerothHomotopy.mk (mul n (kPair x y)) = ZerothHomotopy.mk x * ZerothHomotopy.mk y

def PreservesMultiplication {X Y : SimpSpace.{u}}
    (A : GroupCompleteHSpace X) (B : GroupCompleteHSpace Y) (f : X ⟶ Y) : Prop :=
  ∀ n, HasHomotopy
    (fun p : kProduct (X.obj n) (X.obj n) => f.app n (A.mul n p))
    (fun p : kProduct (X.obj n) (X.obj n) =>
      B.mul n (kPair (f.app n (WithTopology.ofTopology p).1)
        (f.app n (WithTopology.ofTopology p).2)))

/--
Simon Markett, https://mathoverflow.net/questions/148802

For a map of simplicial group-complete H-spaces, are the homotopy fibres of the
realization comparison and of the corrected component comparison homotopy equivalent?

The opening description specifies bisimplicial sets. We realize the inner simplicial
sets first and use the simplex quotient in the outer direction. Multiplications and
paths use compactly generated products and compact-open path spaces with kification.
The phrase ‘map of simplicial group complete H-spaces’ is read as levelwise homotopy
unital multiplication natural in the outer simplicial direction, with an induced group
on path components, and a unit-preserving map preserving multiplication up to homotopy.
Units give the basepoints of the fibres. The units paired with constant paths give
the basepoints for the homotopy fibres of F and G. The displayed equivalence is read as
existence of a homotopy equivalence.

The edit replaces the source of G by the realization of the levelwise path components
of the homotopy fibres of f. The map from each such component to the fibre of the level
map on components sends the class of (x, path) to the component of x. Composing its
realization with the comparison for the map on components gives G.

As a control, take the identity on the outer simplicial discrete group E C₂ times
the inner map E Cᵣ → B Cᵣ, with r = 2 and 3. Enumeration in outer degrees 0 through 2
gave 2, 4 and 8 labels. In inner degrees 0 through 2, subtracting adjacent entries
modulo r gave r lifts of every simplex and r constant tuples over the unit. The
covering-space model gives a homotopy equivalence for F and a contractible target
with r discrete source points for G. The predicted defect component counts are
1 and 2 for r = 2, and 1 and 3 for r = 3.

Not stated here: The opening sufficient-criterion discussion is background. The edit
replaces the original source of G.
-/
theorem main :
    ∀ {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y)
    (A : GroupCompleteHSpace (realizedLevels X))
    (B : GroupCompleteHSpace (realizedLevels Y)),
    let fTop := Functor.whiskerRight f (SSet.toTop ⋙ kFunctor)
    ∀ (h : ∀ n, fTop.app n (A.unit.pt n) = B.unit.pt n)
      (_hf : PreservesMultiplication A B fTop),
    let F := comparison fTop B.unit
    let G := componentComparison fTop B.unit
    let b := levelFiberPoint A.unit B.unit h
    let x := WithTopology.toTopology _ (realizePoint b)
    let y := WithTopology.toTopology _ (realizePoint (componentPoint b))
    Nonempty (ContinuousMap.HomotopyEquiv (hofib F (F x)) (hofib G (G y))) := by
  sorry

end OMA.S_mo_148802
