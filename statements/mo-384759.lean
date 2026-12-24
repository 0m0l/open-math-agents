import Mathlib

/-!
# Small categories as a pullback of graphs and simplicial sets (Segal condition)

Source: https://mathoverflow.net/questions/384759 (question body, paragraphs 1–2).
The question recalls the presentation of the category of small categories as a pullback
in `Cat`: the category `Path` of finite directed paths embeds via a bijective-on-objects
functor into the simplex category `Δ`, the category of directed graphs embeds fully
faithfully into presheaves on `Path` (via length-`n` paths), restriction along
`Path → Δ` sends simplicial sets to presheaves on `Path`, and the pullback of graphs
and simplicial sets over `PSh(Path)` is equivalent to the full subcategory of simplicial
sets satisfying the (strict) Segal condition, i.e. to `Cat`.

Conventions and definitions (mapped directly to Mathlib):
- `PathCat` has objects `ℕ` (representing the directed path graph `0 → 1 → ⋯ → n`) and
  morphisms `m ⟶ n` given by `{k : ℕ // k + m ≤ n}` (contiguous interval inclusions
  `i ↦ k + i`, i.e. inert maps in `Δ`).
- `pathToSimplex : PathCat ⥤ SimplexCategory` maps `m ↦ ⦋m⦌` and `k ↦ (i ↦ k + i)`.
- `restrictPath : SSet.{u} ⥤ (PathCatᵒᵖ ⥤ Type u)` is precomposition with `pathToSimplex.op`.
- `GraphCat.{u}` is the category of small directed multigraphs `(V, E, src, tgt)`.
- `pathNerve : GraphCat.{u} ⥤ (PathCatᵒᵖ ⥤ Type u)` assigns to `G` and `n` the type of
  directed paths of length `n` in `G`.
- `forgetToGraph : Cat.{u, u} ⥤ GraphCat.{u}` takes the underlying directed graph of a
  small category.
- `SegalSSet.{u}` is the full subcategory of `SSet.{u}` spanned by `SSet.IsStrictSegal`.
- `SegalPullback.{u}` is the pseudo-pullback (iso-comma) category of `pathNerve` and
  `restrictPath`, with objects `(G, X, α : pathNerve.obj G ≅ restrictPath.obj X)`.

What is stated in `main`:
1. `pathToSimplex` is bijective on objects and faithful.
2. `pathNerve` is full and faithful (`GraphCat` embeds as a full subcategory of `PSh(Path)`).
3. For any `X : SSet.{u}`, `X.IsStrictSegal` holds iff `restrictPath.obj X` lies in the
   essential image of `pathNerve`.
4. `nerveFunctor` factors through `SegalSSet.{u}` as an equivalence of categories
   `Cat.{u, u} ≌ SegalSSet.{u}`.
5. The canonical functor `catToPullback : Cat.{u, u} ⥤ SegalPullback.{u}` is an
   equivalence of categories (presenting `Cat` as the pullback of `GraphCat` and `SSet`
   over `PathCatᵒᵖ ⥤ Type u`).

Not formalized here: the open question in paragraph 3 asking for an analogous cubical
(with connections) presentation of groupoids, or Weber's nerve theorem for monadicity.

Credit: @yhay81
-/

namespace OMA.S_mo_384759

universe u

open CategoryTheory Opposite Simplicial SimplexCategory

/-- The category `Path` of finite directed path graphs `0 → 1 → ⋯ → n`, with morphisms
given by contiguous interval inclusions `i ↦ k + i`. -/
structure PathCat : Type where
  len : ℕ

/-- Morphisms in `PathCat`: offsets `k` with `k + m ≤ n`. -/
structure PathHom (m n : PathCat) : Type where
  off : ℕ
  hle : off + m.len ≤ n.len

instance instCategoryPathCat : Category PathCat where
  Hom m n := PathHom m n
  id m := ⟨0, by omega⟩
  comp f g := ⟨g.off + f.off, by have := f.hle; have := g.hle; omega⟩
  id_comp f := by cases f; dsimp
  comp_id f := by cases f; dsimp; congr 1; exact Nat.zero_add _
  assoc f g h := by cases f; cases g; cases h; dsimp; congr 1; exact (Nat.add_assoc _ _ _).symm

/-- The bijective-on-objects inclusion `PathCat ⥤ SimplexCategory` sending `m ↦ ⦋m⦌`
and offset `k` to the order-preserving map `i ↦ k + i`. -/
def pathToSimplex : PathCat ⥤ SimplexCategory where
  obj m := ⦋m.len⦌
  map {m n} f :=
    SimplexCategory.Hom.mk
      ⟨fun i => ⟨f.off + i.val, by
          have h1 := f.hle
          have h2 : i.val < m.len + 1 := i.isLt
          change f.off + i.val < n.len + 1
          omega⟩,
        fun _ _ h => Nat.add_le_add_left h f.off⟩
  map_id m := by
    ext i : 3
    exact Fin.ext (Nat.zero_add i.val)
  map_comp f g := by
    ext i : 3
    exact Fin.ext (Nat.add_assoc g.off f.off i.val)

/-- Restriction of simplicial sets to presheaves on `PathCat`. -/
def restrictPath : SSet.{u} ⥤ (PathCatᵒᵖ ⥤ Type u) :=
  (Functor.whiskeringLeft PathCatᵒᵖ SimplexCategoryᵒᵖ (Type u)).obj pathToSimplex.op

/-- A small directed multigraph. -/
structure GraphCat : Type (u + 1) where
  V : Type u
  E : Type u
  src : E → V
  tgt : E → V

/-- A morphism of directed multigraphs. -/
structure GraphHom (G H : GraphCat.{u}) : Type u where
  mapV : G.V → H.V
  mapE : G.E → H.E
  map_src : ∀ e : G.E, H.src (mapE e) = mapV (G.src e)
  map_tgt : ∀ e : G.E, H.tgt (mapE e) = mapV (G.tgt e)

instance instCategoryGraphCat : Category GraphCat.{u} where
  Hom G H := GraphHom G H
  id G := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  comp f g :=
    ⟨g.mapV ∘ f.mapV, g.mapE ∘ f.mapE,
      fun e => by simp [g.map_src, f.map_src],
      fun e => by simp [g.map_tgt, f.map_tgt]⟩
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc f g h := by cases f; cases g; cases h; rfl

/-- A directed path of length `n` in a graph `G`. -/
structure GraphPath (G : GraphCat.{u}) (n : ℕ) : Type u where
  vertex : Fin (n + 1) → G.V
  arrow : Fin n → G.E
  arrow_src : ∀ i : Fin n, G.src (arrow i) = vertex i.castSucc
  arrow_tgt : ∀ i : Fin n, G.tgt (arrow i) = vertex i.succ

/-- Restriction of a graph path along a morphism in `PathCat`. -/
def graphPathMap {G : GraphCat.{u}} {m n : PathCat} (f : m ⟶ n) (p : GraphPath G n.len) :
    GraphPath G m.len where
  vertex i := p.vertex ⟨f.off + i.val, by have := f.hle; have := i.isLt; omega⟩
  arrow i := p.arrow ⟨f.off + i.val, by have := f.hle; have := i.isLt; omega⟩
  arrow_src i := p.arrow_src ⟨f.off + i.val, by have := f.hle; have := i.isLt; omega⟩
  arrow_tgt i :=
    (p.arrow_tgt ⟨f.off + i.val, by have := f.hle; have := i.isLt; omega⟩).trans
      (congrArg p.vertex (Fin.ext (by dsimp [Fin.succ]; omega)))

/-- The path-nerve functor `GraphCat ⥤ (PathCatᵒᵖ ⥤ Type u)`. -/
def pathNerve : GraphCat.{u} ⥤ (PathCatᵒᵖ ⥤ Type u) where
  obj G :=
    { obj := fun m => GraphPath G m.unop.len
      map := fun f => TypeCat.ofHom (graphPathMap f.unop)
      map_id := fun m => by
        ext p
        cases p with
        | mk v a hs ht =>
          dsimp only [CategoryStruct.id, TypeCat.hom_ofHom, graphPathMap]
          congr 1 <;> funext i <;> congr 1 <;> exact Fin.ext (Nat.zero_add i.val)
      map_comp := fun {m n k} f g => by
        ext p
        cases p with
        | mk v a hs ht =>
          dsimp only [TypeCat.hom_ofHom, graphPathMap, Function.comp_apply,
            Quiver.Hom.unop_op, unop_comp, CategoryStruct.comp]
          change GraphPath.mk
              (fun i => v ⟨(f.unop.off + g.unop.off) + i.val, _⟩)
              (fun i => a ⟨(f.unop.off + g.unop.off) + i.val, _⟩) _ _ =
            GraphPath.mk
              (fun i => v ⟨f.unop.off + (g.unop.off + i.val), _⟩)
              (fun i => a ⟨f.unop.off + (g.unop.off + i.val), _⟩) _ _
          congr 1 <;> funext i <;> congr 1 <;> exact Fin.ext (Nat.add_assoc f.unop.off g.unop.off i.val) }
  map {G H} φ :=
    { app := fun m => TypeCat.ofHom fun p =>
        { vertex := fun i => φ.mapV (p.vertex i)
          arrow := fun i => φ.mapE (p.arrow i)
          arrow_src := fun i => by rw [φ.map_src, p.arrow_src]
          arrow_tgt := fun i => by rw [φ.map_tgt, p.arrow_tgt] }
      naturality := fun _ _ _ => rfl }
  map_id G := by
    apply NatTrans.ext; funext m; ext p
    cases p; rfl
  map_comp f g := by
    apply NatTrans.ext; funext m; ext p
    cases p; rfl

/-- Underlying directed graph of a small category. -/
def forgetToGraph : Cat.{u, u} ⥤ GraphCat.{u} where
  obj C :=
    { V := C
      E := Σ x y : C, x ⟶ y
      src := fun e => e.1
      tgt := fun e => e.2.1 }
  map {_C _D} F :=
    { mapV := fun x => F.toFunctor.obj x
      mapE := fun e => ⟨F.toFunctor.obj e.1, F.toFunctor.obj e.2.1, F.toFunctor.map e.2.2⟩
      map_src := fun _ => rfl
      map_tgt := fun _ => rfl }
  map_id _C := rfl
  map_comp _f _g := rfl

/-- Helper converting a single edge of `forgetToGraph.obj C` with matched endpoints to a
morphism in `C`. -/
def edgeHom (C : Cat.{u, u}) {x y : C} (e : Σ a b : C, a ⟶ b)
    (hs : e.1 = x) (ht : e.2.1 = y) : x ⟶ y :=
  eqToHom hs.symm ≫ e.2.2 ≫ eqToHom ht

/-- Convert a path in the underlying graph of `C` to a `ComposableArrows C n`. -/
noncomputable def graphPathToArrows {C : Cat.{u, u}} {n : ℕ}
    (p : GraphPath (forgetToGraph.obj C) n) : ComposableArrows C n :=
  ComposableArrows.mkOfObjOfMapSucc p.vertex fun i =>
    edgeHom C (p.arrow i) (p.arrow_src i) (p.arrow_tgt i)

/-- Convert a `ComposableArrows C n` to a path in the underlying graph of `C`. -/
def arrowsToGraphPath {C : Cat.{u, u}} {n : ℕ}
    (F : ComposableArrows C n) : GraphPath (forgetToGraph.obj C) n where
  vertex i := F.obj i
  arrow i := ⟨F.obj i.castSucc, F.obj i.succ, F.map' i.val (i.val + 1)⟩
  arrow_src _ := rfl
  arrow_tgt _ := rfl

/-- Helper showing that `graphPathToArrows` and `arrowsToGraphPath` are mutually inverse. -/
noncomputable def graphPathArrowsEquiv (C : Cat.{u, u}) (n : ℕ) :
    GraphPath (forgetToGraph.obj C) n ≃ ComposableArrows C n where
  toFun := graphPathToArrows
  invFun := arrowsToGraphPath
  left_inv p := by
    cases p with
    | mk v a hs ht =>
      dsimp only [forgetToGraph] at v a hs ht
      have harrow :
          (arrowsToGraphPath (graphPathToArrows (C := C) ⟨v, a, hs, ht⟩)).arrow = a := by
        funext i
        dsimp only [arrowsToGraphPath, graphPathToArrows]
        have hmap := ComposableArrows.mkOfObjOfMapSucc_map_succ
          (obj := v) (mapSucc := fun j => edgeHom C (a j) (hs j) (ht j)) i.val i.isLt
        change (⟨(ComposableArrows.mkOfObjOfMapSucc v fun j => edgeHom C (a j) (hs j) (ht j)).obj i.castSucc,
            (ComposableArrows.mkOfObjOfMapSucc v fun j => edgeHom C (a j) (hs j) (ht j)).obj i.succ,
            (ComposableArrows.mkOfObjOfMapSucc v fun j => edgeHom C (a j) (hs j) (ht j)).map' i.val (i.val + 1)⟩ :
              Σ x y : C, x ⟶ y) = a i
        rw [hmap]
        change (⟨v i.castSucc, v i.succ, edgeHom C (a i) (hs i) (ht i)⟩ : Σ x y : C, x ⟶ y) = a i
        have haux : ∀ (e : Σ x y : C, x ⟶ y) (h1 : e.1 = v i.castSucc) (h2 : e.2.1 = v i.succ),
            (⟨v i.castSucc, v i.succ, edgeHom C e h1 h2⟩ : Σ x y : C, x ⟶ y) = e := by
          rintro ⟨x, y, f⟩ h1 h2
          dsimp only at h1 h2
          subst h1; subst h2
          simp [edgeHom]
        exact haux (a i) (hs i) (ht i)
      have hobj :
          (arrowsToGraphPath (graphPathToArrows (C := C) ⟨v, a, hs, ht⟩)).vertex = v := rfl
      cases hq : arrowsToGraphPath (graphPathToArrows (C := C) ⟨v, a, hs, ht⟩)
      rw [hq] at hobj harrow
      dsimp only at hobj harrow
      subst hobj; subst harrow; rfl
  right_inv F := by
    refine ComposableArrows.ext (fun _ => rfl) fun i hi => ?_
    have hmap := ComposableArrows.mkOfObjOfMapSucc_map_succ
      (obj := F.obj)
      (mapSucc := fun j : Fin n =>
        edgeHom C (⟨F.obj j.castSucc, F.obj j.succ, F.map' j.val (j.val + 1)⟩ :
          Σ a b : C, a ⟶ b) rfl rfl)
      i hi
    change (ComposableArrows.mkOfObjOfMapSucc F.obj fun j : Fin n =>
        edgeHom C ⟨F.obj j.castSucc, F.obj j.succ, F.map' j.val (j.val + 1)⟩ rfl rfl).map'
        i (i + 1) = _
    rw [hmap]
    dsimp only [edgeHom, ComposableArrows.map']
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    have heq : ∀ {a b : C} (g : a ⟶ b) (h1 : a = a) (h2 : b = b),
        g = eqToHom h1 ≫ g ≫ eqToHom h2 := by
      intro _ _ _ _ _; simp
    exact heq _ _ _

/-- Canonical natural isomorphism `forgetToGraph ⋙ pathNerve ≅ nerveFunctor ⋙ restrictPath`. -/
noncomputable def pathNerveForgetIso :
    forgetToGraph.{u} ⋙ pathNerve.{u} ≅ nerveFunctor.{u, u} ⋙ restrictPath.{u} :=
  NatIso.ofComponents
    (fun C => NatIso.ofComponents
      (fun m => Equiv.toIso (graphPathArrowsEquiv C m.unop.len))
      (fun {m n} f => by
        ext p
        dsimp only [Equiv.toIso_hom_hom_apply, TypeCat.hom_ofHom,
          graphPathArrowsEquiv, Equiv.coe_fn_mk]
        change graphPathToArrows (graphPathMap f.unop p) =
          (nerve C).map (pathToSimplex.map f.unop).op (graphPathToArrows p)
        refine ComposableArrows.ext (fun _ => rfl) fun i hi => ?_
        have hlt : f.unop.off + i < m.unop.len := by
          have := f.unop.hle; omega
        have hL : (graphPathToArrows (graphPathMap f.unop p)).map' i (i + 1) =
            edgeHom C ((graphPathMap f.unop p).arrow ⟨i, hi⟩)
              ((graphPathMap f.unop p).arrow_src ⟨i, hi⟩)
              ((graphPathMap f.unop p).arrow_tgt ⟨i, hi⟩) :=
          ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i hi
        have hR' : (graphPathToArrows p).map' (f.unop.off + i) (f.unop.off + i + 1) =
            edgeHom C (p.arrow ⟨f.unop.off + i, hlt⟩)
              (p.arrow_src ⟨f.unop.off + i, hlt⟩)
              (p.arrow_tgt ⟨f.unop.off + i, hlt⟩) :=
          ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ (f.unop.off + i) hlt
        have hR : ((nerve C).map (pathToSimplex.map f.unop).op (graphPathToArrows p)).map'
              i (i + 1) =
            (graphPathToArrows p).map' (f.unop.off + i) (f.unop.off + i + 1) := by
          change (graphPathToArrows p).map _ = (graphPathToArrows p).map _
          congr 1
        have hmid :
            ∀ (e : Σ a b : C, a ⟶ b) {x y x' y' : C}
              (h1 : e.1 = x) (h2 : e.2.1 = y) (h1' : e.1 = x') (h2' : e.2.1 = y')
              (hx : x = x') (hy : y' = y),
              edgeHom C e h1 h2 = eqToHom hx ≫ edgeHom C e h1' h2' ≫ eqToHom hy := by
          rintro ⟨a, b, g⟩ x y x' y' h1 h2 h1' h2' hx hy
          dsimp only at h1 h2 h1' h2'
          subst h1; subst h2; subst hx; subst hy
          simp [edgeHom]
        have hstep1 := hmid (p.arrow ⟨f.unop.off + i, hlt⟩)
          ((graphPathMap f.unop p).arrow_src ⟨i, hi⟩)
          ((graphPathMap f.unop p).arrow_tgt ⟨i, hi⟩)
          (p.arrow_src ⟨f.unop.off + i, hlt⟩)
          (p.arrow_tgt ⟨f.unop.off + i, hlt⟩)
          rfl rfl
        have hstep2 := congrArg (fun g => eqToHom (rfl : _ = _) ≫ g ≫ eqToHom (rfl : _ = _))
          (hR'.symm.trans hR.symm)
        exact hL.trans (hstep1.trans hstep2)))
    (fun {C D} F => by
      apply NatTrans.ext; funext m; ext p
      dsimp only [Functor.comp_obj, Functor.comp_map, NatTrans.comp_app,
        pathNerve, restrictPath, Equiv.toIso_hom_hom_apply, TypeCat.hom_ofHom,
        graphPathArrowsEquiv, Equiv.coe_fn_mk]
      change graphPathToArrows ((pathNerve.map (forgetToGraph.map F)).app m p) =
        ((nerveFunctor.map F).app (op ⦋m.unop.len⦌)) (graphPathToArrows p)
      refine ComposableArrows.ext (fun _ => rfl) fun i hi => ?_
      have hsrc : ((forgetToGraph.map F).mapE (p.arrow ⟨i, hi⟩)).1 =
          F.toFunctor.obj (p.vertex ⟨i, by omega⟩) :=
        congrArg F.toFunctor.obj (p.arrow_src ⟨i, hi⟩)
      have htgt : ((forgetToGraph.map F).mapE (p.arrow ⟨i, hi⟩)).2.1 =
          F.toFunctor.obj (p.vertex ⟨i + 1, by omega⟩) :=
        congrArg F.toFunctor.obj (p.arrow_tgt ⟨i, hi⟩)
      have hL : (graphPathToArrows ((pathNerve.map (forgetToGraph.map F)).app m p)).map'
            i (i + 1) =
          edgeHom D ((forgetToGraph.map F).mapE (p.arrow ⟨i, hi⟩)) hsrc htgt :=
        ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i hi
      have hR : (((nerveFunctor.map F).app (op ⦋m.unop.len⦌)) (graphPathToArrows p)).map'
            i (i + 1) =
          F.toFunctor.map ((graphPathToArrows p).map' i (i + 1)) := rfl
      have hR' : (graphPathToArrows p).map' i (i + 1) =
          edgeHom C (p.arrow ⟨i, hi⟩) (p.arrow_src ⟨i, hi⟩) (p.arrow_tgt ⟨i, hi⟩) :=
        ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i hi
      have hmap :
          ∀ (e : Σ a b : C, a ⟶ b) {x y : C} {x' y' : D}
            (h1 : e.1 = x) (h2 : e.2.1 = y)
            (h1' : F.toFunctor.obj e.1 = x') (h2' : F.toFunctor.obj e.2.1 = y')
            (hx : x' = F.toFunctor.obj x) (hy : F.toFunctor.obj y = y'),
            edgeHom D ⟨F.toFunctor.obj e.1, F.toFunctor.obj e.2.1, F.toFunctor.map e.2.2⟩ h1' h2' =
              eqToHom hx ≫ F.toFunctor.map (edgeHom C e h1 h2) ≫ eqToHom hy := by
        rintro ⟨a, b, g⟩ x y x' y' h1 h2 h1' h2' hx hy
        dsimp only at h1 h2 h1' h2'
        subst h1; subst h2; subst h1'; subst h2'
        simp [edgeHom]
      have hstep1 := hmap (p.arrow ⟨i, hi⟩)
        (p.arrow_src ⟨i, hi⟩) (p.arrow_tgt ⟨i, hi⟩) hsrc htgt rfl rfl
      have hstep2 := congrArg (fun g => eqToHom (rfl : _ = _) ≫ g ≫ eqToHom (rfl : _ = _))
        ((congrArg F.toFunctor.map hR'.symm).trans hR.symm)
      exact hL.trans (hstep1.trans hstep2))

/-- Full subcategory of simplicial sets satisfying the strict Segal condition. -/
abbrev SegalSSet : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : SSet.{u} => X.IsStrictSegal

/-- The pullback (iso-comma) category `GraphCat ×_{PSh(PathCat)} SSet`. -/
structure SegalPullback : Type (u + 1) where
  graph : GraphCat.{u}
  sset : SSet.{u}
  iso : pathNerve.{u}.obj graph ≅ restrictPath.{u}.obj sset

/-- Morphisms in `SegalPullback`. -/
structure SegalPullbackHom (P Q : SegalPullback.{u}) : Type u where
  mapG : P.graph ⟶ Q.graph
  mapX : P.sset ⟶ Q.sset
  comm : pathNerve.map mapG ≫ Q.iso.hom = P.iso.hom ≫ restrictPath.map mapX

instance instCategorySegalPullback : Category SegalPullback.{u} where
  Hom P Q := SegalPullbackHom P Q
  id P := ⟨𝟙 P.graph, 𝟙 P.sset, by simp⟩
  comp f g :=
    ⟨f.mapG ≫ g.mapG, f.mapX ≫ g.mapX, by
      rw [Functor.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm,
        Category.assoc, Functor.map_comp]⟩
  id_comp f := by cases f; simp only [Category.id_comp]
  comp_id f := by cases f; simp only [Category.comp_id]
  assoc f g h := by cases f; cases g; cases h; simp only [Category.assoc]

/-- Canonical functor `Cat ⥤ SegalPullback` induced by `forgetToGraph` and `nerveFunctor`. -/
noncomputable def catToPullback : Cat.{u, u} ⥤ SegalPullback.{u} where
  obj C :=
    { graph := forgetToGraph.obj C
      sset := nerveFunctor.obj C
      iso := pathNerveForgetIso.app C }
  map {C D} F :=
    { mapG := forgetToGraph.map F
      mapX := nerveFunctor.map F
      comm := pathNerveForgetIso.hom.naturality F }
  map_id C := by
    have hext : ∀ (f g : SegalPullbackHom
        { graph := forgetToGraph.obj C, sset := nerveFunctor.obj C, iso := pathNerveForgetIso.app C }
        { graph := forgetToGraph.obj C, sset := nerveFunctor.obj C, iso := pathNerveForgetIso.app C }),
        f.mapG = g.mapG → f.mapX = g.mapX → f = g := by
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl rfl; rfl
    exact hext _ _ (forgetToGraph.map_id C) (nerveFunctor.map_id C)
  map_comp {C D E} f g := by
    have hext : ∀ (a b : SegalPullbackHom
        { graph := forgetToGraph.obj C, sset := nerveFunctor.obj C, iso := pathNerveForgetIso.app C }
        { graph := forgetToGraph.obj E, sset := nerveFunctor.obj E, iso := pathNerveForgetIso.app E }),
        a.mapG = b.mapG → a.mapX = b.mapX → a = b := by
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl rfl; rfl
    exact hext _ _ (forgetToGraph.map_comp f g) (nerveFunctor.map_comp f g)

theorem main :
    (Function.Bijective pathToSimplex.obj ∧ pathToSimplex.Faithful) ∧
    (pathNerve.{u}.Full ∧ pathNerve.{u}.Faithful) ∧
    (∀ X : SSet.{u}, X.IsStrictSegal ↔
      ∃ G : GraphCat.{u}, Nonempty (restrictPath.{u}.obj X ≅ pathNerve.{u}.obj G)) ∧
    (∃ F : Cat.{u, u} ⥤ SegalSSet.{u},
      F ⋙ ObjectProperty.ι _ = nerveFunctor.{u, u} ∧ F.IsEquivalence) ∧
    (catToPullback.{u}.IsEquivalence) := by
  sorry

end OMA.S_mo_384759
