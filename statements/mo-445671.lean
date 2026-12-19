import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Statement of `mo-445671`: The internalization hierarchy (`Cat(C)` and 2-completeness)

We formalize the strict 2-category `InternalCat C` of internal categories, internal functors,
and internal natural transformations in a category `C` with pullbacks, and state the exact
characterization of when `Cat(C)` is 2-complete (and how `Cat(-)` is 2-functorial):
1. Conical 2-products in `Cat(C)` exist (with full 2-universal property on functors and natural
   transformations) whenever `C` has pullbacks and `J`-indexed products.
2. Conical 2-equalizers in `Cat(C)` exist (with full 2-universal property on functors and natural
   transformations) whenever `C` has pullbacks and equalizers.
3. Cotensors by the walking arrow `2 = (0 -> 1)` (the internal arrow category `A^2`) exist in
   `Cat(C)` (with full 2-universal property on functors and natural transformations) whenever `C`
   has pullbacks.
4. Strict 2-functoriality: any pullback-preserving functor `Φ : C ⥤ D` induces a strict 2-functor
   `Cat(C) -> Cat(D)` preserving identities and compositions of both 1-cells and 2-cells.
5. Necessity (converse via discrete internal categories): if `Cat(C)` has conical 2-products of
   shape `J` (resp. conical 2-equalizers), then `C` has `J`-indexed products (resp. equalizers).
   Hence `Cat(C)` is 2-complete (has all small conical 2-limits and cotensors by `2`) if and only
   if `C` is complete.
-/

universe v u

namespace OMA.S_mo_445671

open CategoryTheory CategoryTheory.Limits

/-- An internal category in a category `C` with pullbacks.
Composable pairs are modeled by `pullback dom cod`, where `pullback.fst` is the second arrow `g`
and `pullback.snd` is the first arrow `f` (so `dom g = cod f`), and `comp` sends `(g, f)` to
`g ∘ f`. -/
structure InternalCat (C : Type u) [Category.{v} C] [HasPullbacks C] where
  obj : C
  mor : C
  dom : mor ⟶ obj
  cod : mor ⟶ obj
  id : obj ⟶ mor
  comp : pullback dom cod ⟶ mor
  id_dom : id ≫ dom = 𝟙 obj
  id_cod : id ≫ cod = 𝟙 obj
  comp_dom : comp ≫ dom = pullback.snd dom cod ≫ dom
  comp_cod : comp ≫ cod = pullback.fst dom cod ≫ cod
  left_unit :
    pullback.lift (cod ≫ id) (𝟙 mor)
        (by rw [Category.assoc, id_dom, Category.comp_id, Category.id_comp]) ≫ comp =
      𝟙 mor
  right_unit :
    pullback.lift (𝟙 mor) (dom ≫ id)
        (by rw [Category.id_comp, Category.assoc, id_cod, Category.comp_id]) ≫ comp =
      𝟙 mor
  assoc :
    pullback.lift
        (pullback.fst (pullback.snd dom cod ≫ dom) cod ≫ comp)
        (pullback.snd (pullback.snd dom cod ≫ dom) cod)
        (by
          rw [Category.assoc, comp_dom]
          exact pullback.condition) ≫ comp =
      pullback.lift
        (pullback.fst (pullback.snd dom cod ≫ dom) cod ≫ pullback.fst dom cod)
        (pullback.lift
          (pullback.fst (pullback.snd dom cod ≫ dom) cod ≫ pullback.snd dom cod)
          (pullback.snd (pullback.snd dom cod ≫ dom) cod)
          (by rw [Category.assoc]; exact pullback.condition) ≫ comp)
        (by
          rw [Category.assoc, Category.assoc, comp_cod, pullback.lift_fst_assoc, Category.assoc]
          exact congrArg (pullback.fst (pullback.snd dom cod ≫ dom) cod ≫ ·) pullback.condition) ≫
        comp

/-- An internal functor between internal categories in `C`. -/
structure InternalFunctor {C : Type u} [Category.{v} C] [HasPullbacks C]
    (A B : InternalCat C) where
  objMap : A.obj ⟶ B.obj
  morMap : A.mor ⟶ B.mor
  map_dom : morMap ≫ B.dom = A.dom ≫ objMap
  map_cod : morMap ≫ B.cod = A.cod ≫ objMap
  map_id : A.id ≫ morMap = objMap ≫ B.id
  map_comp :
    pullback.map A.dom A.cod B.dom B.cod morMap morMap objMap map_dom.symm map_cod.symm ≫ B.comp =
      A.comp ≫ morMap

/-- Identity internal functor. -/
noncomputable def InternalFunctor.id {C : Type u} [Category.{v} C] [HasPullbacks C]
    (A : InternalCat C) : InternalFunctor A A where
  objMap := 𝟙 A.obj
  morMap := 𝟙 A.mor
  map_dom := by simp
  map_cod := by simp
  map_id := by simp
  map_comp := by
    have h : pullback.map A.dom A.cod A.dom A.cod (𝟙 A.mor) (𝟙 A.mor) (𝟙 A.obj)
        (by simp) (by simp) = 𝟙 (pullback A.dom A.cod) := by
      apply pullback.hom_ext <;> simp
    rw [h, Category.id_comp, Category.comp_id]

/-- Composition of internal functors. -/
noncomputable def InternalFunctor.comp {C : Type u} [Category.{v} C] [HasPullbacks C]
    {A B D : InternalCat C} (F : InternalFunctor A B) (G : InternalFunctor B D) :
    InternalFunctor A D where
  objMap := F.objMap ≫ G.objMap
  morMap := F.morMap ≫ G.morMap
  map_dom := by rw [Category.assoc, G.map_dom, ← Category.assoc, F.map_dom, Category.assoc]
  map_cod := by rw [Category.assoc, G.map_cod, ← Category.assoc, F.map_cod, Category.assoc]
  map_id := by rw [← Category.assoc, F.map_id, Category.assoc, G.map_id, ← Category.assoc]
  map_comp := by
    have hdom : A.dom ≫ F.objMap ≫ G.objMap = (F.morMap ≫ G.morMap) ≫ D.dom := by
      rw [← Category.assoc, ← F.map_dom, Category.assoc, ← G.map_dom, ← Category.assoc]
    have hcod : A.cod ≫ F.objMap ≫ G.objMap = (F.morMap ≫ G.morMap) ≫ D.cod := by
      rw [← Category.assoc, ← F.map_cod, Category.assoc, ← G.map_cod, ← Category.assoc]
    have hmap :
        pullback.map A.dom A.cod D.dom D.cod (F.morMap ≫ G.morMap) (F.morMap ≫ G.morMap)
          (F.objMap ≫ G.objMap) hdom hcod =
        pullback.map A.dom A.cod B.dom B.cod F.morMap F.morMap F.objMap F.map_dom.symm F.map_cod.symm ≫
          pullback.map B.dom B.cod D.dom D.cod G.morMap G.morMap G.objMap G.map_dom.symm G.map_cod.symm := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
          Category.assoc]
      · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
          Category.assoc]
    rw [hmap, Category.assoc, G.map_comp, ← Category.assoc, F.map_comp, Category.assoc]

/-- An internal natural transformation between parallel internal functors `F, G : A -> B`. -/
structure InternalNatTrans {C : Type u} [Category.{v} C] [HasPullbacks C]
    {A B : InternalCat C} (F G : InternalFunctor A B) where
  app : A.obj ⟶ B.mor
  app_dom : app ≫ B.dom = F.objMap
  app_cod : app ≫ B.cod = G.objMap
  naturality :
    pullback.lift (A.cod ≫ app) F.morMap
        (by rw [Category.assoc, app_dom, F.map_cod]) ≫ B.comp =
      pullback.lift G.morMap (A.dom ≫ app)
        (by rw [G.map_dom, Category.assoc, app_cod]) ≫ B.comp

/-- Identity internal natural transformation. -/
noncomputable def InternalNatTrans.id {C : Type u} [Category.{v} C] [HasPullbacks C]
    {A B : InternalCat C} (F : InternalFunctor A B) : InternalNatTrans F F where
  app := F.objMap ≫ B.id
  app_dom := by rw [Category.assoc, B.id_dom, Category.comp_id]
  app_cod := by rw [Category.assoc, B.id_cod, Category.comp_id]
  naturality := by
    have hL :
        pullback.lift (A.cod ≫ F.objMap ≫ B.id) F.morMap
          (by rw [Category.assoc, Category.assoc, B.id_dom, Category.comp_id, F.map_cod]) =
        F.morMap ≫ pullback.lift (B.cod ≫ B.id) (𝟙 B.mor)
          (by rw [Category.assoc, B.id_dom, Category.comp_id, Category.id_comp]) := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc, ← F.map_cod,
          Category.assoc]
      · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, Category.comp_id]
    have hR :
        pullback.lift F.morMap (A.dom ≫ F.objMap ≫ B.id)
          (by rw [F.map_dom, Category.assoc, Category.assoc, B.id_cod, Category.comp_id]) =
        F.morMap ≫ pullback.lift (𝟙 B.mor) (B.dom ≫ B.id)
          (by rw [Category.id_comp, Category.assoc, B.id_cod, Category.comp_id]) := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, Category.comp_id]
      · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc, ← F.map_dom,
          Category.assoc]
    rw [hL, Category.assoc, B.left_unit, hR, Category.assoc, B.right_unit]

/-- Vertical composition of internal natural transformations `α : F => G` and `β : G => H`. -/
noncomputable def InternalNatTrans.vcomp {C : Type u} [Category.{v} C] [HasPullbacks C]
    {A B : InternalCat C} {F G H : InternalFunctor A B}
    (α : InternalNatTrans F G) (β : InternalNatTrans G H) :
    InternalNatTrans F H where
  app := pullback.lift β.app α.app (by rw [β.app_dom, α.app_cod]) ≫ B.comp
  app_dom := by rw [Category.assoc, B.comp_dom, pullback.lift_snd_assoc, α.app_dom]
  app_cod := by rw [Category.assoc, B.comp_cod, pullback.lift_fst_assoc, β.app_cod]
  naturality := by
    let p3 : A.mor ⟶ pullback (pullback.snd B.dom B.cod ≫ B.dom) B.cod :=
      pullback.lift
        (pullback.lift (A.cod ≫ β.app) (A.cod ≫ α.app)
          (by rw [Category.assoc, β.app_dom, Category.assoc, α.app_cod]))
        F.morMap
        (by
          rw [pullback.lift_snd_assoc, Category.assoc, α.app_dom, F.map_cod])
    have hL :
        pullback.lift (A.cod ≫ pullback.lift β.app α.app (by rw [β.app_dom, α.app_cod]) ≫ B.comp)
          F.morMap
          (by
            rw [Category.assoc, Category.assoc, B.comp_dom, pullback.lift_snd_assoc,
              α.app_dom, F.map_cod]) =
        p3 ≫ pullback.lift
          (pullback.fst (pullback.snd B.dom B.cod ≫ B.dom) B.cod ≫ B.comp)
          (pullback.snd (pullback.snd B.dom B.cod ≫ B.dom) B.cod)
          (by rw [Category.assoc, B.comp_dom]; exact pullback.condition) := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst,
          ← Category.assoc (f := A.cod), ← Category.assoc (f := p3), pullback.lift_fst]
        congr 1
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]
    rw [hL, Category.assoc, B.assoc]
    have hmid :
        p3 ≫ pullback.lift
          (pullback.fst (pullback.snd B.dom B.cod ≫ B.dom) B.cod ≫ pullback.fst B.dom B.cod)
          (pullback.lift
            (pullback.fst (pullback.snd B.dom B.cod ≫ B.dom) B.cod ≫ pullback.snd B.dom B.cod)
            (pullback.snd (pullback.snd B.dom B.cod ≫ B.dom) B.cod)
            (by rw [Category.assoc]; exact pullback.condition) ≫ B.comp)
          (by
            rw [Category.assoc, Category.assoc, B.comp_cod, pullback.lift_fst_assoc, Category.assoc]
            exact congrArg (pullback.fst (pullback.snd B.dom B.cod ≫ B.dom) B.cod ≫ ·)
              pullback.condition) =
        pullback.lift (A.cod ≫ β.app)
          (pullback.lift G.morMap (A.dom ≫ α.app)
            (by rw [G.map_dom, Category.assoc, α.app_cod]) ≫ B.comp)
          (by
            rw [Category.assoc, β.app_dom, Category.assoc, B.comp_cod, pullback.lift_fst_assoc,
              G.map_cod]) := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
          pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← α.naturality, ← Category.assoc]
        congr 1
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
            pullback.lift_fst]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]
    rw [← Category.assoc, hmid]
    let q3 : A.mor ⟶ pullback (pullback.snd B.dom B.cod ≫ B.dom) B.cod :=
      pullback.lift
        (pullback.lift (A.cod ≫ β.app) G.morMap
          (by rw [Category.assoc, β.app_dom, G.map_cod]))
        (A.dom ≫ α.app)
        (by
          rw [pullback.lift_snd_assoc, G.map_dom, Category.assoc, α.app_cod])
    have hM :
        pullback.lift (A.cod ≫ β.app)
          (pullback.lift G.morMap (A.dom ≫ α.app)
            (by rw [G.map_dom, Category.assoc, α.app_cod]) ≫ B.comp)
          (by
            rw [Category.assoc, β.app_dom, Category.assoc, B.comp_cod, pullback.lift_fst_assoc,
              G.map_cod]) =
        q3 ≫ pullback.lift
          (pullback.fst (pullback.snd B.dom B.cod ≫ B.dom) B.cod ≫ pullback.fst B.dom B.cod)
          (pullback.lift
            (pullback.fst (pullback.snd B.dom B.cod ≫ B.dom) B.cod ≫ pullback.snd B.dom B.cod)
            (pullback.snd (pullback.snd B.dom B.cod ≫ B.dom) B.cod)
            (by rw [Category.assoc]; exact pullback.condition) ≫ B.comp)
          (by
            rw [Category.assoc, Category.assoc, B.comp_cod, pullback.lift_fst_assoc, Category.assoc]
            exact congrArg (pullback.fst (pullback.snd B.dom B.cod ≫ B.dom) B.cod ≫ ·)
              pullback.condition) := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
          pullback.lift_fst]
      · rw [pullback.lift_snd, Category.assoc (f := q3), pullback.lift_snd, ← Category.assoc (f := q3)]
        congr 1
        apply pullback.hom_ext
        · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
            pullback.lift_snd]
        · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]
    rw [hM, Category.assoc, ← B.assoc]
    have hM2 :
        q3 ≫ pullback.lift
          (pullback.fst (pullback.snd B.dom B.cod ≫ B.dom) B.cod ≫ B.comp)
          (pullback.snd (pullback.snd B.dom B.cod ≫ B.dom) B.cod)
          (by rw [Category.assoc, B.comp_dom]; exact pullback.condition) =
        pullback.lift
          (pullback.lift H.morMap (A.dom ≫ β.app)
            (by rw [H.map_dom, Category.assoc, β.app_cod]) ≫ B.comp)
          (A.dom ≫ α.app)
          (by
            rw [Category.assoc, B.comp_dom, pullback.lift_snd_assoc, Category.assoc, β.app_dom,
              Category.assoc, α.app_cod]) := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
          ← β.naturality]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]
    rw [← Category.assoc, hM2]
    let r3 : A.mor ⟶ pullback (pullback.snd B.dom B.cod ≫ B.dom) B.cod :=
      pullback.lift
        (pullback.lift H.morMap (A.dom ≫ β.app)
          (by rw [H.map_dom, Category.assoc, β.app_cod]))
        (A.dom ≫ α.app)
        (by
          rw [pullback.lift_snd_assoc, Category.assoc, β.app_dom, Category.assoc, α.app_cod])
    have hR1 :
        pullback.lift
          (pullback.lift H.morMap (A.dom ≫ β.app)
            (by rw [H.map_dom, Category.assoc, β.app_cod]) ≫ B.comp)
          (A.dom ≫ α.app)
          (by
            rw [Category.assoc, B.comp_dom, pullback.lift_snd_assoc, Category.assoc, β.app_dom,
              Category.assoc, α.app_cod]) =
        r3 ≫ pullback.lift
          (pullback.fst (pullback.snd B.dom B.cod ≫ B.dom) B.cod ≫ B.comp)
          (pullback.snd (pullback.snd B.dom B.cod ≫ B.dom) B.cod)
          (by rw [Category.assoc, B.comp_dom]; exact pullback.condition) := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc (f := r3), pullback.lift_fst, ← Category.assoc (f := r3),
          pullback.lift_fst]
      · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd]
    rw [hR1, Category.assoc, B.assoc, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
        pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd,
        ← Category.assoc (f := r3), ← Category.assoc (f := A.dom)]
      congr 1
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
          Category.assoc, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.assoc, pullback.lift_snd]

/-- Right whiskering of an internal natural transformation `α : F => G` by `K : B -> D`. -/
noncomputable def InternalNatTrans.whiskerRight {C : Type u} [Category.{v} C] [HasPullbacks C]
    {A B D : InternalCat C} {F G : InternalFunctor A B}
    (α : InternalNatTrans F G) (K : InternalFunctor B D) :
    InternalNatTrans (F.comp K) (G.comp K) where
  app := α.app ≫ K.morMap
  app_dom := by
    rw [Category.assoc, K.map_dom, ← Category.assoc, α.app_dom]
    rfl
  app_cod := by
    rw [Category.assoc, K.map_cod, ← Category.assoc, α.app_cod]
    rfl
  naturality := by
    have hL :
        pullback.lift (A.cod ≫ α.app ≫ K.morMap) (F.morMap ≫ K.morMap)
          (by
            rw [Category.assoc, Category.assoc, K.map_dom, ← Category.assoc (f := α.app),
              α.app_dom, ← Category.assoc, ← F.map_cod, Category.assoc, ← K.map_cod,
              ← Category.assoc]) =
        pullback.lift (A.cod ≫ α.app) F.morMap
          (by rw [Category.assoc, α.app_dom, F.map_cod]) ≫
          pullback.map B.dom B.cod D.dom D.cod K.morMap K.morMap K.objMap
            K.map_dom.symm K.map_cod.symm := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
          Category.assoc]
      · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    have hR :
        pullback.lift (G.morMap ≫ K.morMap) (A.dom ≫ α.app ≫ K.morMap)
          (by
            rw [Category.assoc, K.map_dom, ← Category.assoc, G.map_dom, Category.assoc,
              Category.assoc, Category.assoc, K.map_cod, ← Category.assoc (f := α.app),
              α.app_cod]) =
        pullback.lift G.morMap (A.dom ≫ α.app)
          (by rw [G.map_dom, Category.assoc, α.app_cod]) ≫
          pullback.map B.dom B.cod D.dom D.cod K.morMap K.morMap K.objMap
            K.map_dom.symm K.map_cod.symm := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
          Category.assoc]
    change pullback.lift (A.cod ≫ α.app ≫ K.morMap) (F.morMap ≫ K.morMap) _ ≫ D.comp =
      pullback.lift (G.morMap ≫ K.morMap) (A.dom ≫ α.app ≫ K.morMap) _ ≫ D.comp
    rw [hL, Category.assoc, K.map_comp, ← Category.assoc, α.naturality, Category.assoc,
      ← K.map_comp, ← Category.assoc, ← hR]

/-- Left whiskering of an internal natural transformation `α : F => G` by `H : X -> A`. -/
noncomputable def InternalNatTrans.whiskerLeft {C : Type u} [Category.{v} C] [HasPullbacks C]
    {X A B : InternalCat C} (H : InternalFunctor X A) {F G : InternalFunctor A B}
    (α : InternalNatTrans F G) :
    InternalNatTrans (H.comp F) (H.comp G) where
  app := H.objMap ≫ α.app
  app_dom := by rw [Category.assoc, α.app_dom]; rfl
  app_cod := by rw [Category.assoc, α.app_cod]; rfl
  naturality := by
    have hL :
        pullback.lift (X.cod ≫ H.objMap ≫ α.app) (H.morMap ≫ F.morMap)
          (by
            rw [Category.assoc, Category.assoc, α.app_dom, ← Category.assoc, ← H.map_cod,
              Category.assoc, Category.assoc, F.map_cod]) =
        H.morMap ≫ pullback.lift (A.cod ≫ α.app) F.morMap
          (by rw [Category.assoc, α.app_dom, F.map_cod]) := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc, ← H.map_cod,
          Category.assoc]
      · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
    have hR :
        pullback.lift (H.morMap ≫ G.morMap) (X.dom ≫ H.objMap ≫ α.app)
          (by
            rw [Category.assoc, G.map_dom, ← Category.assoc, H.map_dom, Category.assoc,
              Category.assoc, Category.assoc, α.app_cod]) =
        H.morMap ≫ pullback.lift G.morMap (A.dom ≫ α.app)
          (by rw [G.map_dom, Category.assoc, α.app_cod]) := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
      · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc, ← H.map_dom,
          Category.assoc]
    change pullback.lift (X.cod ≫ H.objMap ≫ α.app) (H.morMap ≫ F.morMap) _ ≫ B.comp =
      pullback.lift (H.morMap ≫ G.morMap) (X.dom ≫ H.objMap ≫ α.app) _ ≫ B.comp
    rw [hL, Category.assoc, α.naturality, ← Category.assoc, ← hR]

/-- Discrete internal category on an object `X : C`. -/
noncomputable def discreteInternalCat {C : Type u} [Category.{v} C] [HasPullbacks C] (X : C) :
    InternalCat C where
  obj := X
  mor := X
  dom := 𝟙 X
  cod := 𝟙 X
  id := 𝟙 X
  comp := pullback.fst (𝟙 X) (𝟙 X)
  id_dom := Category.comp_id _
  id_cod := Category.comp_id _
  comp_dom := by
    rw [Category.comp_id, Category.comp_id]
    simpa using (pullback.condition (f := 𝟙 X) (g := 𝟙 X))
  comp_cod := by simp
  left_unit := by rw [pullback.lift_fst, Category.comp_id]
  right_unit := pullback.lift_fst _ _ _
  assoc := by
    rw [pullback.lift_fst, pullback.lift_fst]

/-- Discrete internal functor induced by a morphism `f : X ⟶ Y` in `C`. -/
noncomputable def discreteInternalFunctor {C : Type u} [Category.{v} C] [HasPullbacks C]
    {X Y : C} (f : X ⟶ Y) :
    InternalFunctor (discreteInternalCat X) (discreteInternalCat Y) where
  objMap := f
  morMap := f
  map_dom := by simp [discreteInternalCat]
  map_cod := by simp [discreteInternalCat]
  map_id := by simp [discreteInternalCat]
  map_comp := pullback.lift_fst _ _ _

/-- Main theorem for `mo-445671`: Exact characterization of 2-completeness and 2-functoriality of
the strict 2-category `Cat(C)` of internal categories in `C`. -/
theorem main :
    -- (1) Conical 2-products in Cat(C) from products in C
    (∀ (C : Type u) [Category.{v} C] [HasPullbacks C] (J : Type v)
      [HasLimitsOfShape (Discrete J) C] (A : J → InternalCat C),
      ∃ (P : InternalCat C) (π : ∀ j : J, InternalFunctor P (A j)),
        ∀ X : InternalCat C,
          (∀ F : ∀ j : J, InternalFunctor X (A j),
            ∃! H : InternalFunctor X P, ∀ j : J, H.comp (π j) = F j) ∧
          (∀ (H₁ H₂ : InternalFunctor X P)
            (α : ∀ j : J, InternalNatTrans (H₁.comp (π j)) (H₂.comp (π j))),
            ∃! β : InternalNatTrans H₁ H₂, ∀ j : J, β.whiskerRight (π j) = α j)) ∧
    -- (2) Conical 2-equalizers in Cat(C) from equalizers in C
    (∀ (C : Type u) [Category.{v} C] [HasPullbacks C] [HasEqualizers C]
      {A B : InternalCat C} (F G : InternalFunctor A B),
      ∃ (E : InternalCat C) (ι : InternalFunctor E A),
        ι.comp F = ι.comp G ∧
        ∀ X : InternalCat C,
          (∀ K : InternalFunctor X A, K.comp F = K.comp G →
            ∃! H : InternalFunctor X E, H.comp ι = K) ∧
          (∀ (H₁ H₂ : InternalFunctor X E)
            (β : InternalNatTrans (H₁.comp ι) (H₂.comp ι)),
            β.app ≫ F.morMap = β.app ≫ G.morMap →
            ∃! α : InternalNatTrans H₁ H₂, α.whiskerRight ι = β)) ∧
    -- (3) Cotensors by the walking arrow 2 in Cat(C) from pullbacks in C
    (∀ (C : Type u) [Category.{v} C] [HasPullbacks C] (A : InternalCat C),
      ∃ (P : InternalCat C) (d₀ d₁ : InternalFunctor P A) (ev : InternalNatTrans d₀ d₁),
        ∀ X : InternalCat C,
          (∀ (F G : InternalFunctor X A) (γ : InternalNatTrans F G),
            ∃! H : InternalFunctor X P,
              H.comp d₀ = F ∧ H.comp d₁ = G ∧ (ev.whiskerLeft H).app = γ.app) ∧
          (∀ (H₁ H₂ : InternalFunctor X P)
            (α₀ : InternalNatTrans (H₁.comp d₀) (H₂.comp d₀))
            (α₁ : InternalNatTrans (H₁.comp d₁) (H₂.comp d₁)),
            (ev.whiskerLeft H₁).vcomp α₁ = α₀.vcomp (ev.whiskerLeft H₂) →
            ∃! α : InternalNatTrans H₁ H₂,
              α.whiskerRight d₀ = α₀ ∧ α.whiskerRight d₁ = α₁)) ∧
    -- (4) Strict 2-functoriality of Cat(-) on pullback-preserving functors
    (∀ (C : Type u) [Category.{v} C] [HasPullbacks C]
      (D : Type u) [Category.{v} D] [HasPullbacks D]
      (Φ : C ⥤ D) [PreservesLimitsOfShape WalkingCospan Φ],
      ∃ (mapObj : InternalCat C → InternalCat D)
        (mapFun : ∀ {A B : InternalCat C},
          InternalFunctor A B → InternalFunctor (mapObj A) (mapObj B))
        (mapNat : ∀ {A B : InternalCat C} {F G : InternalFunctor A B},
          InternalNatTrans F G → InternalNatTrans (mapFun F) (mapFun G)),
        (∀ A, (mapObj A).obj = Φ.obj A.obj) ∧
        (∀ A, mapFun (InternalFunctor.id A) = InternalFunctor.id (mapObj A)) ∧
        (∀ {A B E : InternalCat C} (F : InternalFunctor A B) (G : InternalFunctor B E),
          mapFun (F.comp G) = (mapFun F).comp (mapFun G)) ∧
        (∀ {A B : InternalCat C} (F : InternalFunctor A B),
          mapNat (InternalNatTrans.id F) = InternalNatTrans.id (mapFun F)) ∧
        (∀ {A B : InternalCat C} {F G H : InternalFunctor A B}
          (α : InternalNatTrans F G) (β : InternalNatTrans G H),
          mapNat (α.vcomp β) = (mapNat α).vcomp (mapNat β))) ∧
    -- (5) Necessity: 2-products and 2-equalizers in Cat(C) imply products and equalizers in C
    ((∀ (C : Type u) [Category.{v} C] [HasPullbacks C] (J : Type v) (X : J → C),
      (∃ (P : InternalCat C) (π : ∀ j : J, InternalFunctor P (discreteInternalCat (X j))),
        ∀ Y : InternalCat C, ∀ F : ∀ j : J, InternalFunctor Y (discreteInternalCat (X j)),
          ∃! H : InternalFunctor Y P, ∀ j : J, H.comp (π j) = F j) →
      Nonempty (LimitCone (Discrete.functor X))) ∧
     (∀ (C : Type u) [Category.{v} C] [HasPullbacks C] {X Y : C} (f g : X ⟶ Y),
      (∃ (E : InternalCat C) (ι : InternalFunctor E (discreteInternalCat X)),
        ι.comp (discreteInternalFunctor f) = ι.comp (discreteInternalFunctor g) ∧
        ∀ Z : InternalCat C, ∀ K : InternalFunctor Z (discreteInternalCat X),
          K.comp (discreteInternalFunctor f) = K.comp (discreteInternalFunctor g) →
          ∃! H : InternalFunctor Z E, H.comp ι = K) →
      HasEqualizer f g)) := by
  sorry

end OMA.S_mo_445671
