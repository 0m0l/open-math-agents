/-
MathOverflow #351992: Monoidal structure in which oplax monoidal functors
correspond to monoid objects.
Source: https://mathoverflow.net/questions/351992/monoidal-structure-in-which-oplax-monoidal-functors-correspond-to-monoid-objects

We formalize three complementary constructive equivalences answering MO #351992:
1. Universal property of the end-based dual Day convolution `coDay` on `[C, Type]`:
   natural transformations `H ⟶ coDay F G` are in canonical bijection with
   oplax bimaps `H (a ⊗ b) → F a × G b`.
2. Exact bijection between comonoids in `([C, Type], coDay)` (equivalently,
   monoid objects in the opposite monoidal category `([C, Type]^op, coDay^op)`)
   and oplax monoidal functors `C → Type`.
3. General opposite-category duality: for arbitrary monoidal categories `C, D`,
   oplax monoidal functors `F : C → D` are in exact bijection with lax monoidal
   functors `F^op : C^op → D^op`.
-/

import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_351992

/-- A small category with objects in `Type` and morphisms in `Type`. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ a, Hom a a
  comp : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  id_comp : ∀ {a b} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b} (f : Hom a b), comp f (id b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)

/-- The opposite category `C^op`. -/
def SmallCat.op (C : SmallCat) : SmallCat where
  Obj := C.Obj
  Hom a b := C.Hom b a
  id a := C.id a
  comp f g := C.comp g f
  id_comp f := C.comp_id f
  comp_id f := C.id_comp f
  assoc f g h := (C.assoc h g f).symm

/-- A monoidal category with explicit structural isomorphisms. -/
structure MonoidalCat extends SmallCat where
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {a a' b b'}, Hom a a' → Hom b b' →
    Hom (tensorObj a b) (tensorObj a' b')
  tensor_id : ∀ a b, tensorHom (id a) (id b) = id (tensorObj a b)
  tensor_comp : ∀ {a a' a'' b b' b''}
    (f : Hom a a') (f' : Hom a' a'') (g : Hom b b') (g' : Hom b' b''),
    tensorHom (comp f f') (comp g g') = comp (tensorHom f g) (tensorHom f' g')
  unitObj : Obj
  assocHom : ∀ a b c, Hom (tensorObj (tensorObj a b) c) (tensorObj a (tensorObj b c))
  assocInv : ∀ a b c, Hom (tensorObj a (tensorObj b c)) (tensorObj (tensorObj a b) c)
  assoc_hom_inv : ∀ a b c, comp (assocHom a b c) (assocInv a b c) = id _
  assoc_inv_hom : ∀ a b c, comp (assocInv a b c) (assocHom a b c) = id _
  assoc_nat : ∀ {a a' b b' c c'}
    (f : Hom a a') (g : Hom b b') (h : Hom c c'),
    comp (tensorHom (tensorHom f g) h) (assocHom a' b' c') =
      comp (assocHom a b c) (tensorHom f (tensorHom g h))
  leftUnitorHom : ∀ a, Hom (tensorObj unitObj a) a
  leftUnitorInv : ∀ a, Hom a (tensorObj unitObj a)
  leftUnitor_hom_inv : ∀ a, comp (leftUnitorHom a) (leftUnitorInv a) = id _
  leftUnitor_inv_hom : ∀ a, comp (leftUnitorInv a) (leftUnitorHom a) = id _
  leftUnitor_nat : ∀ {a a'} (f : Hom a a'),
    comp (tensorHom (id unitObj) f) (leftUnitorHom a') = comp (leftUnitorHom a) f
  rightUnitorHom : ∀ a, Hom (tensorObj a unitObj) a
  rightUnitorInv : ∀ a, Hom a (tensorObj a unitObj)
  rightUnitor_hom_inv : ∀ a, comp (rightUnitorHom a) (rightUnitorInv a) = id _
  rightUnitor_inv_hom : ∀ a, comp (rightUnitorInv a) (rightUnitorHom a) = id _
  rightUnitor_nat : ∀ {a a'} (f : Hom a a'),
    comp (tensorHom f (id unitObj)) (rightUnitorHom a') = comp (rightUnitorHom a) f

/-- The opposite monoidal category `C^op`. -/
def MonoidalCat.op (C : MonoidalCat) : MonoidalCat where
  toSmallCat := C.toSmallCat.op
  tensorObj := C.tensorObj
  tensorHom f g := C.tensorHom f g
  tensor_id := C.tensor_id
  tensor_comp f f' g g' := C.tensor_comp f' f g' g
  unitObj := C.unitObj
  assocHom := C.assocInv
  assocInv := C.assocHom
  assoc_hom_inv := C.assoc_hom_inv
  assoc_inv_hom := C.assoc_inv_hom
  assoc_nat := fun {a a' b b' c c'} f g h =>
    have aux : ∀ {x x' y y' z z' : C.Obj}
        (fx : C.Hom x x') (gy : C.Hom y y') (hz : C.Hom z z'),
        C.comp (C.assocInv x y z) (C.tensorHom (C.tensorHom fx gy) hz) =
          C.comp (C.tensorHom fx (C.tensorHom gy hz)) (C.assocInv x' y' z') := by
      intro x x' y y' z z' fx gy hz
      have h1 := C.assoc_nat fx gy hz
      calc
        C.comp (C.assocInv x y z) (C.tensorHom (C.tensorHom fx gy) hz)
            = C.comp (C.comp (C.assocInv x y z) (C.tensorHom (C.tensorHom fx gy) hz))
                (C.id _) := (C.comp_id _).symm
        _ = C.comp (C.comp (C.assocInv x y z) (C.tensorHom (C.tensorHom fx gy) hz))
              (C.comp (C.assocHom x' y' z') (C.assocInv x' y' z')) := by
              rw [C.assoc_hom_inv]
        _ = C.comp (C.assocInv x y z)
              (C.comp (C.comp (C.tensorHom (C.tensorHom fx gy) hz) (C.assocHom x' y' z'))
                (C.assocInv x' y' z')) := by
              rw [C.assoc, C.assoc]
        _ = C.comp (C.assocInv x y z)
              (C.comp (C.comp (C.assocHom x y z) (C.tensorHom fx (C.tensorHom gy hz)))
                (C.assocInv x' y' z')) := by
              rw [h1]
        _ = C.comp (C.comp (C.assocInv x y z) (C.assocHom x y z))
              (C.comp (C.tensorHom fx (C.tensorHom gy hz)) (C.assocInv x' y' z')) := by
              rw [← C.assoc, ← C.assoc, C.assoc]
        _ = C.comp (C.tensorHom fx (C.tensorHom gy hz)) (C.assocInv x' y' z') := by
              rw [C.assoc_inv_hom, C.id_comp]
    aux f g h
  leftUnitorHom := C.leftUnitorInv
  leftUnitorInv := C.leftUnitorHom
  leftUnitor_hom_inv := C.leftUnitor_hom_inv
  leftUnitor_inv_hom := C.leftUnitor_inv_hom
  leftUnitor_nat := fun {a a'} f =>
    have aux : ∀ {x x' : C.Obj} (fx : C.Hom x x'),
        C.comp (C.leftUnitorInv x) (C.tensorHom (C.id C.unitObj) fx) =
          C.comp fx (C.leftUnitorInv x') := by
      intro x x' fx
      have h1 := C.leftUnitor_nat fx
      calc
        C.comp (C.leftUnitorInv x) (C.tensorHom (C.id C.unitObj) fx)
            = C.comp (C.comp (C.leftUnitorInv x) (C.tensorHom (C.id C.unitObj) fx))
                (C.id _) := (C.comp_id _).symm
        _ = C.comp (C.comp (C.leftUnitorInv x) (C.tensorHom (C.id C.unitObj) fx))
              (C.comp (C.leftUnitorHom x') (C.leftUnitorInv x')) := by
              rw [C.leftUnitor_hom_inv]
        _ = C.comp (C.leftUnitorInv x)
              (C.comp (C.comp (C.tensorHom (C.id C.unitObj) fx) (C.leftUnitorHom x'))
                (C.leftUnitorInv x')) := by
              rw [C.assoc, C.assoc]
        _ = C.comp (C.leftUnitorInv x)
              (C.comp (C.comp (C.leftUnitorHom x) fx) (C.leftUnitorInv x')) := by
              rw [h1]
        _ = C.comp (C.comp (C.leftUnitorInv x) (C.leftUnitorHom x))
              (C.comp fx (C.leftUnitorInv x')) := by
              rw [← C.assoc, ← C.assoc, C.assoc]
        _ = C.comp fx (C.leftUnitorInv x') := by
              rw [C.leftUnitor_inv_hom, C.id_comp]
    aux f
  rightUnitorHom := C.rightUnitorInv
  rightUnitorInv := C.rightUnitorHom
  rightUnitor_hom_inv := C.rightUnitor_hom_inv
  rightUnitor_inv_hom := C.rightUnitor_inv_hom
  rightUnitor_nat := fun {a a'} f =>
    have aux : ∀ {x x' : C.Obj} (fx : C.Hom x x'),
        C.comp (C.rightUnitorInv x) (C.tensorHom fx (C.id C.unitObj)) =
          C.comp fx (C.rightUnitorInv x') := by
      intro x x' fx
      have h1 := C.rightUnitor_nat fx
      calc
        C.comp (C.rightUnitorInv x) (C.tensorHom fx (C.id C.unitObj))
            = C.comp (C.comp (C.rightUnitorInv x) (C.tensorHom fx (C.id C.unitObj)))
                (C.id _) := (C.comp_id _).symm
        _ = C.comp (C.comp (C.rightUnitorInv x) (C.tensorHom fx (C.id C.unitObj)))
              (C.comp (C.rightUnitorHom x') (C.rightUnitorInv x')) := by
              rw [C.rightUnitor_hom_inv]
        _ = C.comp (C.rightUnitorInv x)
              (C.comp (C.comp (C.tensorHom fx (C.id C.unitObj)) (C.rightUnitorHom x'))
                (C.rightUnitorInv x')) := by
              rw [C.assoc, C.assoc]
        _ = C.comp (C.rightUnitorInv x)
              (C.comp (C.comp (C.rightUnitorHom x) fx) (C.rightUnitorInv x')) := by
              rw [h1]
        _ = C.comp (C.comp (C.rightUnitorInv x) (C.rightUnitorHom x))
              (C.comp fx (C.rightUnitorInv x')) := by
              rw [← C.assoc, ← C.assoc, C.assoc]
        _ = C.comp fx (C.rightUnitorInv x') := by
              rw [C.rightUnitor_inv_hom, C.id_comp]
    aux f

/-- A functor between small categories. -/
structure CatFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {a b}, C.Hom a b → D.Hom (obj a) (obj b)
  map_id : ∀ a, map (C.id a) = D.id (obj a)
  map_comp : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c),
    map (C.comp f g) = D.comp (map f) (map g)

/-- The opposite functor `F^op : C^op → D^op`. -/
def CatFunctor.op {C D : SmallCat} (F : CatFunctor C D) :
    CatFunctor C.op D.op where
  obj := F.obj
  map f := F.map f
  map_id := F.map_id
  map_comp f g := F.map_comp g f

/-- A lax monoidal structure on a functor `F : C → D`. -/
structure LaxMonoidal {C D : MonoidalCat}
    (F : CatFunctor C.toSmallCat D.toSmallCat) where
  mul : ∀ a b, D.Hom (D.tensorObj (F.obj a) (F.obj b)) (F.obj (C.tensorObj a b))
  mul_nat : ∀ {a a' b b'} (f : C.Hom a a') (g : C.Hom b b'),
    D.comp (D.tensorHom (F.map f) (F.map g)) (mul a' b') =
      D.comp (mul a b) (F.map (C.tensorHom f g))
  one : D.Hom D.unitObj (F.obj C.unitObj)
  assoc : ∀ a b c,
    D.comp (D.tensorHom (mul a b) (D.id (F.obj c)))
      (D.comp (mul (C.tensorObj a b) c) (F.map (C.assocHom a b c))) =
    D.comp (D.assocHom (F.obj a) (F.obj b) (F.obj c))
      (D.comp (D.tensorHom (D.id (F.obj a)) (mul b c)) (mul a (C.tensorObj b c)))
  left_unit : ∀ a,
    D.comp (D.tensorHom one (D.id (F.obj a)))
      (D.comp (mul C.unitObj a) (F.map (C.leftUnitorHom a))) =
    D.leftUnitorHom (F.obj a)
  right_unit : ∀ a,
    D.comp (D.tensorHom (D.id (F.obj a)) one)
      (D.comp (mul a C.unitObj) (F.map (C.rightUnitorHom a))) =
    D.rightUnitorHom (F.obj a)

/-- An oplax monoidal structure on a functor `F : C → D`. -/
structure OplaxMonoidal {C D : MonoidalCat}
    (F : CatFunctor C.toSmallCat D.toSmallCat) where
  comul : ∀ a b, D.Hom (F.obj (C.tensorObj a b)) (D.tensorObj (F.obj a) (F.obj b))
  comul_nat : ∀ {a a' b b'} (f : C.Hom a a') (g : C.Hom b b'),
    D.comp (F.map (C.tensorHom f g)) (comul a' b') =
      D.comp (comul a b) (D.tensorHom (F.map f) (F.map g))
  counit : D.Hom (F.obj C.unitObj) D.unitObj
  coassoc : ∀ a b c,
    D.comp (F.map (C.assocInv a b c))
      (D.comp (comul (C.tensorObj a b) c) (D.tensorHom (comul a b) (D.id (F.obj c)))) =
    D.comp (comul a (C.tensorObj b c))
      (D.comp (D.tensorHom (D.id (F.obj a)) (comul b c))
        (D.assocInv (F.obj a) (F.obj b) (F.obj c)))
  left_counit : ∀ a,
    D.comp (F.map (C.leftUnitorInv a))
      (D.comp (comul C.unitObj a) (D.tensorHom counit (D.id (F.obj a)))) =
    D.leftUnitorInv (F.obj a)
  right_counit : ∀ a,
    D.comp (F.map (C.rightUnitorInv a))
      (D.comp (comul a C.unitObj) (D.tensorHom (D.id (F.obj a)) counit)) =
    D.rightUnitorInv (F.obj a)

/-- A `Type`-valued functor on `C`. -/
structure SetFunctor (C : SmallCat) where
  obj : C.Obj → Type
  map : ∀ {a b}, C.Hom a b → obj a → obj b
  map_id : ∀ a (x : obj a), map (C.id a) x = x
  map_comp : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c) (x : obj a),
    map (C.comp f g) x = map g (map f x)

/-- A natural transformation between `Type`-valued functors. -/
structure SetNatTrans {C : SmallCat} (F G : SetFunctor C) where
  app : ∀ a, F.obj a → G.obj a
  naturality : ∀ {a b} (f : C.Hom a b) (x : F.obj a),
    app b (F.map f x) = G.map f (app a x)

/-- Elements of the end-based dual Day convolution `(coDay F G)(c) = ∫_{a,b} (c → a ⊗ b) → F a × G b`. -/
structure CoDayElem {C : MonoidalCat}
    (F G : SetFunctor C.toSmallCat) (c : C.Obj) where
  val : ∀ a b, C.Hom c (C.tensorObj a b) → F.obj a × G.obj b
  nat : ∀ {a a' b b'} (f : C.Hom a a') (g : C.Hom b b')
    (h : C.Hom c (C.tensorObj a b)),
    val a' b' (C.comp h (C.tensorHom f g)) =
      (F.map f (val a b h).1, G.map g (val a b h).2)

/-- The dual Day convolution functor `coDay F G : C → Type`. -/
def coDay {C : MonoidalCat} (F G : SetFunctor C.toSmallCat) :
    SetFunctor C.toSmallCat where
  obj := CoDayElem F G
  map h x :=
    { val := fun a b k => x.val a b (C.comp h k)
      nat := fun f g k => by
        rw [← C.assoc]
        exact x.nat f g (C.comp h k) }
  map_id _ _ := by
    cases ‹CoDayElem F G _›
    simp [C.id_comp]
  map_comp f g x := by
    cases x
    simp [C.assoc]

/-- Natural families `H(a ⊗ b) → F a × G b` representing maps into `coDay F G`. -/
structure OplaxBimap {C : MonoidalCat}
    (H F G : SetFunctor C.toSmallCat) where
  app : ∀ a b, H.obj (C.tensorObj a b) → F.obj a × G.obj b
  nat : ∀ {a a' b b'} (f : C.Hom a a') (g : C.Hom b b')
    (x : H.obj (C.tensorObj a b)),
    app a' b' (H.map (C.tensorHom f g) x) =
      (F.map f (app a b x).1, G.map g (app a b x).2)

/-- An oplax monoidal structure on a `Type`-valued functor `F : C → Type`. -/
structure SetOplaxMonoidal {C : MonoidalCat} (F : SetFunctor C.toSmallCat) where
  comul : ∀ a b, F.obj (C.tensorObj a b) → F.obj a × F.obj b
  comul_nat : ∀ {a a' b b'} (f : C.Hom a a') (g : C.Hom b b')
    (x : F.obj (C.tensorObj a b)),
    comul a' b' (F.map (C.tensorHom f g) x) =
      (F.map f (comul a b x).1, F.map g (comul a b x).2)
  counit : F.obj C.unitObj → PUnit
  coassoc : ∀ a b c (x : F.obj (C.tensorObj a (C.tensorObj b c))),
    let p := comul (C.tensorObj a b) c (F.map (C.assocInv a b c) x)
    let q := comul a b p.1
    let r := comul a (C.tensorObj b c) x
    let s := comul b c r.2
    (q.1, (q.2, p.2)) = (r.1, (s.1, s.2))
  left_counit : ∀ a (x : F.obj a),
    (comul C.unitObj a (F.map (C.leftUnitorInv a) x)).2 = x
  right_counit : ∀ a (x : F.obj a),
    (comul a C.unitObj (F.map (C.rightUnitorInv a) x)).1 = x

/-- A comonoid object in `([C, Type], coDay)` (equivalently, a monoid object in `([C, Type]^op, coDay^op)`). -/
structure CoDayComonoid {C : MonoidalCat} (F : SetFunctor C.toSmallCat) where
  comul : SetNatTrans F (coDay F F)
  counit : F.obj C.unitObj → PUnit
  coassoc : ∀ a b c (x : F.obj (C.tensorObj a (C.tensorObj b c))),
    let p := (comul.app _ x).val (C.tensorObj a b) c (C.assocInv a b c)
    let q := (comul.app _ p.1).val a b (C.id _)
    let r := (comul.app _ x).val a (C.tensorObj b c) (C.id _)
    let s := (comul.app _ r.2).val b c (C.id _)
    (q.1, (q.2, p.2)) = (r.1, (s.1, s.2))
  left_counit : ∀ a (x : F.obj a),
    ((comul.app a x).val C.unitObj a (C.leftUnitorInv a)).2 = x
  right_counit : ∀ a (x : F.obj a),
    ((comul.app a x).val a C.unitObj (C.rightUnitorInv a)).1 = x

/-- Main theorem for MO #351992:
1. Universal property of dual Day convolution `coDay`.
2. Comonoids in `([C, Type], coDay)` (monoids in `([C, Type]^op, coDay^op)`)
   correspond bijectively to oplax monoidal functors `C → Type`.
3. For arbitrary monoidal categories `C, D`, oplax monoidal functors `C → D`
   correspond bijectively to lax monoidal functors `C^op → D^op`. -/
theorem main :
    (∀ (C : MonoidalCat) (H F G : SetFunctor C.toSmallCat),
      Nonempty (SetNatTrans H (coDay F G) ≃ OplaxBimap H F G)) ∧
    (∀ (C : MonoidalCat) (F : SetFunctor C.toSmallCat),
      Nonempty (CoDayComonoid F ≃ SetOplaxMonoidal F)) ∧
    (∀ (C D : MonoidalCat) (F : CatFunctor C.toSmallCat D.toSmallCat),
      Nonempty (OplaxMonoidal F ≃ LaxMonoidal (C := C.op) (D := D.op) F.op)) := by
  sorry

end OMA.S_mo_351992
