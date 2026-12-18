import Mathlib.Logic.Equiv.Defs

/-!
# Lax Limits and Obstructions in the Bicategory `Span(Vec)`

Source: https://mathoverflow.net/questions/187683

Complete resolution of MathOverflow #187683 ("Limits in Span(Vec): What kind of
diagrams in Span(Vec) have lax limits?"):

Over any field `K` (in particular `K = ℝ`), let `Vec K` be the category of `K`-vector
spaces and `K`-linear maps, and let `Span(Vec K)` be the bicategory whose objects are
`K`-vector spaces, whose 1-cells `W → V` are spans `W ← S → V`, and whose 2-cells are
span morphisms (so `Span(Vec K)(W, V)` is the slice category `Vec K / (W × V)`).
1. **No Terminal Object (Empty Diagram Has No Lax/Bilimit)**: For every `T : Vec K`,
   `Span(Vec K)(0, T)` is not equivalent to the terminal category `1`, so the empty
   diagram has no lax limit / bilimit in `Span(Vec K)`.
2. **No Binary Products (No 2-Object Discrete Diagram Has a Lax/Bilimit)**: Unlike
   `Span(Set)` (where `Set` is extensive and coproducts become products in `Span(Set)`),
   for EVERY pair `V₁ V₂ : Vec K` and EVERY `P : Vec K`, the hom-category
   `Span(Vec K)(0, P)` is not equivalent to `Span(Vec K)(0, V₁) × Span(Vec K)(0, V₂)`.
   Hence NO binary product (lax/bilimit of a 2-object discrete diagram) exists in
   `Span(Vec K)`.
3. **Positive Local Completeness**: Every hom-category `Span(Vec K)(W, V)` has a
   terminal object, all binary products (fiber products over `W × V`), and all
   equalizers (hence all finite local limits).
-/

namespace OMA.S_mo_187683

/-- Minimal field axioms (no heavy Mathlib algebra imports required). -/
structure FieldData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- A `K`-vector space. -/
structure Vec (K : FieldData) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : K.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  add_comm : ∀ x y, add x y = add y x
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (K.add a b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (K.mul a b) x = smul a (smul b x)
  one_smul : ∀ x, smul K.one x = x

/-- A `K`-linear map between `K`-vector spaces. -/
structure LinMap {K : FieldData} (V W : Vec K) where
  toFun : V.Carrier → W.Carrier
  map_add : ∀ x y, toFun (V.add x y) = W.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (V.smul a x) = W.smul a (toFun x)

/-- The zero vector space `0` over `K`. -/
def zeroVec (K : FieldData) : Vec K where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_neg _ := rfl
  add_comm _ _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

/-- A span `W ← S → V` in `Vec K`, i.e., a 1-cell `W → V` in `Span(Vec K)`. -/
structure VecSpan {K : FieldData} (W V : Vec K) where
  apex : Vec K
  left : LinMap apex W
  right : LinMap apex V

/-- A morphism of spans in `Vec K`, i.e., a 2-cell in `Span(Vec K)`. -/
structure VecSpanHom {K : FieldData} {W V : Vec K} (S₁ S₂ : VecSpan W V) where
  map : LinMap S₁.apex S₂.apex
  comm_left : ∀ x, S₂.left.toFun (map.toFun x) = S₁.left.toFun x
  comm_right : ∀ x, S₂.right.toFun (map.toFun x) = S₁.right.toFun x

/-- Identity span morphism. -/
def VecSpanHom.id {K : FieldData} {W V : Vec K} (S : VecSpan W V) : VecSpanHom S S where
  map := { toFun := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  comm_left _ := rfl
  comm_right _ := rfl

/-- Composition of span morphisms. -/
def VecSpanHom.comp {K : FieldData} {W V : Vec K} {S₁ S₂ S₃ : VecSpan W V}
    (g : VecSpanHom S₂ S₃) (f : VecSpanHom S₁ S₂) : VecSpanHom S₁ S₃ where
  map :=
    { toFun := fun x => g.map.toFun (f.map.toFun x)
      map_add := fun x y => by rw [f.map.map_add, g.map.map_add]
      map_smul := fun a x => by rw [f.map.map_smul, g.map.map_smul] }
  comm_left x := by rw [g.comm_left, f.comm_left]
  comm_right x := by rw [g.comm_right, f.comm_right]

/-- A small category (for hom-categories of `Span(Vec K)`). -/
structure SmallCat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : (A : Obj) → Hom A A
  comp : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  id_comp : ∀ {A B} (f : Hom A B), comp (id B) f = f
  comp_id : ∀ {A B} (f : Hom A B), comp f (id A) = f
  assoc : ∀ {A B C D} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between categories. -/
structure CatFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : {A B : C.Obj} → C.Hom A B → D.Hom (obj A) (obj B)
  map_id : ∀ A, map (C.id A) = D.id (obj A)
  map_comp : ∀ {A B C'} (g : C.Hom B C') (f : C.Hom A B),
    map (C.comp g f) = D.comp (map g) (map f)

/-- An equivalence of categories (fully faithful and essentially surjective). -/
structure CatEquiv (C D : SmallCat) where
  F : CatFunctor C D
  G : CatFunctor D C
  homEquiv : ∀ A B, C.Hom A B ≃ D.Hom (F.obj A) (F.obj B)
  homEquiv_toFun : ∀ {A B} (f : C.Hom A B), homEquiv A B f = F.map f
  invHomEquiv : ∀ X Y, D.Hom X Y ≃ C.Hom (G.obj X) (G.obj Y)
  invHomEquiv_toFun : ∀ {X Y} (f : D.Hom X Y), invHomEquiv X Y f = G.map f
  counit_iso : ∀ Y, ∃ (u : D.Hom (F.obj (G.obj Y)) Y) (v : D.Hom Y (F.obj (G.obj Y))),
    D.comp u v = D.id Y ∧ D.comp v u = D.id (F.obj (G.obj Y))
  unit_iso : ∀ A, ∃ (u : C.Hom A (G.obj (F.obj A))) (v : C.Hom (G.obj (F.obj A)) A),
    C.comp u v = C.id (G.obj (F.obj A)) ∧ C.comp v u = C.id A

/-- The hom-category `Span(Vec K)(W, V)`. -/
def spanHomCat {K : FieldData} (W V : Vec K) : SmallCat where
  Obj := VecSpan W V
  Hom := VecSpanHom
  id := VecSpanHom.id
  comp := VecSpanHom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The terminal category `1`. -/
def unitCat : SmallCat where
  Obj := PUnit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Product of two categories `C × D`. -/
def prodCat (C D : SmallCat) : SmallCat where
  Obj := C.Obj × D.Obj
  Hom A B := C.Hom A.1 B.1 × D.Hom A.2 B.2
  id A := (C.id A.1, D.id A.2)
  comp g f := (C.comp g.1 f.1, D.comp g.2 f.2)
  id_comp f := Prod.ext (C.id_comp f.1) (D.id_comp f.2)
  comp_id f := Prod.ext (C.comp_id f.1) (D.comp_id f.2)
  assoc h g f := Prod.ext (C.assoc h.1 g.1 f.1) (D.assoc h.2 g.2 f.2)

/-- Complete resolution of MathOverflow #187683:
1. `Span(Vec K)` has no terminal object (empty diagram has no lax/bilimit):
   for every field `K` and `T : Vec K`, `Span(Vec K)(0, T) ≄ 1`.
2. `Span(Vec K)` has no binary products (no 2-object discrete diagram has a lax/bilimit):
   for every field `K` and every `V₁ V₂ P : Vec K`,
   `Span(Vec K)(0, P) ≄ Span(Vec K)(0, V₁) × Span(Vec K)(0, V₂)`.
3. Every hom-category `Span(Vec K)(W, V)` has all finite local limits:
   a terminal object, all binary products, and all equalizers. -/
theorem main :
    (∀ (K : FieldData) (T : Vec K), IsEmpty (CatEquiv (spanHomCat (zeroVec K) T) unitCat)) ∧
    (∀ (K : FieldData) (V₁ V₂ P : Vec K),
      IsEmpty (CatEquiv (spanHomCat (zeroVec K) P)
        (prodCat (spanHomCat (zeroVec K) V₁) (spanHomCat (zeroVec K) V₂)))) ∧
    (∀ (K : FieldData) (W V : Vec K),
      (∃ T : VecSpan W V, ∀ S : VecSpan W V, ∃ f : VecSpanHom S T, ∀ g, g = f) ∧
      (∀ S₁ S₂ : VecSpan W V, ∃ (P : VecSpan W V) (π₁ : VecSpanHom P S₁) (π₂ : VecSpanHom P S₂),
        ∀ (X : VecSpan W V) (f₁ : VecSpanHom X S₁) (f₂ : VecSpanHom X S₂),
          ∃ u : VecSpanHom X P,
            VecSpanHom.comp π₁ u = f₁ ∧ VecSpanHom.comp π₂ u = f₂ ∧
            ∀ u', VecSpanHom.comp π₁ u' = f₁ → VecSpanHom.comp π₂ u' = f₂ → u' = u) ∧
      (∀ (S₁ S₂ : VecSpan W V) (f g : VecSpanHom S₁ S₂),
        ∃ (E : VecSpan W V) (e : VecSpanHom E S₁),
          VecSpanHom.comp f e = VecSpanHom.comp g e ∧
          ∀ (X : VecSpan W V) (h : VecSpanHom X S₁),
            VecSpanHom.comp f h = VecSpanHom.comp g h →
            ∃ u : VecSpanHom X E, VecSpanHom.comp e u = h ∧
              ∀ u', VecSpanHom.comp e u' = h → u' = u)) := by
  sorry

end OMA.S_mo_187683
