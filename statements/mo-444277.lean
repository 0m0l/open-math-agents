import Mathlib

/-!
# A cofibrancy obstruction for the reparametrization categories

Source: https://mathoverflow.net/questions/444277

The question explicitly asks whether the reparametrization categories G and M
can be cofibrant replacements of the terminal category. For any model
structure in which the strict enriched functor below is a trivial fibration,
neither can be cofibrant. In particular this applies when trivial fibrations
are the strict functors whose underlying enriched functors are Dwyer–Kan
trivial fibrations. The question of model structure existence is separate.

The test functor sends a nonempty word of positive real lengths to its total
length. Its source and target are the enriched categories with one-point hom
spaces on the respective object semigroups. It is surjective on objects
and a homeomorphism on each hom space. This implies the Dwyer–Kan trivial
fibration conditions: each hom map is a trivial fibration, and object
surjectivity supplies the object condition.

Each of G and M maps to the target by the identity on positive lengths and
the unique map on each hom space. In a strict diagonal lift, the image of
each positive length would be a word whose number of letters is a positive
integer. Repeatedly halving that length forces this integer to exceed every
natural number. The proof therefore rules out the diagonal already on
objects.

The test categories have one-point (hence Delta-generated) hom spaces. The
hom maps into them are continuous in Delta-generated spaces or in ordinary
spaces. The object obstruction only uses the underlying strict tensor, so
it applies to G and M with their original Delta-generated enrichment.
Equivalently, one can equip the underlying hom sets of either category with
indiscrete topologies when applying the Lean theorem: all tensor and
composition maps are then continuous, the square keeps the same object
maps, and a diagonal for the original square would also give a diagonal
after this change of topology.
-/

namespace OMA.S_mo_444277

noncomputable section

def PositiveLength := { x : ℝ // 0 < x }

instance : Semigroup PositiveLength where
  mul a b := ⟨a.val + b.val, add_pos a.property b.property⟩
  mul_assoc a b c := Subtype.ext (add_assoc a.val b.val c.val)

structure SemiMonoidalTopCat : Type 1 where
  Obj : Type
  mulObj : Obj → Obj → Obj
  hom : Obj → Obj → TopCat
  id : (a : Obj) → hom a a
  comp : {a b c : Obj} → hom a b → hom b c → hom a c
  tensor : {a b c d : Obj} → hom a b → hom c d → hom (mulObj a c) (mulObj b d)
  continuous_comp (a b c : Obj) : Continuous (fun z : hom a b × hom b c => comp z.1 z.2)
  continuous_tensor (a b c d : Obj) :
    Continuous (fun z : hom a b × hom c d => tensor z.1 z.2)
  id_comp {a b : Obj} (f : hom a b) : comp (id a) f = f
  comp_id {a b : Obj} (f : hom a b) : comp f (id b) = f
  comp_assoc {a b c d : Obj} (f : hom a b) (g : hom b c) (h : hom c d) :
    comp (comp f g) h = comp f (comp g h)
  tensor_obj_assoc (a b c : Obj) : mulObj (mulObj a b) c = mulObj a (mulObj b c)
  tensor_assoc {a b c d e f : Obj} (u : hom a b) (v : hom c d) (w : hom e f) :
    HEq (tensor (tensor u v) w) (tensor u (tensor v w))
  tensor_id (a b : Obj) : tensor (id a) (id b) = id (mulObj a b)
  tensor_comp {a b c d e f : Obj} (u : hom a b) (v : hom b c) (w : hom d e) (z : hom e f) :
    tensor (comp u v) (comp w z) = comp (tensor u w) (tensor v z)

structure StrictFunctor (C D : SemiMonoidalTopCat) where
  obj : C.Obj → D.Obj
  map : {a b : C.Obj} → C.hom a b → D.hom (obj a) (obj b)
  continuous_map (a b : C.Obj) : Continuous (fun f : C.hom a b => map f)
  map_id (a : C.Obj) : map (C.id a) = D.id (obj a)
  map_comp {a b c : C.Obj} (f : C.hom a b) (g : C.hom b c) :
    map (C.comp f g) = D.comp (map f) (map g)
  map_mulObj (a b : C.Obj) : obj (C.mulObj a b) = D.mulObj (obj a) (obj b)
  map_tensor {a b c d : C.Obj} (u : C.hom a b) (v : C.hom c d) :
    HEq (map (C.tensor u v)) (D.tensor (map u) (map v))

def chaotic (S : Type) [Semigroup S] : SemiMonoidalTopCat where
  Obj := S
  mulObj := (· * ·)
  hom _ _ := TopCat.of PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  tensor _ _ := PUnit.unit
  continuous_comp _ _ _ := continuous_const
  continuous_tensor _ _ _ _ := continuous_const
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  comp_assoc _ _ _ := rfl
  tensor_obj_assoc := mul_assoc
  tensor_assoc _ _ _ := HEq.rfl
  tensor_id _ _ := rfl
  tensor_comp _ _ _ _ := rfl

def toChaotic {C : SemiMonoidalTopCat} {S : Type} [Semigroup S] (f : C.Obj → S)
    (hf : ∀ x y, f (C.mulObj x y) = f x * f y) : StrictFunctor C (chaotic S) where
  obj := f
  map _ := PUnit.unit
  continuous_map _ _ := continuous_const
  map_id _ := rfl
  map_comp _ _ := rfl
  map_mulObj := hf
  map_tensor _ _ := HEq.rfl

def totalLength : FreeSemigroup PositiveLength →ₙ* PositiveLength :=
  FreeSemigroup.lift id

def lengthFunctor :
    StrictFunctor (chaotic (FreeSemigroup PositiveLength)) (chaotic PositiveLength) :=
  toChaotic totalLength totalLength.map_mul

def ObjectSurjectiveHomwiseHomeomorphism {C D : SemiMonoidalTopCat}
    (f : StrictFunctor C D) : Prop :=
  Function.Surjective f.obj ∧
    ∀ a b : C.Obj, ∃ h : C.hom a b ≃ₜ D.hom (f.obj a) (f.obj b),
      ∀ u : C.hom a b, h u = f.map u

theorem main :
    ObjectSurjectiveHomwiseHomeomorphism lengthFunctor ∧
    ∀ (C : SemiMonoidalTopCat) (e : C.Obj ≃ PositiveLength),
      ∀ (he : ∀ x y, e (C.mulObj x y) = e x * e y),
        ¬ ∃ lift : StrictFunctor C (chaotic (FreeSemigroup PositiveLength)),
          ∀ x, lengthFunctor.obj (lift.obj x) = (toChaotic e he).obj x := by
  sorry

end

end OMA.S_mo_444277
