import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_362771

/-- A small category. -/
structure Cat : Type 1 where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Transport a morphism along equalities of source and target objects. -/
def homCast {C : Cat} {X X' Y Y' : C.Obj} (hX : X = X') (hY : Y = Y')
    (f : C.Hom X Y) : C.Hom X' Y' :=
  hX ▸ hY ▸ f

/-- An isomorphism in a category `C`. -/
structure CatIso (C : Cat) (X Y : C.Obj) : Type where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id Y
  inv_hom : C.comp inv hom = C.id X

/-- A functor between small categories. -/
structure CatFunctor (C D : Cat) : Type where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- A natural isomorphism between two functors. -/
structure NatIso {C D : Cat} (F G : CatFunctor C D) : Type where
  app : ∀ X : C.Obj, CatIso D (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (app Y).hom (F.map f) = D.comp (G.map f) (app X).hom

/-- Identity functor. -/
def CatFunctor.id (C : Cat) : CatFunctor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors. -/
def CatFunctor.comp {C D E : Cat} (G : CatFunctor D E) (F : CatFunctor C D) : CatFunctor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- An equivalence of categories. -/
structure CatEquiv (C D : Cat) : Type where
  toFun : CatFunctor C D
  invFun : CatFunctor D C
  unitIso : NatIso (CatFunctor.id C) (CatFunctor.comp invFun toFun)
  counitIso : NatIso (CatFunctor.comp toFun invFun) (CatFunctor.id D)

/-- A cartesian closed category: a category equipped with a terminal object, binary products,
and exponentials (internal homs). -/
structure CCC : Type 1 where
  toCat : Cat
  terminal : toCat.Obj
  termMap : ∀ X : toCat.Obj, toCat.Hom X terminal
  term_uniq : ∀ {X : toCat.Obj} (f g : toCat.Hom X terminal), f = g
  prod : toCat.Obj → toCat.Obj → toCat.Obj
  fst : ∀ {X Y : toCat.Obj}, toCat.Hom (prod X Y) X
  snd : ∀ {X Y : toCat.Obj}, toCat.Hom (prod X Y) Y
  pair : ∀ {W X Y : toCat.Obj}, toCat.Hom W X → toCat.Hom W Y → toCat.Hom W (prod X Y)
  fst_pair : ∀ {W X Y : toCat.Obj} (f : toCat.Hom W X) (g : toCat.Hom W Y),
    toCat.comp fst (pair f g) = f
  snd_pair : ∀ {W X Y : toCat.Obj} (f : toCat.Hom W X) (g : toCat.Hom W Y),
    toCat.comp snd (pair f g) = g
  pair_uniq : ∀ {W X Y : toCat.Obj} (h : toCat.Hom W (prod X Y)),
    pair (toCat.comp fst h) (toCat.comp snd h) = h
  exp : toCat.Obj → toCat.Obj → toCat.Obj
  eval : ∀ {X Y : toCat.Obj}, toCat.Hom (prod (exp X Y) X) Y
  curry : ∀ {W X Y : toCat.Obj}, toCat.Hom (prod W X) Y → toCat.Hom W (exp X Y)
  eval_curry : ∀ {W X Y : toCat.Obj} (f : toCat.Hom (prod W X) Y),
    toCat.comp eval (pair (toCat.comp (curry f) fst) snd) = f
  curry_uniq : ∀ {W X Y : toCat.Obj} (g : toCat.Hom W (exp X Y)),
    curry (toCat.comp eval (pair (toCat.comp g fst) snd)) = g

/-- Action of the binary product bifunctor on morphisms. -/
def CCC.prodMap (C : CCC) {X X' Y Y' : C.toCat.Obj}
    (f : C.toCat.Hom X X') (g : C.toCat.Hom Y Y') :
    C.toCat.Hom (C.prod X Y) (C.prod X' Y') :=
  C.pair (C.toCat.comp f C.fst) (C.toCat.comp g C.snd)

/-- Action of the internal hom (exponential) bifunctor on morphisms: contravariant in the first
argument and covariant in the second. -/
def CCC.expMap (C : CCC) {X X' Y Y' : C.toCat.Obj}
    (f : C.toCat.Hom X' X) (g : C.toCat.Hom Y Y') :
    C.toCat.Hom (C.exp X Y) (C.exp X' Y') :=
  C.curry (C.toCat.comp g (C.toCat.comp C.eval (C.prodMap (C.toCat.id (C.exp X Y)) f)))

/-- A strict cartesian closed category: a CCC in which the monoid axioms for `1` and `×` and all
four exponential strictness axioms `[1, X] = X`, `[X × Y, Z] = [X, [Y, Z]]`, `[X, 1] = 1`, and
`[X, Y × Z] = [X, Y] × [X, Z]` hold as strict equalities of functors (both on objects and on
morphisms). -/
structure StrictCCC : Type 1 where
  toCCC : CCC
  unit_left_obj : ∀ X : toCCC.toCat.Obj, toCCC.prod toCCC.terminal X = X
  unit_right_obj : ∀ X : toCCC.toCat.Obj, toCCC.prod X toCCC.terminal = X
  assoc_obj : ∀ X Y Z : toCCC.toCat.Obj,
    toCCC.prod (toCCC.prod X Y) Z = toCCC.prod X (toCCC.prod Y Z)
  exp_unit_left_obj : ∀ X : toCCC.toCat.Obj, toCCC.exp toCCC.terminal X = X
  exp_prod_left_obj : ∀ X Y Z : toCCC.toCat.Obj,
    toCCC.exp (toCCC.prod X Y) Z = toCCC.exp X (toCCC.exp Y Z)
  exp_unit_right_obj : ∀ X : toCCC.toCat.Obj, toCCC.exp X toCCC.terminal = toCCC.terminal
  exp_prod_right_obj : ∀ X Y Z : toCCC.toCat.Obj,
    toCCC.exp X (toCCC.prod Y Z) = toCCC.prod (toCCC.exp X Y) (toCCC.exp X Z)
  unit_left_map : ∀ {X X' : toCCC.toCat.Obj} (f : toCCC.toCat.Hom X X'),
    homCast (unit_left_obj X) (unit_left_obj X')
      (toCCC.prodMap (toCCC.toCat.id toCCC.terminal) f) = f
  unit_right_map : ∀ {X X' : toCCC.toCat.Obj} (f : toCCC.toCat.Hom X X'),
    homCast (unit_right_obj X) (unit_right_obj X')
      (toCCC.prodMap f (toCCC.toCat.id toCCC.terminal)) = f
  assoc_map : ∀ {X X' Y Y' Z Z' : toCCC.toCat.Obj}
      (f : toCCC.toCat.Hom X X') (g : toCCC.toCat.Hom Y Y') (h : toCCC.toCat.Hom Z Z'),
    homCast (assoc_obj X Y Z) (assoc_obj X' Y' Z')
      (toCCC.prodMap (toCCC.prodMap f g) h) =
    toCCC.prodMap f (toCCC.prodMap g h)
  exp_unit_left_map : ∀ {X X' : toCCC.toCat.Obj} (f : toCCC.toCat.Hom X X'),
    homCast (exp_unit_left_obj X) (exp_unit_left_obj X')
      (toCCC.expMap (toCCC.toCat.id toCCC.terminal) f) = f
  exp_prod_left_map : ∀ {X X' Y Y' Z Z' : toCCC.toCat.Obj}
      (f : toCCC.toCat.Hom X' X) (g : toCCC.toCat.Hom Y' Y) (h : toCCC.toCat.Hom Z Z'),
    homCast (exp_prod_left_obj X Y Z) (exp_prod_left_obj X' Y' Z')
      (toCCC.expMap (toCCC.prodMap f g) h) =
    toCCC.expMap f (toCCC.expMap g h)
  exp_unit_right_map : ∀ {X X' : toCCC.toCat.Obj} (f : toCCC.toCat.Hom X' X),
    homCast (exp_unit_right_obj X) (exp_unit_right_obj X')
      (toCCC.expMap f (toCCC.toCat.id toCCC.terminal)) =
    toCCC.toCat.id toCCC.terminal
  exp_prod_right_map : ∀ {X X' Y Y' Z Z' : toCCC.toCat.Obj}
      (f : toCCC.toCat.Hom X' X) (g : toCCC.toCat.Hom Y Y') (h : toCCC.toCat.Hom Z Z'),
    homCast (exp_prod_right_obj X Y Z) (exp_prod_right_obj X' Y' Z')
      (toCCC.expMap f (toCCC.prodMap g h)) =
    toCCC.prodMap (toCCC.expMap f g) (toCCC.expMap f h)

/-- An algebra for the universal algebra variety on `(1, ×, [,])` satisfying the monoid axioms
and the four exponential axioms. -/
structure CCCAlg : Type 1 where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  exp : carrier → carrier → carrier
  one_mul : ∀ x : carrier, mul one x = x
  mul_one : ∀ x : carrier, mul x one = x
  mul_assoc : ∀ x y z : carrier, mul (mul x y) z = mul x (mul y z)
  exp_one_left : ∀ x : carrier, exp one x = x
  exp_mul_left : ∀ x y z : carrier, exp (mul x y) z = exp x (exp y z)
  exp_one_right : ∀ x : carrier, exp x one = one
  exp_mul_right : ∀ x y z : carrier, exp x (mul y z) = mul (exp x y) (exp x z)

/-- A homomorphism of `CCCAlg` algebras. -/
structure CCCAlgHom (A B : CCCAlg) : Type where
  toFun : A.carrier → B.carrier
  map_one : toFun A.one = B.one
  map_mul : ∀ x y : A.carrier, toFun (A.mul x y) = B.mul (toFun x) (toFun y)
  map_exp : ∀ x y : A.carrier, toFun (A.exp x y) = B.exp (toFun x) (toFun y)

/-- The underlying `CCCAlg` on the objects of a `StrictCCC`. -/
def StrictCCC.toAlg (S : StrictCCC) : CCCAlg where
  carrier := S.toCCC.toCat.Obj
  one := S.toCCC.terminal
  mul := S.toCCC.prod
  exp := S.toCCC.exp
  one_mul := S.unit_left_obj
  mul_one := S.unit_right_obj
  mul_assoc := S.assoc_obj
  exp_one_left := S.exp_unit_left_obj
  exp_mul_left := S.exp_prod_left_obj
  exp_one_right := S.exp_unit_right_obj
  exp_mul_right := S.exp_prod_right_obj

/-- `A` is a free `CCCAlg` generated by `X` if there is an insertion `η : X → A.carrier` with
the universal property that every map `X → B.carrier` extends uniquely to a `CCCAlgHom A B`. -/
def IsFreeCCCAlg (X : Type) (A : CCCAlg) : Prop :=
  ∃ η : X → A.carrier,
    ∀ (B : CCCAlg) (f : X → B.carrier),
      ∃ φ : CCCAlgHom A B,
        (∀ x : X, φ.toFun (η x) = f x) ∧
        (∀ ψ : CCCAlgHom A B, (∀ x : X, ψ.toFun (η x) = f x) → ψ = φ)

/-- Every cartesian closed category `C` is equivalent to a strict cartesian closed category `S`
satisfying all monoid and exponential functor equalities strictly, whose object algebra is
moreover a free `CCCAlg` on `C.toCat.Obj`. Furthermore, nontrivial cartesian closed categories
with non-isomorphic objects exist. -/
theorem main :
    (∀ C : CCC,
      ∃ S : StrictCCC,
        Nonempty (CatEquiv S.toCCC.toCat C.toCat) ∧
        IsFreeCCCAlg C.toCat.Obj S.toAlg) ∧
    (∃ C : CCC, ∃ X Y : C.toCat.Obj, CatIso C.toCat X Y → False) := by
  sorry

end OMA.S_mo_362771
