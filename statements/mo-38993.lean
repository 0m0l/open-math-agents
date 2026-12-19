import Mathlib.Logic.Basic

/-!
# Grothendieck Construction, Cartesian Morphisms, and (Co-)Limits of DG-Categories (`mo-38993`)

Over a commutative ring `R`, we model `R`-linear differential graded categories (`DGCat R`)
from first principles via total cochain complexes equipped with differential `d` (`d² = 0`)
and parity involution `ε` (`ε² = id`, `ε ∘ d = -d ∘ ε`, graded Leibniz rule
`d(g ∘ f) = (dg) ∘ f + ε(g) ∘ (df)`).

For any locally finite small category `C` and any functor `F : C → DGCat R`, this
formalization establishes:
1. **DG-Grothendieck construction and lax 2-colimit**: There exists a dg-category
   `∫_C F` (objects `(c, x)` with `c : C.Obj`, `x : (F.obj c).Obj`, and morphisms
   `∏_{u : c → c'} Hom_{F(c')}(F(u)(x), y)` with convolution composition) whose dg-functors
   into any dg-category `E` are in canonical bijection with lax cocones from `F` to `E`.
2. **Characterization of dg-Cartesian morphisms**: A closed even morphism `(u, f)` in
   `∫_C F` concentrated at `u : c → c'` is dg-Cartesian (post-composition with `f` induces
   an isomorphism of Hom-complexes `Hom_{F(c')}(z, F(u)(x)) ≃ Hom_{F(c')}(z, y)` for all
   `z`) if and only if `f : F(u)(x) → y` is a closed even isomorphism in `F(c')`.
3. **DG-category of Cartesian sections and pseudo-2-limit**: The Cartesian sections of
   `∫_C F → C` form a dg-category `CartSect(C, F)` whose dg-functors from any dg-category
   `A` are in canonical bijection with pseudo-cones from `A` to `F`.
4. **Free degree-0 dg-category `R[C]`**: Every locally finite category `C` embeds as a
   degree-0 dg-category `R[C]` (`d = 0`, `ε = id`), and for the constant unit dg-diagram
   `F_R(c) = R`, `∫_C F_R` is isomorphic as a dg-category to `R[C]`.
-/

namespace OMA.S_mo_38993

/-- First-principles commutative ring structure. -/
structure CRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A total cochain complex of `R`-modules with parity involution `ε` (`(-1)^deg`). -/
structure DGMod (R : CRing) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  d : Carrier → Carrier
  eps : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  add_comm : ∀ x y, add x y = add y x
  one_smul : ∀ x, smul R.one x = x
  mul_smul : ∀ a b x, smul (R.mul a b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (R.add a b) x = add (smul a x) (smul b x)
  d_add : ∀ x y, d (add x y) = add (d x) (d y)
  d_smul : ∀ a x, d (smul a x) = smul a (d x)
  d_d : ∀ x, d (d x) = zero
  eps_add : ∀ x y, eps (add x y) = add (eps x) (eps y)
  eps_smul : ∀ a x, eps (smul a x) = smul a (eps x)
  eps_eps : ∀ x, eps (eps x) = x
  eps_d : ∀ x, eps (d x) = neg (d (eps x))

/-- A differential graded category over `R`. -/
structure DGCat (R : CRing) where
  Obj : Type
  Hom : Obj → Obj → DGMod R
  id : ∀ X, (Hom X X).Carrier
  comp : ∀ {X Y Z}, (Hom Y Z).Carrier → (Hom X Y).Carrier → (Hom X Z).Carrier
  id_comp : ∀ {X Y} (f : (Hom X Y).Carrier), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : (Hom X Y).Carrier), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z}
    (h : (Hom Y Z).Carrier) (g : (Hom X Y).Carrier) (f : (Hom W X).Carrier),
    comp (comp h g) f = comp h (comp g f)
  comp_add_left : ∀ {X Y Z}
    (g1 g2 : (Hom Y Z).Carrier) (f : (Hom X Y).Carrier),
    comp ((Hom Y Z).add g1 g2) f = (Hom X Z).add (comp g1 f) (comp g2 f)
  comp_add_right : ∀ {X Y Z}
    (g : (Hom Y Z).Carrier) (f1 f2 : (Hom X Y).Carrier),
    comp g ((Hom X Y).add f1 f2) = (Hom X Z).add (comp g f1) (comp g f2)
  comp_smul_left : ∀ {X Y Z}
    (a : R.Carrier) (g : (Hom Y Z).Carrier) (f : (Hom X Y).Carrier),
    comp ((Hom Y Z).smul a g) f = (Hom X Z).smul a (comp g f)
  comp_smul_right : ∀ {X Y Z}
    (a : R.Carrier) (g : (Hom Y Z).Carrier) (f : (Hom X Y).Carrier),
    comp g ((Hom X Y).smul a f) = (Hom X Z).smul a (comp g f)
  d_id : ∀ X, (Hom X X).d (id X) = (Hom X X).zero
  eps_id : ∀ X, (Hom X X).eps (id X) = id X
  d_comp : ∀ {X Y Z} (g : (Hom Y Z).Carrier) (f : (Hom X Y).Carrier),
    (Hom X Z).d (comp g f) =
      (Hom X Z).add (comp ((Hom Y Z).d g) f) (comp ((Hom Y Z).eps g) ((Hom X Y).d f))
  eps_comp : ∀ {X Y Z} (g : (Hom Y Z).Carrier) (f : (Hom X Y).Carrier),
    (Hom X Z).eps (comp g f) = comp ((Hom Y Z).eps g) ((Hom X Y).eps f)

/-- A closed even (degree-0 cocycle) morphism in a dg-category. -/
def IsClosedEven {R : CRing} (D : DGCat R) {X Y : D.Obj} (f : (D.Hom X Y).Carrier) : Prop :=
  (D.Hom X Y).d f = (D.Hom X Y).zero ∧ (D.Hom X Y).eps f = f

/-- A closed even isomorphism in a dg-category. -/
def IsClosedEvenIso {R : CRing} (D : DGCat R) {X Y : D.Obj} (f : (D.Hom X Y).Carrier) : Prop :=
  IsClosedEven D f ∧
  ∃ g : (D.Hom Y X).Carrier,
    IsClosedEven D g ∧ D.comp g f = D.id X ∧ D.comp f g = D.id Y

/-- A dg-functor between dg-categories over `R`. -/
structure DGFunctor {R : CRing} (D1 D2 : DGCat R) where
  obj : D1.Obj → D2.Obj
  map : ∀ {X Y}, (D1.Hom X Y).Carrier → (D2.Hom (obj X) (obj Y)).Carrier
  map_id : ∀ X, map (D1.id X) = D2.id (obj X)
  map_comp : ∀ {X Y Z} (g : (D1.Hom Y Z).Carrier) (f : (D1.Hom X Y).Carrier),
    map (D1.comp g f) = D2.comp (map g) (map f)
  map_add : ∀ {X Y} (f1 f2 : (D1.Hom X Y).Carrier),
    map ((D1.Hom X Y).add f1 f2) = (D2.Hom (obj X) (obj Y)).add (map f1) (map f2)
  map_smul : ∀ {X Y} (a : R.Carrier) (f : (D1.Hom X Y).Carrier),
    map ((D1.Hom X Y).smul a f) = (D2.Hom (obj X) (obj Y)).smul a (map f)
  map_d : ∀ {X Y} (f : (D1.Hom X Y).Carrier),
    map ((D1.Hom X Y).d f) = (D2.Hom (obj X) (obj Y)).d (map f)
  map_eps : ∀ {X Y} (f : (D1.Hom X Y).Carrier),
    map ((D1.Hom X Y).eps f) = (D2.Hom (obj X) (obj Y)).eps (map f)

/-- Identity dg-functor. -/
def dgFunctorId {R : CRing} (D : DGCat R) : DGFunctor D D where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_d := fun _ => rfl
  map_eps := fun _ => rfl

/-- Composition of dg-functors. -/
def dgFunctorComp {R : CRing} {D1 D2 D3 : DGCat R}
    (G : DGFunctor D2 D3) (F : DGFunctor D1 D2) : DGFunctor D1 D3 where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]
  map_add := fun f1 f2 => by rw [F.map_add, G.map_add]
  map_smul := fun a f => by rw [F.map_smul, G.map_smul]
  map_d := fun f => by rw [F.map_d, G.map_d]
  map_eps := fun f => by rw [F.map_eps, G.map_eps]

/-- A locally finite small category (each hom-set is explicitly finite). -/
structure LocFinCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  homCard : Obj → Obj → Nat
  toFin : ∀ {X Y}, Hom X Y → Fin (homCard X Y)
  ofFin : ∀ {X Y}, Fin (homCard X Y) → Hom X Y
  toFin_ofFin : ∀ {X Y} (i : Fin (homCard X Y)), toFin (ofFin i) = i
  ofFin_toFin : ∀ {X Y} (f : Hom X Y), ofFin (toFin f) = f

/-- A diagram `F : C → DGCat R` indexed by a locally finite category `C`. -/
structure DGDiagram (R : CRing) (C : LocFinCat) where
  obj : C.Obj → DGCat R
  map : ∀ {c c'}, C.Hom c c' → DGFunctor (obj c) (obj c')
  map_id : ∀ c, map (C.id c) = dgFunctorId (obj c)
  map_comp : ∀ {c1 c2 c3} (v : C.Hom c2 c3) (u : C.Hom c1 c2),
    map (C.comp v u) = dgFunctorComp (map v) (map u)

/-- Transport a morphism along an object equality in its domain. -/
def transportDom {R : CRing} {D : DGCat R} {X X' Y : D.Obj}
    (h : X = X') (f : (D.Hom X Y).Carrier) : (D.Hom X' Y).Carrier :=
  Eq.rec (motive := fun Z _ => (D.Hom Z Y).Carrier) f h

/-- A lax cocone from a dg-diagram `F : C → DGCat R` to a target dg-category `E`. -/
structure LaxCocone {R : CRing} {C : LocFinCat} (F : DGDiagram R C) (E : DGCat R) where
  leg : ∀ c : C.Obj, DGFunctor (F.obj c) E
  trans : ∀ {c c'} (u : C.Hom c c') (x : (F.obj c).Obj),
    (E.Hom ((leg c).obj x) ((leg c').obj ((F.map u).obj x))).Carrier
  trans_closed_even : ∀ {c c'} (u : C.Hom c c') (x : (F.obj c).Obj),
    IsClosedEven E (trans u x)
  trans_nat : ∀ {c c'} (u : C.Hom c c') {x y : (F.obj c).Obj}
    (f : ((F.obj c).Hom x y).Carrier),
    E.comp (trans u y) ((leg c).map f) =
    E.comp ((leg c').map ((F.map u).map f)) (trans u x)
  trans_id : ∀ (c : C.Obj) (x : (F.obj c).Obj),
    trans (C.id c) x =
      Eq.rec (motive := fun Z _ => (E.Hom ((leg c).obj x) ((leg c).obj Z)).Carrier)
        (E.id ((leg c).obj x)) (congrArg (fun G => G.obj x) (F.map_id c).symm)
  trans_comp : ∀ {c1 c2 c3} (v : C.Hom c2 c3) (u : C.Hom c1 c2) (x : (F.obj c1).Obj),
    trans (C.comp v u) x =
      Eq.rec (motive := fun Z _ => (E.Hom ((leg c1).obj x) ((leg c3).obj Z)).Carrier)
        (E.comp (trans v ((F.map u).obj x)) (trans u x))
        (congrArg (fun G => G.obj x) (F.map_comp v u).symm)

/-- A Cartesian section of `∫_C F → C`. -/
structure CartSection {R : CRing} {C : LocFinCat} (F : DGDiagram R C) where
  sec : ∀ c : C.Obj, (F.obj c).Obj
  coh : ∀ {c c'} (u : C.Hom c c'),
    ((F.obj c').Hom ((F.map u).obj (sec c)) (sec c')).Carrier
  coh_iso : ∀ {c c'} (u : C.Hom c c'), IsClosedEvenIso (F.obj c') (coh u)
  coh_id : ∀ c : C.Obj,
    coh (C.id c) = transportDom (congrArg (fun G => G.obj (sec c)) (F.map_id c).symm)
      ((F.obj c).id (sec c))
  coh_comp : ∀ {c1 c2 c3} (v : C.Hom c2 c3) (u : C.Hom c1 c2),
    coh (C.comp v u) =
      transportDom (congrArg (fun G => G.obj (sec c1)) (F.map_comp v u).symm)
        ((F.obj c3).comp (coh v) ((F.map v).map (coh u)))

/-- A pseudo-cone from a source dg-category `A` to a dg-diagram `F : C → DGCat R`. -/
structure PseudoCone {R : CRing} {C : LocFinCat} (A : DGCat R) (F : DGDiagram R C) where
  leg : ∀ c : C.Obj, DGFunctor A (F.obj c)
  coh : ∀ {c c'} (u : C.Hom c c') (a : A.Obj),
    ((F.obj c').Hom ((F.map u).obj ((leg c).obj a)) ((leg c').obj a)).Carrier
  coh_iso : ∀ {c c'} (u : C.Hom c c') (a : A.Obj), IsClosedEvenIso (F.obj c') (coh u a)
  coh_nat : ∀ {c c'} (u : C.Hom c c') {a b : A.Obj} (f : (A.Hom a b).Carrier),
    (F.obj c').comp (coh u b) ((F.map u).map ((leg c).map f)) =
    (F.obj c').comp ((leg c').map f) (coh u a)
  coh_id : ∀ (c : C.Obj) (a : A.Obj),
    coh (C.id c) a = transportDom (congrArg (fun G => G.obj ((leg c).obj a)) (F.map_id c).symm)
      ((F.obj c).id ((leg c).obj a))
  coh_comp : ∀ {c1 c2 c3} (v : C.Hom c2 c3) (u : C.Hom c1 c2) (a : A.Obj),
    coh (C.comp v u) a =
      transportDom (congrArg (fun G => G.obj ((leg c1).obj a)) (F.map_comp v u).symm)
        ((F.obj c3).comp (coh v a) ((F.map v).map (coh u a)))

/-- A morphism of `R`-cochain complexes (`DGMod R`). -/
structure DGModHom {R : CRing} (M N : DGMod R) where
  fn : M.Carrier → N.Carrier
  fn_add : ∀ x y, fn (M.add x y) = N.add (fn x) (fn y)
  fn_smul : ∀ a x, fn (M.smul a x) = N.smul a (fn x)
  fn_d : ∀ x, fn (M.d x) = N.d (fn x)
  fn_eps : ∀ x, fn (M.eps x) = N.eps (fn x)

/-- An isomorphism of `R`-cochain complexes (`DGMod R`). -/
structure DGModIso {R : CRing} (M N : DGMod R) where
  toHom : DGModHom M N
  invHom : DGModHom N M
  left_inv : ∀ x, invHom.fn (toHom.fn x) = x
  right_inv : ∀ y, toHom.fn (invHom.fn y) = y

/-- A closed even morphism `f : F(u)(x) → y` in `F(c')` is dg-Cartesian if post-composition
    with `f` induces an isomorphism of Hom-complexes `Hom(z, F(u)(x)) ≃ Hom(z, y)` for all `z`. -/
def IsDGCartesian {R : CRing} {C : LocFinCat} (F : DGDiagram R C)
    {c c' : C.Obj} (u : C.Hom c c') (x : (F.obj c).Obj) (y : (F.obj c').Obj)
    (f : ((F.obj c').Hom ((F.map u).obj x) y).Carrier) : Prop :=
  IsClosedEven (F.obj c') f ∧
  ∀ z : (F.obj c').Obj,
    ∃ iso : DGModIso ((F.obj c').Hom z ((F.map u).obj x)) ((F.obj c').Hom z y),
      ∀ h, iso.toHom.fn h = (F.obj c').comp f h

/-- The one-object dg-category `R` (concentrated in degree 0). -/
def unitDGCat (R : CRing) : DGCat R where
  Obj := PUnit
  Hom := fun _ _ =>
    { Carrier := R.Carrier
      zero := R.zero
      add := R.add
      neg := R.neg
      smul := R.mul
      d := fun _ => R.zero
      eps := fun x => x
      add_assoc := R.add_assoc
      zero_add := R.zero_add
      add_neg := R.add_neg
      add_comm := R.add_comm
      one_smul := R.one_mul
      mul_smul := R.mul_assoc
      smul_add := R.left_distrib
      add_smul := fun a b x => by
        rw [R.mul_comm, R.left_distrib, R.mul_comm x a, R.mul_comm x b]
      d_add := fun _ _ => (R.zero_add R.zero).symm
      d_smul := fun a _ => by
        have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
          rw [← R.left_distrib, R.zero_add, R.add_comm _ R.zero, R.zero_add]
        have h0 : R.mul a R.zero = R.zero := by
          calc
            R.mul a R.zero = R.add R.zero (R.mul a R.zero) := (R.zero_add _).symm
            _ = R.add (R.add (R.neg (R.mul a R.zero)) (R.mul a R.zero)) (R.mul a R.zero) := by
              rw [R.add_comm (R.neg _), R.add_neg]
            _ = R.add (R.neg (R.mul a R.zero)) (R.add (R.mul a R.zero) (R.mul a R.zero)) := R.add_assoc _ _ _
            _ = R.add (R.neg (R.mul a R.zero)) (R.add (R.mul a R.zero) R.zero) := by rw [h]
            _ = R.add (R.add (R.neg (R.mul a R.zero)) (R.mul a R.zero)) R.zero := (R.add_assoc _ _ _).symm
            _ = R.add R.zero R.zero := by rw [R.add_comm (R.neg _), R.add_neg]
            _ = R.zero := R.zero_add _
        exact h0.symm
      d_d := fun _ => rfl
      eps_add := fun _ _ => rfl
      eps_smul := fun _ _ => rfl
      eps_eps := fun _ => rfl
      eps_d := fun _ => by
        have h0 : R.neg R.zero = R.zero := by
          calc
            R.neg R.zero = R.add R.zero (R.neg R.zero) := (R.zero_add _).symm
            _ = R.zero := R.add_neg R.zero
        exact h0.symm }
  id := fun _ => R.one
  comp := fun g f => R.mul g f
  id_comp := fun f => R.one_mul f
  comp_id := fun f => by rw [R.mul_comm, R.one_mul]
  comp_assoc := fun h g f => R.mul_assoc h g f
  comp_add_left := fun g1 g2 f => by
    rw [R.mul_comm, R.left_distrib, R.mul_comm f g1, R.mul_comm f g2]
  comp_add_right := fun g f1 f2 => R.left_distrib g f1 f2
  comp_smul_left := fun a g f => R.mul_assoc a g f
  comp_smul_right := fun a g f => by
    rw [← R.mul_assoc, R.mul_comm g a, R.mul_assoc]
  d_id := fun _ => rfl
  eps_id := fun _ => rfl
  d_comp := fun g f => by
    have hmul0 : ∀ x : R.Carrier, R.mul x R.zero = R.zero := fun x => by
      have h : R.add (R.mul x R.zero) (R.mul x R.zero) = R.add (R.mul x R.zero) R.zero := by
        rw [← R.left_distrib, R.zero_add, R.add_comm _ R.zero, R.zero_add]
      calc
        R.mul x R.zero = R.add R.zero (R.mul x R.zero) := (R.zero_add _).symm
        _ = R.add (R.add (R.neg (R.mul x R.zero)) (R.mul x R.zero)) (R.mul x R.zero) := by
          rw [R.add_comm (R.neg _), R.add_neg]
        _ = R.add (R.neg (R.mul x R.zero)) (R.add (R.mul x R.zero) (R.mul x R.zero)) := R.add_assoc _ _ _
        _ = R.add (R.neg (R.mul x R.zero)) (R.add (R.mul x R.zero) R.zero) := by rw [h]
        _ = R.add (R.add (R.neg (R.mul x R.zero)) (R.mul x R.zero)) R.zero := (R.add_assoc _ _ _).symm
        _ = R.add R.zero R.zero := by rw [R.add_comm (R.neg _), R.add_neg]
        _ = R.zero := R.zero_add _
    change R.zero = R.add (R.mul R.zero f) (R.mul g R.zero)
    rw [R.mul_comm R.zero f, hmul0 f, hmul0 g, R.zero_add]
  eps_comp := fun _ _ => rfl

/-- Constant diagram `F_R : C → DGCat R` sending every object to `unitDGCat R`. -/
def constUnitDiagram (R : CRing) (C : LocFinCat) : DGDiagram R C where
  obj := fun _ => unitDGCat R
  map := fun _ => dgFunctorId (unitDGCat R)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Isomorphism of dg-categories over `R`. -/
structure DGCatIso {R : CRing} (D1 D2 : DGCat R) where
  toFun : DGFunctor D1 D2
  invFun : DGFunctor D2 D1
  left_inv : dgFunctorComp invFun toFun = dgFunctorId D1
  right_inv : dgFunctorComp toFun invFun = dgFunctorId D2

/--
Main theorem (`mo-38993`):
1. **DG-Grothendieck construction & lax 2-colimit**: For every commutative ring `R`,
   locally finite category `C`, and dg-diagram `F : C → DGCat R`, there exists a dg-category
   `G` (the dg-Grothendieck construction `∫_C F`) with objects `Σ c : C.Obj, (F.obj c).Obj`
   such that for every target dg-category `E`, `DGFunctor G E` is in explicit bijection with
   `LaxCocone F E`.
2. **Characterization of dg-Cartesian morphisms**: For every `F : C → DGCat R`, morphism
   `u : c → c'`, objects `x ∈ F(c)`, `y ∈ F(c')`, and `f : F(u)(x) → y`, `IsDGCartesian F u x y f`
   holds if and only if `IsClosedEvenIso (F.obj c') f`.
3. **DG-category of Cartesian sections & pseudo-2-limit**: For every `F : C → DGCat R`,
   there exists a dg-category `L` with `L.Obj = CartSection F` (the dg-category of Cartesian
   sections of `∫_C F → C`) such that for every source dg-category `A`, `DGFunctor A L` is in
   explicit bijection with `PseudoCone A F`.
4. **Free degree-0 dg-category `R[C]`**: For every locally finite category `C`, there exists
   a degree-0 dg-category `RC` (`RC.Obj = C.Obj`, `d = 0`, `ε = id`) that is isomorphic as a
   dg-category to the Grothendieck construction `G` of `constUnitDiagram R C` from Part 1.
-/
theorem main :
    (∀ (R : CRing) (C : LocFinCat) (F : DGDiagram R C),
      ∃ G : DGCat R,
        G.Obj = (Σ c : C.Obj, (F.obj c).Obj) ∧
        (∀ E : DGCat R,
          ∃ (toCocone : DGFunctor G E → LaxCocone F E)
            (fromCocone : LaxCocone F E → DGFunctor G E),
            (∀ Φ, fromCocone (toCocone Φ) = Φ) ∧
            (∀ κ, toCocone (fromCocone κ) = κ))) ∧
    (∀ (R : CRing) (C : LocFinCat) (F : DGDiagram R C)
       {c c' : C.Obj} (u : C.Hom c c') (x : (F.obj c).Obj) (y : (F.obj c').Obj)
       (f : ((F.obj c').Hom ((F.map u).obj x) y).Carrier),
      IsDGCartesian F u x y f ↔ IsClosedEvenIso (F.obj c') f) ∧
    (∀ (R : CRing) (C : LocFinCat) (F : DGDiagram R C),
      ∃ L : DGCat R,
        L.Obj = CartSection F ∧
        (∀ A : DGCat R,
          ∃ (toCone : DGFunctor A L → PseudoCone A F)
            (fromCone : PseudoCone A F → DGFunctor A L),
            (∀ Ψ, fromCone (toCone Ψ) = Ψ) ∧
            (∀ γ, toCone (fromCone γ) = γ))) ∧
    (∀ (R : CRing) (C : LocFinCat),
      ∃ (RC : DGCat R) (G : DGCat R),
        RC.Obj = C.Obj ∧
        (∀ (X Y : RC.Obj) (f : (RC.Hom X Y).Carrier),
          (RC.Hom X Y).d f = (RC.Hom X Y).zero ∧ (RC.Hom X Y).eps f = f) ∧
        G.Obj = (Σ c : C.Obj, ((constUnitDiagram R C).obj c).Obj) ∧
        (∀ E : DGCat R,
          ∃ (toCocone : DGFunctor G E → LaxCocone (constUnitDiagram R C) E)
            (fromCocone : LaxCocone (constUnitDiagram R C) E → DGFunctor G E),
            (∀ Φ, fromCocone (toCocone Φ) = Φ) ∧
            (∀ κ, toCocone (fromCocone κ) = κ)) ∧
        Nonempty (DGCatIso G RC)) := by
  sorry

end OMA.S_mo_38993
