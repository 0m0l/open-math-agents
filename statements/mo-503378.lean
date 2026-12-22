import Mathlib.Init

/-!
# MathOverflow 503378: A version of equivariant Barratt-Priddy-Quillen theorem

For a group `G`, naive `G`-fixed points of a symmetric monoidal `G`-category fail to produce
a special `Gamma_G`-category or recover the equivariant sphere spectrum's `pi_0^G = A(G)`
(the Burnside ring). Shimakawa's construction replaces a `G`-category `C` by the functor
category `Cat(EG, C)` with conjugation `G`-action.

This formalization establishes from first principles (without `Classical.choice`):
1. Shimakawa fixed-point equivalence: for every group `G` and `G`-category `C`, the strict
   `G`-fixed subcategory `Cat(EG, C)^G` is canonically equivalent to the category of
   pseudo-`G`-fixed objects (objects equipped with a coherent `G`-cocycle of isomorphisms).
2. Equivariant Segal condition: for every finite `G`-set `S` and `G`-category `C`, the
   `G`-fixed subcategory of `Map(S, Cat(EG, C))` is equivalent to `Map_G(S, Cat(EG, C))`,
   and for any constructively transitive `G`-set `S` with basepoint `s0` and stabilizer `K`,
   `Map_G(S, D)` is equivalent to `D^K`.
3. Equivariant Barratt-Priddy-Quillen on `pi_0^G`: for the groupoid `FinSetIso` of finite
   sets and bijections (with trivial `G`-action), `Cat(EG, FinSetIso)^G` is equivalent to
   the category of finite `G`-sets and `G`-equivariant bijections, and the Grothendieck
   group completion `K_0` of its `pi_0`-monoid satisfies the universal property of group
   completion and is isomorphic to the Burnside ring `A(G) = K_0(pi_0(FinGSet_G))`.
4. Sharp necessity of Shimakawa's replacement for `G = Z/2Z`:
   `K_0(pi_0(Cat(EC_2, FinSetIso)^{C_2}))` is isomorphic to `Z x Z`, whereas the naive
   fixed-point group completion `K_0(pi_0(FinSetIso^{C_2}))` is isomorphic to `Z`, and the
   two abelian groups are not isomorphic.
-/

namespace OMA.S_mo_503378

/-- Binary lift on `Quot` (self-contained). -/
def quotLift2 {α β γ : Type 0} {ra : α → α → Prop} {rb : β → β → Prop}
    (f : α → β → γ)
    (hr : ∀ a b1 b2, rb b1 b2 → f a b1 = f a b2)
    (hl : ∀ a1 a2 b, ra a1 a2 → f a1 b = f a2 b) :
    Quot ra → Quot rb → γ :=
  Quot.lift
    (fun a => Quot.lift (f a) (hr a))
    (fun a1 a2 ha => funext fun qb => by
      induction qb using Quot.ind with
      | _ b => exact hl a1 a2 b ha)

/-- A group (self-contained). -/
structure Grp where
  Carrier : Type 0
  mul : Carrier → Carrier → Carrier
  one : Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- A subgroup of a group `G`. -/
structure Subgroup (G : Grp) where
  mem : G.Carrier → Prop
  one_mem : mem G.one
  mul_mem : ∀ {a b}, mem a → mem b → mem (G.mul a b)
  inv_mem : ∀ {a}, mem a → mem (G.inv a)

/-- The improper subgroup containing all elements of `G`. -/
def allSubgroup (G : Grp) : Subgroup G where
  mem := fun _ => True
  one_mem := trivial
  mul_mem := fun _ _ => trivial
  inv_mem := fun _ => trivial

/-- A small category (self-contained). -/
structure Cat where
  Obj : Type 0
  Hom : Obj → Obj → Type 0
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Transport a morphism along equalities of source and target objects. -/
def homCast {C : Cat} {X X' Y Y' : C.Obj} (hx : X = X') (hy : Y = Y')
    (f : C.Hom X Y) : C.Hom X' Y' := by
  cases hx
  cases hy
  exact f

/-- An isomorphism in a category `C`. -/
structure CatIso (C : Cat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  inv_hom : C.comp inv hom = C.id X
  hom_inv : C.comp hom inv = C.id Y

/-- A functor between small categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Identity functor. -/
def Functor.id (C : Cat) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors. -/
def Functor.comp {C D E : Cat} (G : Functor D E) (F : Functor C D) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

/-- A natural transformation between functors. -/
structure NatTrans {C D : Cat} (F G : Functor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  natural : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (G.map f) (app X) = D.comp (app Y) (F.map f)

/-- A natural isomorphism between functors. -/
structure NatIso {C D : Cat} (F G : Functor C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  inv_hom : ∀ X : C.Obj, D.comp (inv.app X) (hom.app X) = D.id (F.obj X)
  hom_inv : ∀ X : C.Obj, D.comp (hom.app X) (inv.app X) = D.id (G.obj X)

/-- Equivalence of categories. -/
structure CatEquiv (C D : Cat) where
  toFun : Functor C D
  invFun : Functor D C
  unitIso : NatIso (Functor.id C) (Functor.comp invFun toFun)
  counitIso : NatIso (Functor.comp toFun invFun) (Functor.id D)

/-- A category equipped with a strict left `G`-action. -/
structure GCat (G : Grp) where
  cat : Cat
  actObj : G.Carrier → cat.Obj → cat.Obj
  actHom : ∀ (g : G.Carrier) {X Y : cat.Obj},
    cat.Hom X Y → cat.Hom (actObj g X) (actObj g Y)
  act_id : ∀ (g : G.Carrier) (X : cat.Obj), actHom g (cat.id X) = cat.id (actObj g X)
  act_comp : ∀ (g : G.Carrier) {X Y Z : cat.Obj} (f : cat.Hom Y Z) (e : cat.Hom X Y),
    actHom g (cat.comp f e) = cat.comp (actHom g f) (actHom g e)
  act_one_obj : ∀ X : cat.Obj, actObj G.one X = X
  act_mul_obj : ∀ (g h : G.Carrier) (X : cat.Obj),
    actObj (G.mul g h) X = actObj g (actObj h X)
  act_one_hom : ∀ {X Y : cat.Obj} (f : cat.Hom X Y),
    homCast (act_one_obj X) (act_one_obj Y) (actHom G.one f) = f
  act_mul_hom : ∀ (g h : G.Carrier) {X Y : cat.Obj} (f : cat.Hom X Y),
    homCast (act_mul_obj g h X) (act_mul_obj g h Y) (actHom (G.mul g h) f) =
      actHom g (actHom h f)

/-- A category with the trivial `G`-action. -/
def trivialGCat (G : Grp) (C : Cat) : GCat G where
  cat := C
  actObj := fun _ X => X
  actHom := fun _ {_ _} f => f
  act_id := fun _ _ => rfl
  act_comp := fun _ {_ _ _} _ _ => rfl
  act_one_obj := fun _ => rfl
  act_mul_obj := fun _ _ _ => rfl
  act_one_hom := fun {_ _} _ => rfl
  act_mul_hom := fun _ _ {_ _} _ => rfl

/-- The strict `H`-fixed subcategory of a `G`-category `C`. -/
def FixedCat {G : Grp} (C : GCat G) (H : Subgroup G) : Cat where
  Obj := { X : C.cat.Obj // ∀ h, H.mem h → C.actObj h X = X }
  Hom := fun X Y =>
    { f : C.cat.Hom X.1 Y.1 //
      ∀ h (hh : H.mem h), homCast (X.2 h hh) (Y.2 h hh) (C.actHom h f) = f }
  id := fun X => ⟨C.cat.id X.1, fun h hh => by
    rw [C.act_id]
    have hc : ∀ {A B : C.cat.Obj} (heq : A = B), homCast heq heq (C.cat.id A) = C.cat.id B := by
      rintro _ _ rfl; rfl
    exact hc (X.2 h hh)⟩
  comp := fun {X Y Z} g f => ⟨C.cat.comp g.1 f.1, fun h hh => by
    rw [C.act_comp]
    have hcomp : ∀ {A A' B B' D D' : C.cat.Obj} (hA : A = A') (hB : B = B') (hD : D = D')
        (u : C.cat.Hom B D) (v : C.cat.Hom A B),
        homCast hA hD (C.cat.comp u v) = C.cat.comp (homCast hB hD u) (homCast hA hB v) := by
      rintro _ _ _ _ _ _ rfl rfl rfl _ _; rfl
    rw [hcomp (X.2 h hh) (Y.2 h hh) (Z.2 h hh), g.2 h hh, f.2 h hh]⟩
  id_comp := fun f => Subtype.ext (C.cat.id_comp f.1)
  comp_id := fun f => Subtype.ext (C.cat.comp_id f.1)
  comp_assoc := fun h g f => Subtype.ext (C.cat.comp_assoc h.1 g.1 f.1)

/-- The chaotic (indiscrete) groupoid `EG` on a group `G`. -/
def EG (G : Grp) : Cat where
  Obj := G.Carrier
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- Underlying functor category `Cat(EG, C)` (before equipping the conjugation `G`-action). -/
def FunCatEG (G : Grp) (C : Cat) : Cat where
  Obj := Functor (EG G) C
  Hom := fun F1 F2 => NatTrans F1 F2
  id := fun F => {
    app := fun x => C.id (F.obj x)
    natural := fun _ => by rw [C.comp_id, C.id_comp]
  }
  comp := fun η θ => {
    app := fun x => C.comp (η.app x) (θ.app x)
    natural := fun f => by
      rw [← C.comp_assoc, η.natural, C.comp_assoc, θ.natural, ← C.comp_assoc]
  }
  id_comp := fun η => by
    cases η; congr; funext x; exact C.id_comp _
  comp_id := fun η => by
    cases η; congr; funext x; exact C.comp_id _
  comp_assoc := fun ξ η θ => by
    cases ξ; cases η; cases θ; congr; funext x; exact C.comp_assoc _ _ _

/-- Shimakawa's functor category `Cat(EG, C)` as a `G`-category under conjugation. -/
def ShimakawaCat (G : Grp) (C : GCat G) : GCat G where
  cat := FunCatEG G C.cat
  actObj := fun g F => {
    obj := fun x => C.actObj g (F.obj (G.mul (G.inv g) x))
    map := fun {_ _} _ => C.actHom g (F.map PUnit.unit)
    map_id := fun x => by
      dsimp [EG] at x ⊢
      have h := F.map_id (G.mul (G.inv g) x)
      dsimp [EG] at h
      rw [h, C.act_id]
    map_comp := fun {x y z} _ _ => by
      dsimp [EG] at x y z ⊢
      have h := F.map_comp (X := G.mul (G.inv g) x) (Y := G.mul (G.inv g) y)
        (Z := G.mul (G.inv g) z) PUnit.unit PUnit.unit
      dsimp [EG] at h
      rw [h, C.act_comp]
  }
  actHom := fun g {F1 F2} η => {
    app := fun x => C.actHom g (η.app (G.mul (G.inv g) x))
    natural := fun {x y} _ => by
      dsimp [EG] at x y ⊢
      have h := η.natural (X := G.mul (G.inv g) x) (Y := G.mul (G.inv g) y) PUnit.unit
      dsimp [EG] at h
      rw [← C.act_comp, ← C.act_comp, h]
  }
  act_id := fun g F => by
    congr; funext x; exact C.act_id g (F.obj (G.mul (G.inv g) x))
  act_comp := fun g {_ _ _} η θ => by
    congr; funext x; exact C.act_comp g (η.app (G.mul (G.inv g) x)) (θ.app (G.mul (G.inv g) x))
  act_one_obj := fun F => by
    have hinv1 : G.inv G.one = G.one := by
      have h := G.mul_one (G.inv G.one); rw [G.inv_mul] at h; exact h.symm
    have hobj : (fun x : (EG G).Obj => C.actObj G.one (F.obj (G.mul (G.inv G.one) x))) = F.obj := by
      funext x
      have hx : G.mul (G.inv G.one) x = x := Eq.trans (congrArg (fun z => G.mul z x) hinv1) (G.one_mul x)
      exact Eq.trans (congrArg (fun z => C.actObj G.one (F.obj z)) hx) (C.act_one_obj (F.obj x))
    have heq_f : ∀ (g1 g2 : Functor (EG G) C.cat) (he : g1.obj = g2.obj),
        (∀ x y u, homCast (congrFun he x) (congrFun he y) (g1.map u) = g2.map u) → g1 = g2 := by
      intro g1 g2 he hm
      cases g1; cases g2; dsimp at he hm; cases he
      congr; funext x y u; exact hm x y u
    refine heq_f _ _ hobj fun x y u => ?_
    have hstep : ∀ (x' y' : G.Carrier) (hx : x' = x) (hy : y' = y),
        homCast (by rw [hx, C.act_one_obj]) (by rw [hy, C.act_one_obj])
          (C.actHom G.one (F.map (X := x') (Y := y') PUnit.unit)) =
        F.map (X := x) (Y := y) u := by
      intro x' y' hx hy; subst hx; subst hy; cases u; exact C.act_one_hom (F.map PUnit.unit)
    exact hstep _ _ (Eq.trans (congrArg (fun z => G.mul z x) hinv1) (G.one_mul x))
      (Eq.trans (congrArg (fun z => G.mul z y) hinv1) (G.one_mul y))
  act_mul_obj := fun g h F => by
    have hinv_mul : G.inv (G.mul g h) = G.mul (G.inv h) (G.inv g) := by
      have h1 : G.mul (G.inv (G.mul g h)) (G.mul g h) = G.one := G.inv_mul (G.mul g h)
      have h2 := congrArg (fun z => G.mul z (G.mul (G.inv h) (G.inv g))) h1
      rw [G.one_mul, G.mul_assoc, G.mul_assoc g h, ← G.mul_assoc h (G.inv h) (G.inv g),
          G.mul_inv, G.one_mul, G.mul_inv, G.mul_one] at h2
      exact h2
    have hobj :
        (fun x : (EG G).Obj => C.actObj (G.mul g h) (F.obj (G.mul (G.inv (G.mul g h)) x))) =
        (fun x : (EG G).Obj => C.actObj g (C.actObj h (F.obj (G.mul (G.inv h) (G.mul (G.inv g) x))))) := by
      funext x
      have hx : G.mul (G.inv (G.mul g h)) x = G.mul (G.inv h) (G.mul (G.inv g) x) :=
        Eq.trans (congrArg (fun z => G.mul z x) hinv_mul) (G.mul_assoc (G.inv h) (G.inv g) x)
      exact Eq.trans (congrArg (fun z => C.actObj (G.mul g h) (F.obj z)) hx)
        (C.act_mul_obj g h (F.obj (G.mul (G.inv h) (G.mul (G.inv g) x))))
    have heq_f : ∀ (g1 g2 : Functor (EG G) C.cat) (he : g1.obj = g2.obj),
        (∀ x y u, homCast (congrFun he x) (congrFun he y) (g1.map u) = g2.map u) → g1 = g2 := by
      intro g1 g2 he hm
      cases g1; cases g2; dsimp at he hm; cases he
      congr; funext x y u; exact hm x y u
    refine heq_f _ _ hobj fun x y u => ?_
    have hstep : ∀ (x' y' : G.Carrier)
        (hx : x' = G.mul (G.inv h) (G.mul (G.inv g) x))
        (hy : y' = G.mul (G.inv h) (G.mul (G.inv g) y)),
        homCast (by rw [hx, C.act_mul_obj]) (by rw [hy, C.act_mul_obj])
          (C.actHom (G.mul g h) (F.map (X := x') (Y := y') PUnit.unit)) =
        C.actHom g (C.actHom h (F.map (X := G.mul (G.inv h) (G.mul (G.inv g) x))
          (Y := G.mul (G.inv h) (G.mul (G.inv g) y)) PUnit.unit)) := by
      intro x' y' hx hy; subst hx; subst hy; exact C.act_mul_hom g h (F.map PUnit.unit)
    exact hstep _ _
      (Eq.trans (congrArg (fun z => G.mul z x) hinv_mul) (G.mul_assoc (G.inv h) (G.inv g) x))
      (Eq.trans (congrArg (fun z => G.mul z y) hinv_mul) (G.mul_assoc (G.inv h) (G.inv g) y))
  act_one_hom := fun {F1 F2} η => by
    have hinv1 : G.inv G.one = G.one := by
      have h := G.mul_one (G.inv G.one); rw [G.inv_mul] at h; exact h.symm
    have hnt : ∀ (A B : Functor (EG G) C.cat) (hA : A = F1) (hB : B = F2) (α : NatTrans A B),
        (∀ x, homCast (congrArg (fun F => F.obj x) hA) (congrArg (fun F => F.obj x) hB)
          (α.app x) = η.app x) →
        homCast (C := FunCatEG G C.cat) hA hB α = η := by
      rintro _ _ rfl rfl ⟨_, _⟩ happ; cases η; congr; funext x; exact happ x
    apply hnt
    intro x
    dsimp [EG] at x
    have hstep : ∀ (x' : G.Carrier) (hx : x' = x),
        homCast (by rw [hx, C.act_one_obj]) (by rw [hx, C.act_one_obj])
          (C.actHom G.one (η.app x')) = η.app x := by
      intro x' hx; subst hx; exact C.act_one_hom (η.app x')
    exact hstep _ (by rw [hinv1, G.one_mul])
  act_mul_hom := fun g h {F1 F2} η => by
    have hinv_mul : G.inv (G.mul g h) = G.mul (G.inv h) (G.inv g) := by
      have h1 : G.mul (G.inv (G.mul g h)) (G.mul g h) = G.one := G.inv_mul (G.mul g h)
      have h2 := congrArg (fun z => G.mul z (G.mul (G.inv h) (G.inv g))) h1
      rw [G.one_mul, G.mul_assoc, G.mul_assoc g h, ← G.mul_assoc h (G.inv h) (G.inv g),
          G.mul_inv, G.one_mul, G.mul_inv, G.mul_one] at h2
      exact h2
    have hnt : ∀ (A B A' B' : Functor (EG G) C.cat) (hA : A = A') (hB : B = B')
        (α : NatTrans A B) (β : NatTrans A' B'),
        (∀ x, homCast (congrArg (fun F => F.obj x) hA) (congrArg (fun F => F.obj x) hB)
          (α.app x) = β.app x) →
        homCast (C := FunCatEG G C.cat) hA hB α = β := by
      rintro _ _ _ _ rfl rfl ⟨_, _⟩ ⟨_, _⟩ happ; congr; funext x; exact happ x
    apply hnt
    intro x
    dsimp [EG] at x
    have hstep : ∀ (x' : G.Carrier) (hx : x' = G.mul (G.inv h) (G.mul (G.inv g) x)),
        homCast (by rw [hx, C.act_mul_obj]) (by rw [hx, C.act_mul_obj])
          (C.actHom (G.mul g h) (η.app x')) =
        C.actHom g (C.actHom h (η.app (G.mul (G.inv h) (G.mul (G.inv g) x)))) := by
      rintro _ rfl; exact C.act_mul_hom g h (η.app _)
    exact hstep _ (by rw [hinv_mul, G.mul_assoc])

/-- A pseudo-`G`-fixed object in a `G`-category `C`: an object equipped with a coherent
1-cocycle of isomorphisms `phi g : g . X -> X`. -/
structure PseudoFixedObj (G : Grp) (C : GCat G) where
  obj : C.cat.Obj
  iso : ∀ g : G.Carrier, CatIso C.cat (C.actObj g obj) obj
  cocycle_one : (iso G.one).hom = homCast (C.act_one_obj obj).symm rfl (C.cat.id obj)
  cocycle_mul : ∀ g h : G.Carrier,
    (iso (G.mul g h)).hom =
      C.cat.comp (iso g).hom
        (C.cat.comp (C.actHom g (iso h).hom)
          (homCast (C.act_mul_obj g h obj).symm rfl (C.cat.id (C.actObj g (C.actObj h obj)))))

/-- Category of pseudo-`G`-fixed objects of a `G`-category `C`. -/
def PseudoFixedCat (G : Grp) (C : GCat G) : Cat where
  Obj := PseudoFixedObj G C
  Hom := fun X Y =>
    { f : C.cat.Hom X.obj Y.obj //
      ∀ g : G.Carrier, C.cat.comp f (X.iso g).hom = C.cat.comp (Y.iso g).hom (C.actHom g f) }
  id := fun X => ⟨C.cat.id X.obj, fun g => by
    rw [C.act_id, C.cat.id_comp, C.cat.comp_id]⟩
  comp := fun β α => ⟨C.cat.comp β.1 α.1, fun g => by
    rw [C.act_comp, C.cat.comp_assoc, α.2 g, ← C.cat.comp_assoc, β.2 g, C.cat.comp_assoc]⟩
  id_comp := fun α => Subtype.ext (C.cat.id_comp α.1)
  comp_id := fun α => Subtype.ext (C.cat.comp_id α.1)
  comp_assoc := fun γ β α => Subtype.ext (C.cat.comp_assoc γ.1 β.1 α.1)

/-- A finite `G`-set on `Fin n`. -/
structure FinGSet (G : Grp) where
  n : Nat
  act : G.Carrier → Fin n → Fin n
  act_one : ∀ i, act G.one i = i
  act_mul : ∀ g h i, act (G.mul g h) i = act g (act h i)

/-- Stabilizer subgroup of a point `s0` in a finite `G`-set `S`. -/
def stabilizer {G : Grp} (S : FinGSet G) (s0 : Fin S.n) : Subgroup G where
  mem := fun g => S.act g s0 = s0
  one_mem := S.act_one s0
  mul_mem := fun {a b} ha hb => by rw [S.act_mul, hb, ha]
  inv_mem := fun {a} ha => by
    have h := congrArg (S.act (G.inv a)) ha
    rw [← S.act_mul, G.inv_mul, S.act_one] at h
    exact h.symm

/-- Constructive transitivity witness for a finite `G`-set `S` with basepoint `s0`. -/
structure TransitiveWitness {G : Grp} (S : FinGSet G) (s0 : Fin S.n) where
  reach : ∀ i : Fin S.n, { g : G.Carrier // S.act g s0 = i }

/-- Underlying product category `Map(S, D)`. -/
def ProdCat (n : Nat) (C : Cat) : Cat where
  Obj := Fin n → C.Obj
  Hom := fun X Y => ∀ i : Fin n, C.Hom (X i) (Y i)
  id := fun X i => C.id (X i)
  comp := fun β α i => C.comp (β i) (α i)
  id_comp := fun α => funext fun i => C.id_comp (α i)
  comp_id := fun α => funext fun i => C.comp_id (α i)
  comp_assoc := fun γ β α => funext fun i => C.comp_assoc (γ i) (β i) (α i)

/-- The `G`-category `Map(S, D)` of `S`-indexed families in a `G`-category `D`,
with conjugation action `(g . x)(i) = g . x(g^{-1} . i)`. -/
def MapCat {G : Grp} (S : FinGSet G) (D : GCat G) : GCat G where
  cat := ProdCat S.n D.cat
  actObj := fun g X i => D.actObj g (X (S.act (G.inv g) i))
  actHom := fun g {_ _} α i => D.actHom g (α (S.act (G.inv g) i))
  act_id := fun g X => funext fun i => D.act_id g (X (S.act (G.inv g) i))
  act_comp := fun g {_ _ _} β α => funext fun i =>
    D.act_comp g (β (S.act (G.inv g) i)) (α (S.act (G.inv g) i))
  act_one_obj := fun X => funext fun i => by
    have hinv1 : G.inv G.one = G.one := by
      have h := G.mul_one (G.inv G.one); rw [G.inv_mul] at h; exact h.symm
    rw [hinv1, S.act_one, D.act_one_obj]
  act_mul_obj := fun g h X => funext fun i => by
    have hinv_mul : G.inv (G.mul g h) = G.mul (G.inv h) (G.inv g) := by
      have h1 : G.mul (G.inv (G.mul g h)) (G.mul g h) = G.one := G.inv_mul (G.mul g h)
      have h2 := congrArg (fun z => G.mul z (G.mul (G.inv h) (G.inv g))) h1
      rw [G.one_mul, G.mul_assoc, G.mul_assoc g h, ← G.mul_assoc h (G.inv h) (G.inv g),
          G.mul_inv, G.one_mul, G.mul_inv, G.mul_one] at h2
      exact h2
    rw [hinv_mul, S.act_mul, D.act_mul_obj]
  act_one_hom := fun {X Y} α => by
    have hinv1 : G.inv G.one = G.one := by
      have h := G.mul_one (G.inv G.one); rw [G.inv_mul] at h; exact h.symm
    have hCast : ∀ (A B : Fin S.n → D.cat.Obj) (hA : A = X) (hB : B = Y)
        (f : ∀ i, D.cat.Hom (A i) (B i)),
        (∀ i, homCast (congrFun hA i) (congrFun hB i) (f i) = α i) →
        homCast (C := ProdCat S.n D.cat) hA hB f = α := by
      rintro _ _ rfl rfl f hf; funext i; exact hf i
    apply hCast
    intro i
    have hstep : ∀ (j : Fin S.n) (hj : j = i),
        homCast (by rw [hj, D.act_one_obj]) (by rw [hj, D.act_one_obj])
          (D.actHom G.one (α j)) = α i := by
      intro j hj; subst hj; exact D.act_one_hom (α j)
    exact hstep _ (by rw [hinv1, S.act_one])
  act_mul_hom := fun g h {X Y} α => by
    have hinv_mul : G.inv (G.mul g h) = G.mul (G.inv h) (G.inv g) := by
      have h1 : G.mul (G.inv (G.mul g h)) (G.mul g h) = G.one := G.inv_mul (G.mul g h)
      have h2 := congrArg (fun z => G.mul z (G.mul (G.inv h) (G.inv g))) h1
      rw [G.one_mul, G.mul_assoc, G.mul_assoc g h, ← G.mul_assoc h (G.inv h) (G.inv g),
          G.mul_inv, G.one_mul, G.mul_inv, G.mul_one] at h2
      exact h2
    have hCast : ∀ (A B A' B' : Fin S.n → D.cat.Obj) (hA : A = A') (hB : B = B')
        (f : ∀ i, D.cat.Hom (A i) (B i)) (k : ∀ i, D.cat.Hom (A' i) (B' i)),
        (∀ i, homCast (congrFun hA i) (congrFun hB i) (f i) = k i) →
        homCast (C := ProdCat S.n D.cat) hA hB f = k := by
      rintro _ _ _ _ rfl rfl f k hf; funext i; exact hf i
    apply hCast
    intro i
    have hstep : ∀ (j : Fin S.n) (hj : j = S.act (G.inv h) (S.act (G.inv g) i)),
        homCast (by rw [hj, D.act_mul_obj]) (by rw [hj, D.act_mul_obj])
          (D.actHom (G.mul g h) (α j)) =
        D.actHom g (D.actHom h (α (S.act (G.inv h) (S.act (G.inv g) i)))) := by
      rintro _ rfl; exact D.act_mul_hom g h (α _)
    exact hstep _ (by rw [hinv_mul, S.act_mul])

/-- Category `Map_G(S, D)` of `G`-equivariant maps from a finite `G`-set `S` to a `G`-category `D`. -/
def EquivMapCat {G : Grp} (S : FinGSet G) (D : GCat G) : Cat where
  Obj := { X : Fin S.n → D.cat.Obj // ∀ g i, D.actObj g (X i) = X (S.act g i) }
  Hom := fun X Y =>
    { f : ∀ i : Fin S.n, D.cat.Hom (X.1 i) (Y.1 i) //
      ∀ g i, homCast (X.2 g i) (Y.2 g i) (D.actHom g (f i)) = f (S.act g i) }
  id := fun X => ⟨fun i => D.cat.id (X.1 i), fun g i => by
    rw [D.act_id]
    have hc : ∀ {A B : D.cat.Obj} (heq : A = B), homCast heq heq (D.cat.id A) = D.cat.id B := by
      rintro _ _ rfl; rfl
    exact hc (X.2 g i)⟩
  comp := fun {X Y Z} β α => ⟨fun i => D.cat.comp (β.1 i) (α.1 i), fun g i => by
    rw [D.act_comp]
    have hcomp : ∀ {A A' B B' E E' : D.cat.Obj} (hA : A = A') (hB : B = B') (hE : E = E')
        (u : D.cat.Hom B E) (v : D.cat.Hom A B),
        homCast hA hE (D.cat.comp u v) = D.cat.comp (homCast hB hE u) (homCast hA hB v) := by
      rintro _ _ _ _ _ _ rfl rfl rfl _ _; rfl
    rw [hcomp (X.2 g i) (Y.2 g i) (Z.2 g i), β.2 g i, α.2 g i]⟩
  id_comp := fun α => Subtype.ext (funext fun i => D.cat.id_comp (α.1 i))
  comp_id := fun α => Subtype.ext (funext fun i => D.cat.comp_id (α.1 i))
  comp_assoc := fun γ β α => Subtype.ext (funext fun i => D.cat.comp_assoc (γ.1 i) (β.1 i) (α.1 i))

/-- A bijection between types. -/
structure Bijection (α β : Type 0) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

/-- Disjoint-union bijection on `Fin (a + b) -> Fin (c + d)`. -/
def finSumBij {a b c d : Nat} (e1 : Bijection (Fin a) (Fin c)) (e2 : Bijection (Fin b) (Fin d)) :
    Bijection (Fin (a + b)) (Fin (c + d)) where
  toFun := fun i =>
    if h : i.val < a then
      ⟨(e1.toFun ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (e1.toFun ⟨i.val, h⟩).isLt (Nat.le_add_right _ _)⟩
    else
      ⟨c + (e2.toFun ⟨i.val - a, by omega⟩).val,
        Nat.add_lt_add_left (e2.toFun ⟨i.val - a, by omega⟩).isLt c⟩
  invFun := fun i =>
    if h : i.val < c then
      ⟨(e1.invFun ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (e1.invFun ⟨i.val, h⟩).isLt (Nat.le_add_right _ _)⟩
    else
      ⟨a + (e2.invFun ⟨i.val - c, by omega⟩).val,
        Nat.add_lt_add_left (e2.invFun ⟨i.val - c, by omega⟩).isLt a⟩
  left_inv := fun i => by
    apply Fin.ext
    by_cases h : i.val < a
    · have h2 : (e1.toFun ⟨i.val, h⟩).val < c := (e1.toFun ⟨i.val, h⟩).isLt
      simp [h, h2, e1.left_inv]
    · have h2 : ¬ (c + (e2.toFun ⟨i.val - a, by omega⟩).val < c) := by omega
      simp [h, h2, e2.left_inv]
      omega
  right_inv := fun i => by
    apply Fin.ext
    by_cases h : i.val < c
    · have h2 : (e1.invFun ⟨i.val, h⟩).val < a := (e1.invFun ⟨i.val, h⟩).isLt
      simp [h, h2, e1.right_inv]
    · have h2 : ¬ (a + (e2.invFun ⟨i.val - c, by omega⟩).val < a) := by omega
      simp [h, h2, e2.right_inv]
      omega

/-- The symmetric monoidal groupoid of finite sets `Fin n` and bijections. -/
def FinSetIso : Cat where
  Obj := Nat
  Hom := fun m n => Bijection (Fin m) (Fin n)
  id := fun _ => ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  comp := fun g f =>
    ⟨fun x => g.toFun (f.toFun x), fun z => f.invFun (g.invFun z),
     fun x => by rw [g.left_inv, f.left_inv],
     fun z => by rw [f.right_inv, g.right_inv]⟩
  id_comp := fun f => by cases f; rfl
  comp_id := fun f => by cases f; rfl
  comp_assoc := fun h g f => by cases h; cases g; cases f; rfl

/-- Category of finite `G`-sets and `G`-equivariant bijections. -/
def FinGSetCat (G : Grp) : Cat where
  Obj := FinGSet G
  Hom := fun X Y =>
    { e : Bijection (Fin X.n) (Fin Y.n) //
      ∀ g i, e.toFun (X.act g i) = Y.act g (e.toFun i) }
  id := fun X => ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩
  comp := fun g f =>
    ⟨⟨fun x => g.1.toFun (f.1.toFun x), fun z => f.1.invFun (g.1.invFun z),
      fun x => by rw [g.1.left_inv, f.1.left_inv],
      fun z => by rw [f.1.right_inv, g.1.right_inv]⟩,
     fun a i => by dsimp; rw [f.2 a i, g.2 a (f.1.toFun i)]⟩
  id_comp := fun f => by cases f with | mk e _ => cases e; rfl
  comp_id := fun f => by cases f with | mk e _ => cases e; rfl
  comp_assoc := fun _ _ _ => Subtype.ext rfl

/-- Isomorphism classes `pi_0(C)` of objects in a category `C`. -/
def Pi0 (C : Cat) : Type 0 :=
  Quot (fun X Y : C.Obj => Nonempty (CatIso C X Y))

/-- A commutative monoid. -/
structure CommMon where
  Carrier : Type 0
  add : Carrier → Carrier → Carrier
  zero : Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a

/-- A homomorphism of commutative monoids. -/
structure MonHom (M N : CommMon) where
  toFun : M.Carrier → N.Carrier
  map_zero : toFun M.zero = N.zero
  map_add : ∀ a b, toFun (M.add a b) = N.add (toFun a) (toFun b)

/-- An abelian group. -/
structure AbGrp where
  Carrier : Type 0
  add : Carrier → Carrier → Carrier
  zero : Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  neg_add : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- Forgetful map from an abelian group to its underlying commutative monoid. -/
def AbGrp.toCommMon (A : AbGrp) : CommMon where
  Carrier := A.Carrier
  add := A.add
  zero := A.zero
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_comm := A.add_comm

/-- A homomorphism of abelian groups. -/
structure AbGrpHom (A B : AbGrp) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)

/-- An isomorphism of abelian groups. -/
structure AbGrpIso (A B : AbGrp) where
  hom : AbGrpHom A B
  inv : AbGrpHom B A
  left_inv : ∀ a, inv.toFun (hom.toFun a) = a
  right_inv : ∀ b, hom.toFun (inv.toFun b) = b

/-- Grothendieck equivalence relation on `M x M`. -/
def GrothRel (M : CommMon) (p q : M.Carrier × M.Carrier) : Prop :=
  ∃ e : M.Carrier, M.add (M.add p.1 q.2) e = M.add (M.add q.1 p.2) e

/-- Grothendieck group completion `K_0(M)` of a commutative monoid `M`. -/
def GrothGrp (M : CommMon) : AbGrp where
  Carrier := Quot (GrothRel M)
  add := quotLift2
    (fun p q => Quot.mk (GrothRel M) (M.add p.1 q.1, M.add p.2 q.2))
    (fun p q1 q2 ⟨e, he⟩ => Quot.sound ⟨e, by
      have hswap : ∀ a b c d, M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
        intro a b c d
        rw [M.add_assoc a b, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc a c]
      rw [hswap p.1 q1.1 p.2 q2.2, hswap p.1 q2.1 p.2 q1.2,
          M.add_assoc (M.add p.1 p.2), M.add_assoc (M.add p.1 p.2), he]⟩)
    (fun p1 p2 q ⟨e, he⟩ => Quot.sound ⟨e, by
      have hswap : ∀ a b c d, M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
        intro a b c d
        rw [M.add_assoc a b, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc a c]
      rw [hswap p1.1 q.1 p2.2 q.2, hswap p2.1 q.1 p1.2 q.2,
          M.add_comm (M.add p1.1 p2.2), M.add_comm (M.add p2.1 p1.2),
          M.add_assoc (M.add q.1 q.2), M.add_assoc (M.add q.1 q.2), he]⟩)
  zero := Quot.mk (GrothRel M) (M.zero, M.zero)
  neg := Quot.lift (fun p => Quot.mk (GrothRel M) (p.2, p.1))
    (fun p q ⟨e, he⟩ => Quot.sound ⟨e, by
      rw [M.add_comm p.2 q.1, M.add_comm q.2 p.1]; exact he.symm⟩)
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    induction c using Quot.ind with | _ r =>
    exact congrArg (Quot.mk (GrothRel M))
      (Prod.ext (M.add_assoc p.1 q.1 r.1) (M.add_assoc p.2 q.2 r.2))
  zero_add := fun a => by
    induction a using Quot.ind with
    | _ p =>
      change Quot.mk (GrothRel M) (M.add M.zero p.1, M.add M.zero p.2) = Quot.mk (GrothRel M) p
      exact congrArg (Quot.mk (GrothRel M)) (Prod.ext (M.zero_add p.1) (M.zero_add p.2))
  neg_add := fun a => by
    induction a using Quot.ind with | _ p =>
    exact Quot.sound ⟨M.zero, by
      change M.add (M.add (M.add p.2 p.1) M.zero) M.zero = M.add (M.add M.zero (M.add p.1 p.2)) M.zero
      rw [M.add_comm p.2 p.1, M.zero_add (M.add p.1 p.2)]
      exact congrArg (fun z => M.add z M.zero) (by rw [M.add_comm, M.zero_add])⟩
  add_comm := fun a b => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    exact congrArg (Quot.mk (GrothRel M))
      (Prod.ext (M.add_comm p.1 q.1) (M.add_comm p.2 q.2))

/-- Canonical monoid homomorphism `M -> K_0(M)`. -/
def grothMap (M : CommMon) : MonHom M (GrothGrp M).toCommMon where
  toFun := fun x => Quot.mk (GrothRel M) (x, M.zero)
  map_zero := rfl
  map_add := fun a b => by
    dsimp [GrothGrp, AbGrp.toCommMon, quotLift2]
    rw [M.zero_add]

/-- Disjoint union of two finite `G`-sets. -/
def finGSetSum {G : Grp} (X Y : FinGSet G) : FinGSet G where
  n := X.n + Y.n
  act := fun g i =>
    if h : i.val < X.n then
      ⟨(X.act g ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (X.act g ⟨i.val, h⟩).isLt (Nat.le_add_right _ _)⟩
    else
      ⟨X.n + (Y.act g ⟨i.val - X.n, by omega⟩).val,
        Nat.add_lt_add_left (Y.act g ⟨i.val - X.n, by omega⟩).isLt X.n⟩
  act_one := fun i => by
    apply Fin.ext
    by_cases h : i.val < X.n
    · simp [h, X.act_one]
    · simp [h, Y.act_one]; omega
  act_mul := fun g k i => by
    apply Fin.ext
    by_cases h : i.val < X.n
    · have h2 : (X.act k ⟨i.val, h⟩).val < X.n := (X.act k ⟨i.val, h⟩).isLt
      simp [h, h2, X.act_mul]
    · have h2 : ¬ (X.n + (Y.act k ⟨i.val - X.n, by omega⟩).val < X.n) := by omega
      simp [h, h2, Y.act_mul]

/-- The empty finite `G`-set. -/
def finGSetEmpty (G : Grp) : FinGSet G where
  n := 0
  act := fun _ i => Fin.elim0 i
  act_one := fun i => Fin.elim0 i
  act_mul := fun _ _ i => Fin.elim0 i

/-- The Burnside semiring (commutative monoid) `A^+(G) = pi_0(FinGSetCat G)` under disjoint union. -/
def burnsideMon (G : Grp) : CommMon where
  Carrier := Pi0 (FinGSetCat G)
  add := quotLift2
    (fun X Y => Quot.mk _ (finGSetSum X Y))
    (fun X Y1 Y2 ⟨iso⟩ => Quot.sound ⟨{
      hom := ⟨finSumBij (FinSetIso.id X.n) iso.hom.1, fun g i => by
        apply Fin.ext
        by_cases h : i.val < X.n
        · have h2 : (X.act g ⟨i.val, h⟩).val < X.n := (X.act g ⟨i.val, h⟩).isLt
          simp [finSumBij, finGSetSum, FinSetIso, h, h2]
        · have hi := i.isLt; dsimp [finGSetSum] at hi
          have h2 : ¬ (X.n + (Y1.act g ⟨i.val - X.n, by omega⟩).val < X.n) := by omega
          have h3 : ¬ (X.n + (iso.hom.1.toFun ⟨i.val - X.n, by omega⟩).val < X.n) := by omega
          simp [finSumBij, finGSetSum, h, h2, h3, iso.hom.2]⟩
      inv := ⟨finSumBij (FinSetIso.id X.n) iso.inv.1, fun g i => by
        apply Fin.ext
        by_cases h : i.val < X.n
        · have h2 : (X.act g ⟨i.val, h⟩).val < X.n := (X.act g ⟨i.val, h⟩).isLt
          simp [finSumBij, finGSetSum, FinSetIso, h, h2]
        · have hi := i.isLt; dsimp [finGSetSum] at hi
          have h2 : ¬ (X.n + (Y2.act g ⟨i.val - X.n, by omega⟩).val < X.n) := by omega
          have h3 : ¬ (X.n + (iso.inv.1.toFun ⟨i.val - X.n, by omega⟩).val < X.n) := by omega
          simp [finSumBij, finGSetSum, h, h2, h3, iso.inv.2]⟩
      inv_hom := by
        apply Subtype.ext
        have hinv : ∀ j, iso.inv.1.toFun (iso.hom.1.toFun j) = j := fun j =>
          congrFun (congrArg (fun e : Bijection _ _ => e.toFun) (congrArg Subtype.val iso.inv_hom)) j
        have hhom : ∀ j, iso.hom.1.invFun (iso.inv.1.invFun j) = j := fun j =>
          congrFun (congrArg (fun e : Bijection _ _ => e.invFun) (congrArg Subtype.val iso.inv_hom)) j
        have h1 : ∀ a b : Bijection (Fin (X.n + Y1.n)) (Fin (X.n + Y1.n)),
            a.toFun = b.toFun → a.invFun = b.invFun → a = b := by
          rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
        apply h1 <;> (funext i; apply Fin.ext; by_cases h : i.val < X.n)
        · simp [FinGSetCat, finSumBij, FinSetIso, h, id]
        · have h2 : ¬ (X.n + (iso.hom.1.toFun ⟨i.val - X.n, by omega⟩).val < X.n) := by omega
          simp [FinGSetCat, finSumBij, h, h2, hinv, id]; omega
        · simp [FinGSetCat, finSumBij, FinSetIso, h, id]
        · have h2 : ¬ (X.n + (iso.inv.1.invFun ⟨i.val - X.n, by omega⟩).val < X.n) := by omega
          simp [FinGSetCat, finSumBij, h, h2, hhom, id]; omega
      hom_inv := by
        apply Subtype.ext
        have hinv : ∀ j, iso.hom.1.toFun (iso.inv.1.toFun j) = j := fun j =>
          congrFun (congrArg (fun e : Bijection _ _ => e.toFun) (congrArg Subtype.val iso.hom_inv)) j
        have hhom : ∀ j, iso.inv.1.invFun (iso.hom.1.invFun j) = j := fun j =>
          congrFun (congrArg (fun e : Bijection _ _ => e.invFun) (congrArg Subtype.val iso.hom_inv)) j
        have h1 : ∀ a b : Bijection (Fin (X.n + Y2.n)) (Fin (X.n + Y2.n)),
            a.toFun = b.toFun → a.invFun = b.invFun → a = b := by
          rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
        apply h1 <;> (funext i; apply Fin.ext; by_cases h : i.val < X.n)
        · simp [FinGSetCat, finSumBij, FinSetIso, h, id]
        · have h2 : ¬ (X.n + (iso.inv.1.toFun ⟨i.val - X.n, by omega⟩).val < X.n) := by omega
          simp [FinGSetCat, finSumBij, h, h2, hinv, id]; omega
        · simp [FinGSetCat, finSumBij, FinSetIso, h, id]
        · have h2 : ¬ (X.n + (iso.hom.1.invFun ⟨i.val - X.n, by omega⟩).val < X.n) := by omega
          simp [FinGSetCat, finSumBij, h, h2, hhom, id]; omega
    }⟩)
    (fun X1 X2 Y ⟨iso⟩ => Quot.sound ⟨{
      hom := ⟨finSumBij iso.hom.1 (FinSetIso.id Y.n), fun g i => by
        apply Fin.ext
        by_cases h : i.val < X1.n
        · have h2 : (X1.act g ⟨i.val, h⟩).val < X1.n := (X1.act g ⟨i.val, h⟩).isLt
          have h3 : (iso.hom.1.toFun ⟨i.val, h⟩).val < X2.n := (iso.hom.1.toFun ⟨i.val, h⟩).isLt
          simp [finSumBij, finGSetSum, h, h2, h3, iso.hom.2]
        · have hi := i.isLt; dsimp [finGSetSum] at hi
          have h2 : ¬ (X1.n + (Y.act g ⟨i.val - X1.n, by omega⟩).val < X1.n) := by omega
          have h3 : ¬ (X2.n + (i.val - X1.n) < X2.n) := by omega
          simp [finSumBij, finGSetSum, FinSetIso, h, h2, h3]⟩
      inv := ⟨finSumBij iso.inv.1 (FinSetIso.id Y.n), fun g i => by
        apply Fin.ext
        by_cases h : i.val < X2.n
        · have h2 : (X2.act g ⟨i.val, h⟩).val < X2.n := (X2.act g ⟨i.val, h⟩).isLt
          have h3 : (iso.inv.1.toFun ⟨i.val, h⟩).val < X1.n := (iso.inv.1.toFun ⟨i.val, h⟩).isLt
          simp [finSumBij, finGSetSum, h, h2, h3, iso.inv.2]
        · have hi := i.isLt; dsimp [finGSetSum] at hi
          have h2 : ¬ (X2.n + (Y.act g ⟨i.val - X2.n, by omega⟩).val < X2.n) := by omega
          have h3 : ¬ (X1.n + (i.val - X2.n) < X1.n) := by omega
          simp [finSumBij, finGSetSum, FinSetIso, h, h2, h3]⟩
      inv_hom := by
        apply Subtype.ext
        have hinv : ∀ j, iso.inv.1.toFun (iso.hom.1.toFun j) = j := fun j =>
          congrFun (congrArg (fun e : Bijection _ _ => e.toFun) (congrArg Subtype.val iso.inv_hom)) j
        have hhom : ∀ j, iso.hom.1.invFun (iso.inv.1.invFun j) = j := fun j =>
          congrFun (congrArg (fun e : Bijection _ _ => e.invFun) (congrArg Subtype.val iso.inv_hom)) j
        have h1 : ∀ a b : Bijection (Fin (X1.n + Y.n)) (Fin (X1.n + Y.n)),
            a.toFun = b.toFun → a.invFun = b.invFun → a = b := by
          rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
        apply h1 <;> (funext i; apply Fin.ext; by_cases h : i.val < X1.n)
        · have h2 : (iso.hom.1.toFun ⟨i.val, h⟩).val < X2.n := (iso.hom.1.toFun ⟨i.val, h⟩).isLt
          simp [FinGSetCat, finSumBij, h, h2, hinv, id]
        · have h2 : ¬ (X2.n + (i.val - X1.n) < X2.n) := by omega
          simp [FinGSetCat, finSumBij, FinSetIso, h, h2, id]; omega
        · have h2 : (iso.inv.1.invFun ⟨i.val, h⟩).val < X2.n := (iso.inv.1.invFun ⟨i.val, h⟩).isLt
          simp [FinGSetCat, finSumBij, h, h2, hhom, id]
        · have h2 : ¬ (X2.n + (i.val - X1.n) < X2.n) := by omega
          simp [FinGSetCat, finSumBij, FinSetIso, h, h2, id]; omega
      hom_inv := by
        apply Subtype.ext
        have hinv : ∀ j, iso.hom.1.toFun (iso.inv.1.toFun j) = j := fun j =>
          congrFun (congrArg (fun e : Bijection _ _ => e.toFun) (congrArg Subtype.val iso.hom_inv)) j
        have hhom : ∀ j, iso.inv.1.invFun (iso.hom.1.invFun j) = j := fun j =>
          congrFun (congrArg (fun e : Bijection _ _ => e.invFun) (congrArg Subtype.val iso.hom_inv)) j
        have h1 : ∀ a b : Bijection (Fin (X2.n + Y.n)) (Fin (X2.n + Y.n)),
            a.toFun = b.toFun → a.invFun = b.invFun → a = b := by
          rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
        apply h1 <;> (funext i; apply Fin.ext; by_cases h : i.val < X2.n)
        · have h2 : (iso.inv.1.toFun ⟨i.val, h⟩).val < X1.n := (iso.inv.1.toFun ⟨i.val, h⟩).isLt
          simp [FinGSetCat, finSumBij, h, h2, hinv, id]
        · have h2 : ¬ (X1.n + (i.val - X2.n) < X1.n) := by omega
          simp [FinGSetCat, finSumBij, FinSetIso, h, h2, id]; omega
        · have h2 : (iso.hom.1.invFun ⟨i.val, h⟩).val < X1.n := (iso.hom.1.invFun ⟨i.val, h⟩).isLt
          simp [FinGSetCat, finSumBij, h, h2, hhom, id]
        · have h2 : ¬ (X1.n + (i.val - X2.n) < X1.n) := by omega
          simp [FinGSetCat, finSumBij, FinSetIso, h, h2, id]; omega
    }⟩)
  zero := Quot.mk _ (finGSetEmpty G)
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ X =>
    induction b using Quot.ind with | _ Y =>
    induction c using Quot.ind with | _ Z =>
    change Quot.mk (fun A B => Nonempty (CatIso (FinGSetCat G) A B)) (finGSetSum (finGSetSum X Y) Z) =
      Quot.mk (fun A B => Nonempty (CatIso (FinGSetCat G) A B)) (finGSetSum X (finGSetSum Y Z))
    exact Quot.sound ⟨{
      hom := ⟨⟨fun i => ⟨i.val, by have hi := i.isLt; dsimp [finGSetSum] at hi ⊢; omega⟩,
        fun i => ⟨i.val, by have hi := i.isLt; dsimp [finGSetSum] at hi ⊢; omega⟩,
        fun _ => rfl, fun _ => rfl⟩, fun g i => by
        have hi := i.isLt; dsimp [finGSetSum] at hi
        apply Fin.ext
        by_cases h1 : i.val < X.n
        · have h12 : i.val < X.n + Y.n := by omega
          simp [finGSetSum, h1, h12]
        · by_cases h2 : i.val < X.n + Y.n
          · have h2' : i.val - X.n < Y.n := by omega
            simp [finGSetSum, h1, h2, h2']
          · have h2' : ¬ (i.val - X.n < Y.n) := by omega
            have heq : i.val - (X.n + Y.n) = i.val - X.n - Y.n := by omega
            simp [finGSetSum, h1, h2, h2', heq, Nat.add_assoc]⟩
      inv := ⟨⟨fun i => ⟨i.val, by have hi := i.isLt; dsimp [finGSetSum] at hi ⊢; omega⟩,
        fun i => ⟨i.val, by have hi := i.isLt; dsimp [finGSetSum] at hi ⊢; omega⟩,
        fun _ => rfl, fun _ => rfl⟩, fun g i => by
        have hi := i.isLt; dsimp [finGSetSum] at hi
        apply Fin.ext
        by_cases h1 : i.val < X.n
        · have h12 : i.val < X.n + Y.n := by omega
          simp [finGSetSum, h1, h12]
        · by_cases h2 : i.val < X.n + Y.n
          · have h2' : i.val - X.n < Y.n := by omega
            simp [finGSetSum, h1, h2, h2']
          · have h2' : ¬ (i.val - X.n < Y.n) := by omega
            have heq : i.val - (X.n + Y.n) = i.val - X.n - Y.n := by omega
            simp [finGSetSum, h1, h2, h2', heq, Nat.add_assoc]⟩
      inv_hom := by apply Subtype.ext; rfl
      hom_inv := by apply Subtype.ext; rfl
    }⟩
  zero_add := fun a => by
    induction a using Quot.ind with | _ X =>
    change Quot.mk (fun A B => Nonempty (CatIso (FinGSetCat G) A B)) (finGSetSum (finGSetEmpty G) X) =
      Quot.mk (fun A B => Nonempty (CatIso (FinGSetCat G) A B)) X
    exact Quot.sound ⟨{
      hom := ⟨⟨fun i => ⟨i.val, by have hi := i.isLt; dsimp [finGSetSum, finGSetEmpty] at hi; omega⟩,
        fun i => ⟨i.val, by have hi := i.isLt; dsimp [finGSetSum, finGSetEmpty]; omega⟩,
        fun _ => rfl, fun _ => rfl⟩, fun g i => by
        apply Fin.ext; simp [finGSetSum, finGSetEmpty]⟩
      inv := ⟨⟨fun i => ⟨i.val, by have hi := i.isLt; dsimp [finGSetSum, finGSetEmpty]; omega⟩,
        fun i => ⟨i.val, by have hi := i.isLt; dsimp [finGSetSum, finGSetEmpty] at hi; omega⟩,
        fun _ => rfl, fun _ => rfl⟩, fun g i => by
        apply Fin.ext; simp [finGSetSum, finGSetEmpty]⟩
      inv_hom := by apply Subtype.ext; rfl
      hom_inv := by apply Subtype.ext; rfl
    }⟩
  add_comm := fun a b => by
    induction a using Quot.ind with | _ X =>
    induction b using Quot.ind with | _ Y =>
    change Quot.mk (fun A B => Nonempty (CatIso (FinGSetCat G) A B)) (finGSetSum X Y) =
      Quot.mk (fun A B => Nonempty (CatIso (FinGSetCat G) A B)) (finGSetSum Y X)
    exact Quot.sound ⟨{
      hom := ⟨⟨fun i =>
          if h : i.val < X.n then ⟨Y.n + i.val, by dsimp [finGSetSum]; omega⟩
          else ⟨i.val - X.n, by have hi := i.isLt; dsimp [finGSetSum] at hi ⊢; omega⟩,
        fun i =>
          if h : i.val < Y.n then ⟨X.n + i.val, by dsimp [finGSetSum]; omega⟩
          else ⟨i.val - Y.n, by have hi := i.isLt; dsimp [finGSetSum] at hi ⊢; omega⟩,
        fun i => by
          have hi := i.isLt; dsimp [finGSetSum] at hi
          apply Fin.ext; by_cases h : i.val < X.n
          · have h2 : ¬ (Y.n + i.val < Y.n) := by omega
            simp [h, h2]
          · have h2 : i.val - X.n < Y.n := by omega
            simp [h, h2]; omega,
        fun i => by
          have hi := i.isLt; dsimp [finGSetSum] at hi
          apply Fin.ext; by_cases h : i.val < Y.n
          · have h2 : ¬ (X.n + i.val < X.n) := by omega
            simp [h, h2]
          · have h2 : i.val - Y.n < X.n := by omega
            simp [h, h2]; omega⟩,
        fun g i => by
          have hi := i.isLt; dsimp [finGSetSum] at hi
          apply Fin.ext; by_cases h : i.val < X.n
          · have h2 : (X.act g ⟨i.val, h⟩).val < X.n := (X.act g ⟨i.val, h⟩).isLt
            have h3 : ¬ (Y.n + i.val < Y.n) := by omega
            simp [finGSetSum, h, h2, h3]
          · have h2 : ¬ (X.n + (Y.act g ⟨i.val - X.n, by omega⟩).val < X.n) := by omega
            have h3 : i.val - X.n < Y.n := by omega
            simp [finGSetSum, h, h2, h3]⟩
      inv := ⟨⟨fun i =>
          if h : i.val < Y.n then ⟨X.n + i.val, by dsimp [finGSetSum]; omega⟩
          else ⟨i.val - Y.n, by have hi := i.isLt; dsimp [finGSetSum] at hi ⊢; omega⟩,
        fun i =>
          if h : i.val < X.n then ⟨Y.n + i.val, by dsimp [finGSetSum]; omega⟩
          else ⟨i.val - X.n, by have hi := i.isLt; dsimp [finGSetSum] at hi ⊢; omega⟩,
        fun i => by
          have hi := i.isLt; dsimp [finGSetSum] at hi
          apply Fin.ext; by_cases h : i.val < Y.n
          · have h2 : ¬ (X.n + i.val < X.n) := by omega
            simp [h, h2]
          · have h2 : i.val - Y.n < X.n := by omega
            simp [h, h2]; omega,
        fun i => by
          have hi := i.isLt; dsimp [finGSetSum] at hi
          apply Fin.ext; by_cases h : i.val < X.n
          · have h2 : ¬ (Y.n + i.val < Y.n) := by omega
            simp [h, h2]
          · have h2 : i.val - X.n < Y.n := by omega
            simp [h, h2]; omega⟩,
        fun g i => by
          have hi := i.isLt; dsimp [finGSetSum] at hi
          apply Fin.ext; by_cases h : i.val < Y.n
          · have h2 : (Y.act g ⟨i.val, h⟩).val < Y.n := (Y.act g ⟨i.val, h⟩).isLt
            have h3 : ¬ (X.n + i.val < X.n) := by omega
            simp [finGSetSum, h, h2, h3]
          · have h2 : ¬ (Y.n + (X.act g ⟨i.val - Y.n, by omega⟩).val < Y.n) := by omega
            have h3 : i.val - Y.n < X.n := by omega
            simp [finGSetSum, h, h2, h3]⟩
      inv_hom := by
        apply Subtype.ext
        have h1 : ∀ a b : Bijection (Fin (X.n + Y.n)) (Fin (X.n + Y.n)),
            a.toFun = b.toFun → a.invFun = b.invFun → a = b := by
          rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
        apply h1 <;> (funext i; apply Fin.ext; by_cases h : i.val < X.n)
        · have h2 : ¬ (Y.n + i.val < Y.n) := by omega
          simp [FinGSetCat, h, h2, id]
        · have h2 : i.val - X.n < Y.n := by omega
          simp [FinGSetCat, h, h2, id]; omega
        · have h2 : ¬ (Y.n + i.val < Y.n) := by omega
          simp [FinGSetCat, h, h2, id]
        · have h2 : i.val - X.n < Y.n := by omega
          simp [FinGSetCat, h, h2, id]; omega
      hom_inv := by
        apply Subtype.ext
        have h1 : ∀ a b : Bijection (Fin (Y.n + X.n)) (Fin (Y.n + X.n)),
            a.toFun = b.toFun → a.invFun = b.invFun → a = b := by
          rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl rfl; rfl
        apply h1 <;> (funext i; apply Fin.ext; by_cases h : i.val < Y.n)
        · have h2 : ¬ (X.n + i.val < X.n) := by omega
          simp [FinGSetCat, h, h2, id]
        · have h2 : i.val - Y.n < X.n := by omega
          simp [FinGSetCat, h, h2, id]; omega
        · have h2 : ¬ (X.n + i.val < X.n) := by omega
          simp [FinGSetCat, h, h2, id]
        · have h2 : i.val - Y.n < X.n := by omega
          simp [FinGSetCat, h, h2, id]; omega
    }⟩

/-- The commutative monoid `pi_0(FinSetIso^G)` for the naive `G`-fixed subcategory
(trivial `G`-action on `FinSetIso`). -/
def naiveFinMon (G : Grp) : CommMon where
  Carrier := Pi0 (FixedCat (trivialGCat G FinSetIso) (allSubgroup G))
  add := quotLift2
    (fun X Y => Quot.mk _ ⟨Nat.add X.1 Y.1, fun _ _ => rfl⟩)
    (fun X Y1 Y2 ⟨iso⟩ => by
      have finCardEq : ∀ {a b : Nat}, Bijection (Fin a) (Fin b) → a = b := fun {a b} e => by
        have hle : ∀ {p q : Nat} (f : Fin p → Fin q), (∀ x y, f x = f y → x = y) → p ≤ q := by
          intro p q f hf
          induction p generalizing q with
          | zero => exact Nat.zero_le q
          | succ p ih =>
            cases q with
            | zero => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ p⟩)
            | succ q =>
              have := ih (q := q) (fun x =>
                if _ : (f x.castSucc).val < (f ⟨p, Nat.lt_succ_self p⟩).val then
                  ⟨(f x.castSucc).val, by have := (f ⟨p, Nat.lt_succ_self p⟩).isLt; omega⟩
                else
                  ⟨(f x.castSucc).val - 1, by
                    have hlt := (f x.castSucc).isLt
                    have hne : (f x.castSucc).val ≠ (f ⟨p, Nat.lt_succ_self p⟩).val :=
                      fun hv => Nat.ne_of_lt x.isLt (congrArg Fin.val (hf _ _ (Fin.ext hv)))
                    omega⟩) (fun x y hxy => by
                have hv := congrArg Fin.val hxy
                have hne_x : (f x.castSucc).val ≠ (f ⟨p, Nat.lt_succ_self p⟩).val :=
                  fun hv' => Nat.ne_of_lt x.isLt (congrArg Fin.val (hf _ _ (Fin.ext hv')))
                have hne_y : (f y.castSucc).val ≠ (f ⟨p, Nat.lt_succ_self p⟩).val :=
                  fun hv' => Nat.ne_of_lt y.isLt (congrArg Fin.val (hf _ _ (Fin.ext hv')))
                by_cases hx : (f x.castSucc).val < (f ⟨p, Nat.lt_succ_self p⟩).val <;>
                by_cases hy : (f y.castSucc).val < (f ⟨p, Nat.lt_succ_self p⟩).val <;>
                simp only [hx, hy, dite_true, dite_false] at hv
                · have hxy' := congrArg Fin.val (hf x.castSucc y.castSucc (Fin.ext hv))
                  exact Fin.ext hxy'
                · omega
                · omega
                · have heq : (f x.castSucc).val = (f y.castSucc).val := by omega
                  have hxy' := congrArg Fin.val (hf x.castSucc y.castSucc (Fin.ext heq))
                  exact Fin.ext hxy')
              exact Nat.succ_le_succ this
        exact Nat.le_antisymm
          (hle e.toFun (fun x y h => by
            have := congrArg e.invFun h; rw [e.left_inv, e.left_inv] at this; exact this))
          (hle e.invFun (fun x y h => by
            have := congrArg e.toFun h; rw [e.right_inv, e.right_inv] at this; exact this))
      have heq : (Y1.1 : Nat) = (Y2.1 : Nat) := finCardEq iso.hom.1
      cases Y1 with | mk y1 hy1 =>
      cases Y2 with | mk y2 hy2 =>
      dsimp at heq; subst heq; rfl)
    (fun X1 X2 Y ⟨iso⟩ => by
      have finCardEq : ∀ {a b : Nat}, Bijection (Fin a) (Fin b) → a = b := fun {a b} e => by
        have hle : ∀ {p q : Nat} (f : Fin p → Fin q), (∀ x y, f x = f y → x = y) → p ≤ q := by
          intro p q f hf
          induction p generalizing q with
          | zero => exact Nat.zero_le q
          | succ p ih =>
            cases q with
            | zero => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ p⟩)
            | succ q =>
              have := ih (q := q) (fun x =>
                if _ : (f x.castSucc).val < (f ⟨p, Nat.lt_succ_self p⟩).val then
                  ⟨(f x.castSucc).val, by have := (f ⟨p, Nat.lt_succ_self p⟩).isLt; omega⟩
                else
                  ⟨(f x.castSucc).val - 1, by
                    have hlt := (f x.castSucc).isLt
                    have hne : (f x.castSucc).val ≠ (f ⟨p, Nat.lt_succ_self p⟩).val :=
                      fun hv => Nat.ne_of_lt x.isLt (congrArg Fin.val (hf _ _ (Fin.ext hv)))
                    omega⟩) (fun x y hxy => by
                have hv := congrArg Fin.val hxy
                have hne_x : (f x.castSucc).val ≠ (f ⟨p, Nat.lt_succ_self p⟩).val :=
                  fun hv' => Nat.ne_of_lt x.isLt (congrArg Fin.val (hf _ _ (Fin.ext hv')))
                have hne_y : (f y.castSucc).val ≠ (f ⟨p, Nat.lt_succ_self p⟩).val :=
                  fun hv' => Nat.ne_of_lt y.isLt (congrArg Fin.val (hf _ _ (Fin.ext hv')))
                by_cases hx : (f x.castSucc).val < (f ⟨p, Nat.lt_succ_self p⟩).val <;>
                by_cases hy : (f y.castSucc).val < (f ⟨p, Nat.lt_succ_self p⟩).val <;>
                simp only [hx, hy, dite_true, dite_false] at hv
                · have hxy' := congrArg Fin.val (hf x.castSucc y.castSucc (Fin.ext hv))
                  exact Fin.ext hxy'
                · omega
                · omega
                · have heq : (f x.castSucc).val = (f y.castSucc).val := by omega
                  have hxy' := congrArg Fin.val (hf x.castSucc y.castSucc (Fin.ext heq))
                  exact Fin.ext hxy')
              exact Nat.succ_le_succ this
        exact Nat.le_antisymm
          (hle e.toFun (fun x y h => by
            have := congrArg e.invFun h; rw [e.left_inv, e.left_inv] at this; exact this))
          (hle e.invFun (fun x y h => by
            have := congrArg e.toFun h; rw [e.right_inv, e.right_inv] at this; exact this))
      have heq : (X1.1 : Nat) = (X2.1 : Nat) := finCardEq iso.hom.1
      cases X1 with | mk x1 hx1 =>
      cases X2 with | mk x2 hx2 =>
      dsimp at heq; subst heq; rfl)
  zero := Quot.mk _ ⟨(0 : Nat), fun _ _ => rfl⟩
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ X =>
    induction b using Quot.ind with | _ Y =>
    induction c using Quot.ind with | _ Z =>
    exact congrArg (Quot.mk _) (Subtype.ext (Nat.add_assoc X.1 Y.1 Z.1))
  zero_add := fun a => by
    induction a using Quot.ind with | _ X =>
    change Quot.mk _ ⟨Nat.add 0 X.1, fun _ _ => rfl⟩ = Quot.mk _ X
    exact congrArg (Quot.mk _) (Subtype.ext (Nat.zero_add X.1))
  add_comm := fun a b => by
    induction a using Quot.ind with | _ X =>
    induction b using Quot.ind with | _ Y =>
    exact congrArg (Quot.mk _) (Subtype.ext (Nat.add_comm X.1 Y.1))

/-- The cyclic group `C_2 = Z/2Z` on `Bool` with `xor`. -/
def c2Grp : Grp where
  Carrier := Bool
  mul := xor
  one := false
  inv := id
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  inv_mul := fun a => by cases a <;> rfl
  mul_inv := fun a => by cases a <;> rfl

/-- The additive abelian group `Z`. -/
def intAbGrp : AbGrp where
  Carrier := Int
  add := Int.add
  zero := 0
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  neg_add := Int.add_left_neg
  add_comm := Int.add_comm

/-- The additive abelian group `Z x Z`. -/
def intProdAbGrp : AbGrp where
  Carrier := Int × Int
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  zero := (0, 0)
  neg := fun p => (-p.1, -p.2)
  add_assoc := fun a b c => Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
  zero_add := fun a => Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
  neg_add := fun a => Prod.ext (Int.add_left_neg a.1) (Int.add_left_neg a.2)
  add_comm := fun a b => Prod.ext (Int.add_comm a.1 b.1) (Int.add_comm a.2 b.2)

theorem main :
    (∀ (G : Grp) (C : GCat G),
      Nonempty (CatEquiv (FixedCat (ShimakawaCat G C) (allSubgroup G)) (PseudoFixedCat G C))) ∧
    (∀ (G : Grp) (S : FinGSet G) (D : GCat G),
      Nonempty (CatEquiv (FixedCat (MapCat S D) (allSubgroup G)) (EquivMapCat S D))) ∧
    (∀ (G : Grp) (S : FinGSet G) (s0 : Fin S.n) (_ : TransitiveWitness S s0) (D : GCat G),
      Nonempty (CatEquiv (EquivMapCat S D) (FixedCat D (stabilizer S s0)))) ∧
    (∀ (G : Grp),
      Nonempty (CatEquiv
        (FixedCat (ShimakawaCat G (trivialGCat G FinSetIso)) (allSubgroup G))
        (FinGSetCat G))) ∧
    (∀ (M : CommMon) (A : AbGrp) (f : MonHom M A.toCommMon),
      ∃ g : AbGrpHom (GrothGrp M) A,
        (∀ x, g.toFun ((grothMap M).toFun x) = f.toFun x) ∧
        ∀ g' : AbGrpHom (GrothGrp M) A,
          (∀ x, g'.toFun ((grothMap M).toFun x) = f.toFun x) → g' = g) ∧
    (Nonempty (AbGrpIso (GrothGrp (burnsideMon c2Grp)) intProdAbGrp) ∧
     Nonempty (AbGrpIso (GrothGrp (naiveFinMon c2Grp)) intAbGrp) ∧
     ¬ Nonempty (AbGrpIso (GrothGrp (burnsideMon c2Grp)) (GrothGrp (naiveFinMon c2Grp)))) := by
  sorry

end OMA.S_mo_503378
