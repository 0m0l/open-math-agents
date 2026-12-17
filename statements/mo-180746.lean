import Mathlib.Logic.Basic

/-!
# Stable $(n,1)$-Categories: Collapse of Literal Stability and the 2-Abelian Prototype $\mathbf{Pic}$

Formalization of MathOverflow 180746 (*What is a stable $(n,1)$-category?*):

1. **Literal Stability Collapse for $(1,1)$-Categories**:
   In any pointed 1-category $\mathcal{C}$ with pullbacks defining loop objects
   $\Omega X = 0 \times_X 0$, every $\Omega X$ is isomorphic to $0$; hence if $\Omega$
   is essentially surjective (in particular, an equivalence), every object of $\mathcal{C}$
   is isomorphic to $0$.

2. **Literal Stability Collapse for $(2,1)$-Categories**:
   In any pointed $(2,1)$-category $\mathcal{C}$ with homotopy loop objects $\Omega X$
   (characterized by $\mathrm{Hom}(A, \Omega X) \simeq \Omega(\mathrm{Hom}(A, X), 0)$),
   every $\mathrm{Hom}(A, \Omega X)$ is discrete and $\Omega^2 X \simeq 0$; hence if $\Omega$
   is essentially surjective, every object of $\mathcal{C}$ is equivalent to $0$.

3. **The 2-Abelian / Truncated-Stable Prototype $\mathbf{Pic}$ of Strict Picard Groupoids**:
   Modeled via Deligne's 2-term complexes $P = (P_1 \xrightarrow{\partial} P_0)$ of abelian groups:
   - $\mathbf{Pic}$ is a pointed $(2,1)$-category self-enriched in Picard groupoids
     ($\mathrm{Hom}_{\mathbf{Pic}}(P, Q) \simeq \mathrm{Gpd}([P, Q])$), with 2-biproducts
     $P \oplus Q$, strict 2-kernels $\mathrm{ker}(f)$, and strict 2-cokernels $\mathrm{coker}(f)$.
   - Truncated stability: $\Omega P = \mathrm{ker}(0 \to P)$ is a homotopy loop object,
     $\Omega^2 P \simeq 0$, $\Sigma^2 P \simeq 0$, $\Sigma \dashv \Omega$ is a $(2,1)$-adjunction
     restricting to weak equivalences on $0$-truncated and $1$-connected objects, and every $P$
     sits in a canonical Postnikov fiber-cofiber sequence $\Sigma\Omega P \to P \to \Omega\Sigma P$.
   - Dupont–Vitale 2-abelian exactness: 6-term $\pi_1/\pi_0$ exact sequences for $\mathrm{ker}(f)$
     and $\mathrm{coker}(f)$; whenever $\mathrm{ker}(f)$ is weakly trivial,
     $P \to \mathrm{ker}(\mathrm{coker}(f))$ is a weak equivalence; whenever $\mathrm{coker}(f)$
     is weakly trivial, $\mathrm{coker}(\mathrm{ker}(f)) \to Q$ is a weak equivalence.
   - Non-triviality and separation from 1-abelian categories: $\mathbb{Z}[0]$ and $\mathbb{Z}[1]$
     are non-trivial, and on $f : \mathbb{Z}[0] \to 0$ we have $\mathrm{coker}(\mathrm{ker}(f))$
     weakly trivial while $\mathrm{ker}(\mathrm{coker}(f))$ is not.
-/

namespace OMA.S_mo_180746

universe u v w

/-! ### Part 1: Pointed 1-Categories and Pullback Loop Objects -/

/-- A 1-category with objects in `Type u` and morphisms in `Type v`. -/
structure Cat1 where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- An isomorphism in a 1-category. -/
structure Iso1 (C : Cat1.{u}) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id Y
  inv_hom : C.comp inv hom = C.id X

/-- A pointed 1-category with a zero object. -/
structure PointedCat1 extends Cat1.{u} where
  zero : Obj
  toZero : ∀ X, Hom X zero
  toZero_uniq : ∀ {X} (f : Hom X zero), f = toZero X
  fromZero : ∀ X, Hom zero X
  fromZero_uniq : ∀ {X} (f : Hom zero X), f = fromZero X

/-- Universal property of a pullback square in a 1-category. -/
structure IsPullback1 (C : Cat1.{u}) {X Y Z W : C.Obj}
    (f : C.Hom Y Z) (g : C.Hom W Z) (p1 : C.Hom X Y) (p2 : C.Hom X W) : Prop where
  comm : C.comp f p1 = C.comp g p2
  universal : ∀ {A : C.Obj} (a : C.Hom A Y) (b : C.Hom A W),
    C.comp f a = C.comp g b →
    ∃ u : C.Hom A X,
      (C.comp p1 u = a ∧ C.comp p2 u = b) ∧
      ∀ u' : C.Hom A X, C.comp p1 u' = a → C.comp p2 u' = b → u' = u

/-- `L` is a loop object `Ω X = 0 ×_X 0` in a pointed 1-category. -/
def IsLoopObj1 (C : PointedCat1.{u}) (X L : C.Obj) : Prop :=
  IsPullback1 C.toCat1 (C.fromZero X) (C.fromZero X) (C.toZero L) (C.toZero L)

/-- Essential surjectivity of an object assignment on a 1-category. -/
def IsEssSurj1 (C : Cat1.{u}) (F : C.Obj → C.Obj) : Prop :=
  ∀ Y : C.Obj, ∃ X : C.Obj, Nonempty (Iso1 C (F X) Y)

/-! ### Part 2: Groupoids, Pointed $(2,1)$-Categories, and Homotopy Loops -/

/-- A 1-groupoid: a 1-category in which every morphism has a two-sided inverse. -/
structure Groupoid where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  inv : ∀ {X Y}, Hom X Y → Hom Y X
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  inv_comp : ∀ {X Y} (f : Hom X Y), comp (inv f) f = id X
  comp_inv : ∀ {X Y} (f : Hom X Y), comp f (inv f) = id Y

/-- A functor between groupoids. -/
structure GpdFunctor (G : Groupoid.{u}) (H : Groupoid.{v}) where
  obj : G.Obj → H.Obj
  map : ∀ {x y : G.Obj}, G.Hom x y → H.Hom (obj x) (obj y)
  map_id : ∀ x : G.Obj, map (G.id x) = H.id (obj x)
  map_comp : ∀ {x y z : G.Obj} (g : G.Hom y z) (f : G.Hom x y),
    map (G.comp g f) = H.comp (map g) (map f)

/-- A functor of groupoids is an equivalence (fully faithful and essentially surjective). -/
structure IsGpdEquiv {G : Groupoid.{u}} {H : Groupoid.{v}} (F : GpdFunctor G H) : Prop where
  full_faithful : ∀ {x y : G.Obj} (β : H.Hom (F.obj x) (F.obj y)),
    ∃ α : G.Hom x y, F.map α = β ∧ ∀ α' : G.Hom x y, F.map α' = β → α' = α
  ess_surj : ∀ y : H.Obj, ∃ x : G.Obj, Nonempty (H.Hom (F.obj x) y)

/-- A groupoid is discrete (0-truncated) if parallel morphisms are equal. -/
def IsDiscreteGpd (G : Groupoid.{u}) : Prop :=
  ∀ {x y : G.Obj} (α β : G.Hom x y), α = β

/-- A groupoid is contractible ((-2)-truncated) if it is inhabited with unique morphisms. -/
def IsContractibleGpd (G : Groupoid.{u}) : Prop :=
  Nonempty G.Obj ∧ ∀ x y : G.Obj, ∃ α : G.Hom x y, ∀ β : G.Hom x y, β = α

/-- The loop groupoid `Ω(G, x0)` of a pointed 1-groupoid. -/
def loopGpd (G : Groupoid.{u}) (x0 : G.Obj) : Groupoid.{u} where
  Obj := G.Hom x0 x0
  Hom := fun α β => ULift.{u} (PLift (α = β))
  id := fun _ => ⟨⟨rfl⟩⟩
  comp := fun h1 h2 => ⟨⟨h2.down.down.trans h1.down.down⟩⟩
  inv := fun h => ⟨⟨h.down.down.symm⟩⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  inv_comp := fun _ => rfl
  comp_inv := fun _ => rfl

/-- Product of two groupoids. -/
def prodGpd (G : Groupoid.{u}) (H : Groupoid.{v}) : Groupoid.{max u v} where
  Obj := G.Obj × H.Obj
  Hom := fun x y => G.Hom x.1 y.1 × H.Hom x.2 y.2
  id := fun x => (G.id x.1, H.id x.2)
  comp := fun g f => (G.comp g.1 f.1, H.comp g.2 f.2)
  inv := fun f => (G.inv f.1, H.inv f.2)
  id_comp := fun f => Prod.ext (G.id_comp f.1) (H.id_comp f.2)
  comp_id := fun f => Prod.ext (G.comp_id f.1) (H.comp_id f.2)
  comp_assoc := fun h g f => Prod.ext (G.comp_assoc h.1 g.1 f.1) (H.comp_assoc h.2 g.2 f.2)
  inv_comp := fun f => Prod.ext (G.inv_comp f.1) (H.inv_comp f.2)
  comp_inv := fun f => Prod.ext (G.comp_inv f.1) (H.comp_inv f.2)

/-- A strict $(2,1)$-category (category enriched in 1-groupoids). -/
structure Cat21 where
  Obj : Type (u + 1)
  Hom : Obj → Obj → Groupoid.{u}
  id1 : ∀ X, (Hom X X).Obj
  comp1 : ∀ {X Y Z}, (Hom Y Z).Obj → (Hom X Y).Obj → (Hom X Z).Obj
  comp2 : ∀ {X Y Z} {g1 g2 : (Hom Y Z).Obj} {f1 f2 : (Hom X Y).Obj},
    (Hom Y Z).Hom g1 g2 → (Hom X Y).Hom f1 f2 → (Hom X Z).Hom (comp1 g1 f1) (comp1 g2 f2)
  id1_comp1 : ∀ {X Y} (f : (Hom X Y).Obj), comp1 (id1 Y) f = f
  comp1_id1 : ∀ {X Y} (f : (Hom X Y).Obj), comp1 f (id1 X) = f
  comp1_assoc : ∀ {W X Y Z} (h : (Hom Y Z).Obj) (g : (Hom X Y).Obj) (f : (Hom W X).Obj),
    comp1 (comp1 h g) f = comp1 h (comp1 g f)
  comp2_id : ∀ {X Y Z} (g : (Hom Y Z).Obj) (f : (Hom X Y).Obj),
    comp2 ((Hom Y Z).id g) ((Hom X Y).id f) = (Hom X Z).id (comp1 g f)
  comp2_interchange : ∀ {X Y Z} {g1 g2 g3 : (Hom Y Z).Obj} {f1 f2 f3 : (Hom X Y).Obj}
    (β2 : (Hom Y Z).Hom g2 g3) (β1 : (Hom Y Z).Hom g1 g2)
    (α2 : (Hom X Y).Hom f2 f3) (α1 : (Hom X Y).Hom f1 f2),
    comp2 ((Hom Y Z).comp β2 β1) ((Hom X Y).comp α2 α1) =
      (Hom X Z).comp (comp2 β2 α2) (comp2 β1 α1)
  id1_comp2 : ∀ {X Y} {f1 f2 : (Hom X Y).Obj} (α : (Hom X Y).Hom f1 f2),
    HEq (comp2 ((Hom Y Y).id (id1 Y)) α) α
  comp2_assoc : ∀ {W X Y Z} {h1 h2 : (Hom Y Z).Obj} {g1 g2 : (Hom X Y).Obj} {f1 f2 : (Hom W X).Obj}
    (γ : (Hom Y Z).Hom h1 h2) (β : (Hom X Y).Hom g1 g2) (α : (Hom W X).Hom f1 f2),
    HEq (comp2 (comp2 γ β) α) (comp2 γ (comp2 β α))

/-- An equivalence between two objects in a $(2,1)$-category. -/
structure Equiv21 (C : Cat21.{u}) (X Y : C.Obj) where
  toFun : (C.Hom X Y).Obj
  invFun : (C.Hom Y X).Obj
  leftInv : (C.Hom X X).Hom (C.comp1 invFun toFun) (C.id1 X)
  rightInv : (C.Hom Y Y).Hom (C.comp1 toFun invFun) (C.id1 Y)

/-- A pointed $(2,1)$-category with a bi-zero object. -/
structure PointedCat21 extends Cat21.{u} where
  zero : Obj
  toZero : ∀ X, (Hom X zero).Obj
  fromZero : ∀ X, (Hom zero X).Obj
  homToZero_contr : ∀ X, IsContractibleGpd (Hom X zero)
  homFromZero_contr : ∀ X, IsContractibleGpd (Hom zero X)

/-- The canonical zero 1-morphism `X → 0 → Y` in a pointed $(2,1)$-category. -/
def zeroMor21 (C : PointedCat21.{u}) (X Y : C.Obj) : (C.Hom X Y).Obj :=
  C.comp1 (C.fromZero Y) (C.toZero X)

/-- `L` is a homotopy loop object `Ω X` in a pointed $(2,1)$-category. -/
def IsHomotopyLoop21 (C : PointedCat21.{u}) (X L : C.Obj) : Prop :=
  ∀ A : C.Obj, ∃ F : GpdFunctor (C.Hom A L) (loopGpd (C.Hom A X) (zeroMor21 C A X)),
    IsGpdEquiv F

/-- Essential surjectivity of an object assignment on a $(2,1)$-category. -/
def IsEssSurj21 (C : Cat21.{u}) (F : C.Obj → C.Obj) : Prop :=
  ∀ Y : C.Obj, ∃ X : C.Obj, Nonempty (Equiv21 C (F X) Y)

/-! ### Part 3: Abelian Groups and the $(2,1)$-Category $\mathbf{Pic}$ of Strict Picard Groupoids -/

/-- An abelian group. -/
structure AbGroup where
  Carrier : Type u
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (G : AbGroup.{u}) (H : AbGroup.{v}) where
  toFun : G.Carrier → H.Carrier
  map_add : ∀ x y, toFun (G.add x y) = H.add (toFun x) (toFun y)

/-- Bijectivity (isomorphism) of an abelian group homomorphism. -/
def IsAbIso {G : AbGroup.{u}} {H : AbGroup.{v}} (f : AbHom G H) : Prop :=
  (∀ x y, f.toFun x = f.toFun y → x = y) ∧ (∀ y, ∃ x, f.toFun x = y)

/-- Exactness of `A → B → C` at `B`. -/
def IsExactAt {A : AbGroup.{u}} {B : AbGroup.{v}} {C : AbGroup.{w}}
    (f : AbHom A B) (g : AbHom B C) : Prop :=
  (∀ a, g.toFun (f.toFun a) = C.zero) ∧ (∀ b, g.toFun b = C.zero → ∃ a, f.toFun a = b)

/-- The trivial abelian group. -/
def zeroAb : AbGroup.{u} where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  add_left_neg := fun _ => rfl

/-- The additive abelian group of integers. -/
def intAb : AbGroup.{0} where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg

/-- Direct product of two abelian groups. -/
def prodAb (G : AbGroup.{u}) (H : AbGroup.{v}) : AbGroup.{max u v} where
  Carrier := G.Carrier × H.Carrier
  zero := (G.zero, H.zero)
  add := fun x y => (G.add x.1 y.1, H.add x.2 y.2)
  neg := fun x => (G.neg x.1, H.neg x.2)
  add_assoc := fun x y z => Prod.ext (G.add_assoc x.1 y.1 z.1) (H.add_assoc x.2 y.2 z.2)
  zero_add := fun x => Prod.ext (G.zero_add x.1) (H.zero_add x.2)
  add_comm := fun x y => Prod.ext (G.add_comm x.1 y.1) (H.add_comm x.2 y.2)
  add_left_neg := fun x => Prod.ext (G.add_left_neg x.1) (H.add_left_neg x.2)

/-- Strict Picard groupoid, modeled via Deligne's 2-term complex `obj1 → obj0`. -/
structure PicObj where
  obj1 : AbGroup.{u}
  obj0 : AbGroup.{u}
  d : AbHom obj1 obj0

/-- A 1-morphism of strict Picard groupoids (chain map of 2-term complexes). -/
structure PicHom (P Q : PicObj.{u}) where
  f1 : AbHom P.obj1 Q.obj1
  f0 : AbHom P.obj0 Q.obj0
  comm : ∀ a, f0.toFun (P.d.toFun a) = Q.d.toFun (f1.toFun a)

/-- A 2-morphism between 1-morphisms of strict Picard groupoids (chain homotopy). -/
structure Pic2Cell {P Q : PicObj.{u}} (f g : PicHom P Q) where
  h : AbHom P.obj0 Q.obj1
  cond0 : ∀ x, Q.obj0.add (f.f0.toFun x) (Q.d.toFun (h.toFun x)) = g.f0.toFun x
  cond1 : ∀ a, Q.obj1.add (f.f1.toFun a) (h.toFun (P.d.toFun a)) = g.f1.toFun a

/-- The underlying 1-groupoid of a strict Picard groupoid `P = (P_1 → P_0)`. -/
def picToGpd (P : PicObj.{u}) : Groupoid.{u} where
  Obj := P.obj0.Carrier
  Hom := fun x y => { a : P.obj1.Carrier // P.obj0.add x (P.d.toFun a) = y }
  id := fun x =>
    ⟨P.obj1.zero, by
      have h0 : P.d.toFun P.obj1.zero = P.obj0.zero := by
        have h := P.d.map_add P.obj1.zero P.obj1.zero
        rw [P.obj1.zero_add] at h
        have h2 := congrArg (P.obj0.add (P.obj0.neg (P.d.toFun P.obj1.zero))) h
        rw [P.obj0.add_left_neg, ← P.obj0.add_assoc, P.obj0.add_left_neg, P.obj0.zero_add] at h2
        exact h2.symm
      rw [h0, P.obj0.add_comm, P.obj0.zero_add]⟩
  comp := fun b a =>
    ⟨P.obj1.add a.1 b.1, by rw [P.d.map_add, ← P.obj0.add_assoc, a.2, b.2]⟩
  inv := fun a =>
    ⟨P.obj1.neg a.1, by
      have h0 : P.d.toFun P.obj1.zero = P.obj0.zero := by
        have h := P.d.map_add P.obj1.zero P.obj1.zero
        rw [P.obj1.zero_add] at h
        have h2 := congrArg (P.obj0.add (P.obj0.neg (P.d.toFun P.obj1.zero))) h
        rw [P.obj0.add_left_neg, ← P.obj0.add_assoc, P.obj0.add_left_neg, P.obj0.zero_add] at h2
        exact h2.symm
      calc P.obj0.add _ (P.d.toFun (P.obj1.neg a.1))
        _ = P.obj0.add (P.obj0.add _ (P.d.toFun a.1)) (P.d.toFun (P.obj1.neg a.1)) := by
          exact congrArg (fun t => P.obj0.add t _) a.2.symm
        _ = _ := by
          rw [P.obj0.add_assoc, ← P.d.map_add, P.obj1.add_comm a.1, P.obj1.add_left_neg,
              h0, P.obj0.add_comm _ P.obj0.zero, P.obj0.zero_add]⟩
  id_comp := fun a => Subtype.ext (by dsimp only; rw [P.obj1.add_comm, P.obj1.zero_add])
  comp_id := fun a => Subtype.ext (by dsimp only; exact P.obj1.zero_add a.1)
  comp_assoc := fun c b a => Subtype.ext (by dsimp only; exact (P.obj1.add_assoc a.1 b.1 c.1).symm)
  inv_comp := fun a => Subtype.ext (by dsimp only; rw [P.obj1.add_comm, P.obj1.add_left_neg])
  comp_inv := fun a => Subtype.ext (by dsimp only; exact P.obj1.add_left_neg a.1)

/-- Pointwise abelian group of `AbHom G H`. -/
def homAb (G H : AbGroup.{u}) : AbGroup.{u} where
  Carrier := AbHom G H
  zero := ⟨fun _ => H.zero, fun _ _ => (H.zero_add H.zero).symm⟩
  add := fun f g =>
    ⟨fun x => H.add (f.toFun x) (g.toFun x),
     fun x y => by
       rw [f.map_add, g.map_add, H.add_assoc, H.add_assoc]
       apply congrArg (H.add (f.toFun x))
       rw [← H.add_assoc, H.add_comm (f.toFun y), H.add_assoc]⟩
  neg := fun f =>
    ⟨fun x => H.neg (f.toFun x),
     fun x y => by
       rw [f.map_add]
       have h1 : H.add (H.neg (H.add (f.toFun x) (f.toFun y))) (H.add (f.toFun x) (f.toFun y)) = H.zero :=
         H.add_left_neg _
       have h2 : H.add (H.add (H.neg (f.toFun x)) (H.neg (f.toFun y))) (H.add (f.toFun x) (f.toFun y)) = H.zero := by
         rw [H.add_assoc, ← H.add_assoc (H.neg (f.toFun y)), H.add_comm (H.neg (f.toFun y)) (f.toFun x),
             H.add_assoc (f.toFun x), H.add_left_neg, H.add_comm (f.toFun x) H.zero, H.zero_add, H.add_left_neg]
       have h3 := congrArg (fun t => H.add t (H.add (H.neg (f.toFun x)) (H.neg (f.toFun y)))) h1
       rw [H.zero_add, H.add_assoc, H.add_comm (H.add (f.toFun x) (f.toFun y)), h2,
           H.add_comm _ H.zero, H.zero_add] at h3
       exact h3⟩
  add_assoc := fun f g k => by
    cases f; cases g; cases k; congr 1; funext x; exact H.add_assoc _ _ _
  zero_add := fun f => by
    cases f; congr 1; funext x; exact H.zero_add _
  add_comm := fun f g => by
    cases f; cases g; congr 1; funext x; exact H.add_comm _ _
  add_left_neg := fun f => by
    cases f; congr 1; funext x; exact H.add_left_neg _

/-- Pointwise abelian group of `PicHom P Q`. -/
def picHomAb (P Q : PicObj.{u}) : AbGroup.{u} where
  Carrier := PicHom P Q
  zero :=
    { f1 := (homAb P.obj1 Q.obj1).zero
      f0 := (homAb P.obj0 Q.obj0).zero
      comm := fun _ => by
        change Q.obj0.zero = Q.d.toFun Q.obj1.zero
        have h := Q.d.map_add Q.obj1.zero Q.obj1.zero
        rw [Q.obj1.zero_add] at h
        have h2 := congrArg (Q.obj0.add (Q.obj0.neg (Q.d.toFun Q.obj1.zero))) h
        rw [Q.obj0.add_left_neg, ← Q.obj0.add_assoc, Q.obj0.add_left_neg, Q.obj0.zero_add] at h2
        exact h2 }
  add := fun f g =>
    { f1 := (homAb P.obj1 Q.obj1).add f.f1 g.f1
      f0 := (homAb P.obj0 Q.obj0).add f.f0 g.f0
      comm := fun a => by
        change Q.obj0.add (f.f0.toFun (P.d.toFun a)) (g.f0.toFun (P.d.toFun a)) =
          Q.d.toFun (Q.obj1.add (f.f1.toFun a) (g.f1.toFun a))
        rw [Q.d.map_add, f.comm, g.comm] }
  neg := fun f =>
    { f1 := (homAb P.obj1 Q.obj1).neg f.f1
      f0 := (homAb P.obj0 Q.obj0).neg f.f0
      comm := fun a => by
        change Q.obj0.neg (f.f0.toFun (P.d.toFun a)) = Q.d.toFun (Q.obj1.neg (f.f1.toFun a))
        rw [f.comm]
        have h0 : Q.d.toFun Q.obj1.zero = Q.obj0.zero := by
          have h := Q.d.map_add Q.obj1.zero Q.obj1.zero
          rw [Q.obj1.zero_add] at h
          have h2 := congrArg (Q.obj0.add (Q.obj0.neg (Q.d.toFun Q.obj1.zero))) h
          rw [Q.obj0.add_left_neg, ← Q.obj0.add_assoc, Q.obj0.add_left_neg, Q.obj0.zero_add] at h2
          exact h2.symm
        have h1 : Q.obj0.add (Q.d.toFun (Q.obj1.neg (f.f1.toFun a))) (Q.d.toFun (f.f1.toFun a)) = Q.obj0.zero := by
          rw [← Q.d.map_add, Q.obj1.add_left_neg, h0]
        have h2 := congrArg (fun t => Q.obj0.add t (Q.obj0.neg (Q.d.toFun (f.f1.toFun a)))) h1
        rw [Q.obj0.zero_add, Q.obj0.add_assoc, Q.obj0.add_comm (Q.d.toFun (f.f1.toFun a)),
            Q.obj0.add_left_neg, Q.obj0.add_comm _ Q.obj0.zero, Q.obj0.zero_add] at h2
        exact h2.symm }
  add_assoc := fun f g k => by
    cases f; cases g; cases k; dsimp only; congr 1
    · exact (homAb P.obj1 Q.obj1).add_assoc _ _ _
    · exact (homAb P.obj0 Q.obj0).add_assoc _ _ _
  zero_add := fun f => by
    cases f; dsimp only; congr 1
    · exact (homAb P.obj1 Q.obj1).zero_add _
    · exact (homAb P.obj0 Q.obj0).zero_add _
  add_comm := fun f g => by
    cases f; cases g; dsimp only; congr 1
    · exact (homAb P.obj1 Q.obj1).add_comm _ _
    · exact (homAb P.obj0 Q.obj0).add_comm _ _
  add_left_neg := fun f => by
    cases f; dsimp only; congr 1
    · exact (homAb P.obj1 Q.obj1).add_left_neg _
    · exact (homAb P.obj0 Q.obj0).add_left_neg _

/-- Internal Hom Picard groupoid `[P, Q]` realizing the self-enrichment of `Pic`. -/
def picInternalHom (P Q : PicObj.{u}) : PicObj.{u} where
  obj1 := homAb P.obj0 Q.obj1
  obj0 := picHomAb P Q
  d :=
    { toFun := fun h =>
        { f1 := ⟨fun a => h.toFun (P.d.toFun a), fun a b => by rw [P.d.map_add, h.map_add]⟩
          f0 := ⟨fun x => Q.d.toFun (h.toFun x), fun x y => by rw [h.map_add, Q.d.map_add]⟩
          comm := fun _ => rfl }
      map_add := fun h1 h2 => by
        dsimp only [picHomAb, homAb]
        congr 1
        congr 1
        funext x
        exact Q.d.map_add (h1.toFun x) (h2.toFun x) }

/-- The Hom-groupoid `Hom_Pic(P, Q)`. -/
def picHomGpd (P Q : PicObj.{u}) : Groupoid.{u} where
  Obj := PicHom P Q
  Hom := Pic2Cell
  id := fun f =>
    { h := (homAb P.obj0 Q.obj1).zero
      cond0 := fun x => by
        change Q.obj0.add (f.f0.toFun x) (Q.d.toFun Q.obj1.zero) = f.f0.toFun x
        have h0 : Q.d.toFun Q.obj1.zero = Q.obj0.zero := by
          have h := Q.d.map_add Q.obj1.zero Q.obj1.zero
          rw [Q.obj1.zero_add] at h
          have h2 := congrArg (Q.obj0.add (Q.obj0.neg (Q.d.toFun Q.obj1.zero))) h
          rw [Q.obj0.add_left_neg, ← Q.obj0.add_assoc, Q.obj0.add_left_neg, Q.obj0.zero_add] at h2
          exact h2.symm
        rw [h0, Q.obj0.add_comm, Q.obj0.zero_add]
      cond1 := fun a => by
        change Q.obj1.add (f.f1.toFun a) Q.obj1.zero = f.f1.toFun a
        rw [Q.obj1.add_comm, Q.obj1.zero_add] }
  comp := fun β α =>
    { h := (homAb P.obj0 Q.obj1).add α.h β.h
      cond0 := fun x => by
        change Q.obj0.add _ (Q.d.toFun (Q.obj1.add (α.h.toFun x) (β.h.toFun x))) = _
        rw [Q.d.map_add, ← Q.obj0.add_assoc, α.cond0, β.cond0]
      cond1 := fun a => by
        change Q.obj1.add _ (Q.obj1.add (α.h.toFun (P.d.toFun a)) (β.h.toFun (P.d.toFun a))) = _
        rw [← Q.obj1.add_assoc, α.cond1, β.cond1] }
  inv := fun α =>
    { h := (homAb P.obj0 Q.obj1).neg α.h
      cond0 := fun x => by
        change Q.obj0.add _ (Q.d.toFun (Q.obj1.neg (α.h.toFun x))) = _
        have h0 : Q.d.toFun Q.obj1.zero = Q.obj0.zero := by
          have h := Q.d.map_add Q.obj1.zero Q.obj1.zero
          rw [Q.obj1.zero_add] at h
          have h2 := congrArg (Q.obj0.add (Q.obj0.neg (Q.d.toFun Q.obj1.zero))) h
          rw [Q.obj0.add_left_neg, ← Q.obj0.add_assoc, Q.obj0.add_left_neg, Q.obj0.zero_add] at h2
          exact h2.symm
        rw [← α.cond0, Q.obj0.add_assoc, ← Q.d.map_add, Q.obj1.add_comm (α.h.toFun x),
            Q.obj1.add_left_neg, h0, Q.obj0.add_comm _ Q.obj0.zero, Q.obj0.zero_add]
      cond1 := fun a => by
        change Q.obj1.add _ (Q.obj1.neg (α.h.toFun (P.d.toFun a))) = _
        rw [← α.cond1, Q.obj1.add_assoc, Q.obj1.add_comm (α.h.toFun (P.d.toFun a)),
            Q.obj1.add_left_neg, Q.obj1.add_comm _ Q.obj1.zero, Q.obj1.zero_add] }
  id_comp := fun α => by
    cases α; dsimp only; congr 1
    erw [(homAb P.obj0 Q.obj1).add_comm, (homAb P.obj0 Q.obj1).zero_add]
  comp_id := fun α => by
    cases α; dsimp only; congr 1
    exact (homAb P.obj0 Q.obj1).zero_add _
  comp_assoc := fun γ β α => by
    cases γ; cases β; cases α; dsimp only; congr 1
    exact ((homAb P.obj0 Q.obj1).add_assoc _ _ _).symm
  inv_comp := fun α => by
    cases α; dsimp only; congr 1
    erw [(homAb P.obj0 Q.obj1).add_comm, (homAb P.obj0 Q.obj1).add_left_neg]
  comp_inv := fun α => by
    cases α; dsimp only; congr 1
    exact (homAb P.obj0 Q.obj1).add_left_neg _

/-- The zero Picard groupoid `0 = (0 → 0)`. -/
def picZero : PicObj.{u} where
  obj1 := zeroAb.{u}
  obj0 := zeroAb.{u}
  d := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

/-- The pointed $(2,1)$-category $\mathbf{Pic}$ of strict Picard groupoids. -/
def PicCat21 : PointedCat21.{u} where
  Obj := PicObj.{u}
  Hom := picHomGpd
  id1 := fun P =>
    { f1 := ⟨fun a => a, fun _ _ => rfl⟩
      f0 := ⟨fun x => x, fun _ _ => rfl⟩
      comm := fun _ => rfl }
  comp1 := fun g f =>
    { f1 := ⟨fun a => g.f1.toFun (f.f1.toFun a), fun a b => by rw [f.f1.map_add, g.f1.map_add]⟩
      f0 := ⟨fun x => g.f0.toFun (f.f0.toFun x), fun x y => by rw [f.f0.map_add, g.f0.map_add]⟩
      comm := fun a => by dsimp only; rw [f.comm, g.comm] }
  comp2 := fun {X Y Z} {g1 g2} {f1 f2} β α =>
    { h :=
        { toFun := fun x => Z.obj1.add (g2.f1.toFun (α.h.toFun x)) (β.h.toFun (f1.f0.toFun x))
          map_add := fun x y => by
            rw [α.h.map_add, g2.f1.map_add, f1.f0.map_add, β.h.map_add,
                Z.obj1.add_assoc, Z.obj1.add_assoc]
            apply congrArg (Z.obj1.add (g2.f1.toFun (α.h.toFun x)))
            rw [← Z.obj1.add_assoc, Z.obj1.add_comm (g2.f1.toFun (α.h.toFun y)), Z.obj1.add_assoc] }
      cond0 := fun x => by
        dsimp only
        rw [Z.d.map_add, Z.obj0.add_comm (Z.d.toFun (g2.f1.toFun (α.h.toFun x))),
            ← Z.obj0.add_assoc, β.cond0, ← g2.comm, ← g2.f0.map_add, α.cond0]
      cond1 := fun a => by
        dsimp only
        rw [f1.comm, Z.obj1.add_comm (g2.f1.toFun (α.h.toFun (X.d.toFun a))),
            ← Z.obj1.add_assoc, β.cond1, ← g2.f1.map_add, α.cond1] }
  id1_comp1 := fun _ => rfl
  comp1_id1 := fun _ => rfl
  comp1_assoc := fun _ _ _ => rfl
  comp2_id := fun {X Y Z} g f => by
    dsimp only [picHomGpd, homAb]
    have h0 : g.f1.toFun Y.obj1.zero = Z.obj1.zero := by
      have h := g.f1.map_add Y.obj1.zero Y.obj1.zero
      rw [Y.obj1.zero_add] at h
      have h2 := congrArg (Z.obj1.add (Z.obj1.neg (g.f1.toFun Y.obj1.zero))) h
      rw [Z.obj1.add_left_neg, ← Z.obj1.add_assoc, Z.obj1.add_left_neg, Z.obj1.zero_add] at h2
      exact h2.symm
    congr 1; congr 1; funext _; rw [h0, Z.obj1.zero_add]
  comp2_interchange := fun {X Y Z} {g1 g2 g3} {f1 f2 f3} β2 β1 α2 α1 => by
    dsimp only [picHomGpd, homAb]
    congr 1; congr 1; funext x
    let a := g2.f1.toFun (α1.h.toFun x)
    let b := β1.h.toFun (f1.f0.toFun x)
    let c := g3.f1.toFun (α2.h.toFun x)
    let d := β2.h.toFun (f2.f0.toFun x)
    let a' := g3.f1.toFun (α1.h.toFun x)
    let d' := β2.h.toFun (f1.f0.toFun x)
    have hswap : Z.obj1.add a d = Z.obj1.add a' d' := by
      dsimp only [a, d, a', d']
      rw [← α1.cond0, β2.h.map_add, Z.obj1.add_comm (β2.h.toFun (f1.f0.toFun x)),
          ← Z.obj1.add_assoc]
      exact congrArg (fun t => Z.obj1.add t (β2.h.toFun (f1.f0.toFun x))) (β2.cond1 (α1.h.toFun x))
    change Z.obj1.add (g3.f1.toFun (Y.obj1.add (α1.h.toFun x) (α2.h.toFun x))) (Z.obj1.add b d') =
      Z.obj1.add (Z.obj1.add a b) (Z.obj1.add c d)
    have h1 : g3.f1.toFun (Y.obj1.add (α1.h.toFun x) (α2.h.toFun x)) = Z.obj1.add a' c := g3.f1.map_add _ _
    rw [h1, Z.obj1.add_assoc, Z.obj1.add_assoc,
        ← Z.obj1.add_assoc c b d', Z.obj1.add_comm c b, Z.obj1.add_assoc b c d',
        ← Z.obj1.add_assoc a' b (Z.obj1.add c d'), Z.obj1.add_comm a' b, Z.obj1.add_assoc b a' (Z.obj1.add c d'),
        ← Z.obj1.add_assoc a' c d', Z.obj1.add_comm a' c, Z.obj1.add_assoc c a' d',
        ← hswap,
        ← Z.obj1.add_assoc c a d, Z.obj1.add_comm c a, Z.obj1.add_assoc a c d,
        ← Z.obj1.add_assoc b a (Z.obj1.add c d), Z.obj1.add_comm b a, Z.obj1.add_assoc]
  id1_comp2 := fun {X Y} {f1 f2} α => by
    apply heq_of_eq
    cases α with
    | mk h c0 c1 =>
      dsimp only [picHomGpd, homAb]
      congr 1; congr 1; funext x
      rw [Y.obj1.add_comm, Y.obj1.zero_add]
  comp2_assoc := fun {W X Y Z} {h1 h2} {g1 g2} {f1 f2} γ β α => by
    apply heq_of_eq
    dsimp only [picHomGpd, homAb]
    congr 1; congr 1; funext x
    rw [h2.f1.map_add, Z.obj1.add_assoc]
  zero := picZero
  toZero := fun _ =>
    { f1 := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
      f0 := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
      comm := fun _ => rfl }
  fromZero := fun X =>
    { f1 := ⟨fun _ => X.obj1.zero, fun _ _ => (X.obj1.zero_add X.obj1.zero).symm⟩
      f0 := ⟨fun _ => X.obj0.zero, fun _ _ => (X.obj0.zero_add X.obj0.zero).symm⟩
      comm := fun _ => by
        dsimp only
        have h := X.d.map_add X.obj1.zero X.obj1.zero
        rw [X.obj1.zero_add] at h
        have h2 := congrArg (X.obj0.add (X.obj0.neg (X.d.toFun X.obj1.zero))) h
        rw [X.obj0.add_left_neg, ← X.obj0.add_assoc, X.obj0.add_left_neg, X.obj0.zero_add] at h2
        exact h2 }
  homToZero_contr := fun _ =>
    ⟨⟨{ f1 := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
        f0 := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
        comm := fun _ => rfl }⟩,
     fun f g =>
       ⟨{ h := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
          cond0 := fun _ => rfl
          cond1 := fun _ => rfl },
        fun β => by
          cases β with
          | mk bh _ _ =>
            cases bh with
            | mk bf _ =>
              have e : bf = fun _ => PUnit.unit := by funext _; rfl
              cases e; rfl⟩⟩
  homFromZero_contr := fun X =>
    ⟨⟨(picHomAb picZero X).zero⟩,
     fun f g => by
       have hf1 : ∀ u, f.f1.toFun u = X.obj1.zero := fun u => by
         cases u
         have h : f.f1.toFun PUnit.unit = X.obj1.add (f.f1.toFun PUnit.unit) (f.f1.toFun PUnit.unit) :=
           f.f1.map_add PUnit.unit PUnit.unit
         have h2 := congrArg (X.obj1.add (X.obj1.neg (f.f1.toFun PUnit.unit))) h
         rw [X.obj1.add_left_neg, ← X.obj1.add_assoc, X.obj1.add_left_neg, X.obj1.zero_add] at h2
         exact h2.symm
       have hg1 : ∀ u, g.f1.toFun u = X.obj1.zero := fun u => by
         cases u
         have h : g.f1.toFun PUnit.unit = X.obj1.add (g.f1.toFun PUnit.unit) (g.f1.toFun PUnit.unit) :=
           g.f1.map_add PUnit.unit PUnit.unit
         have h2 := congrArg (X.obj1.add (X.obj1.neg (g.f1.toFun PUnit.unit))) h
         rw [X.obj1.add_left_neg, ← X.obj1.add_assoc, X.obj1.add_left_neg, X.obj1.zero_add] at h2
         exact h2.symm
       have hf0 : ∀ u, f.f0.toFun u = X.obj0.zero := fun u => by
         cases u
         have h : f.f0.toFun PUnit.unit = X.obj0.add (f.f0.toFun PUnit.unit) (f.f0.toFun PUnit.unit) :=
           f.f0.map_add PUnit.unit PUnit.unit
         have h2 := congrArg (X.obj0.add (X.obj0.neg (f.f0.toFun PUnit.unit))) h
         rw [X.obj0.add_left_neg, ← X.obj0.add_assoc, X.obj0.add_left_neg, X.obj0.zero_add] at h2
         exact h2.symm
       have hg0 : ∀ u, g.f0.toFun u = X.obj0.zero := fun u => by
         cases u
         have h : g.f0.toFun PUnit.unit = X.obj0.add (g.f0.toFun PUnit.unit) (g.f0.toFun PUnit.unit) :=
           g.f0.map_add PUnit.unit PUnit.unit
         have h2 := congrArg (X.obj0.add (X.obj0.neg (g.f0.toFun PUnit.unit))) h
         rw [X.obj0.add_left_neg, ← X.obj0.add_assoc, X.obj0.add_left_neg, X.obj0.zero_add] at h2
         exact h2.symm
       have hd0 : X.d.toFun X.obj1.zero = X.obj0.zero := by
         have h := X.d.map_add X.obj1.zero X.obj1.zero
         rw [X.obj1.zero_add] at h
         have h2 := congrArg (X.obj0.add (X.obj0.neg (X.d.toFun X.obj1.zero))) h
         rw [X.obj0.add_left_neg, ← X.obj0.add_assoc, X.obj0.add_left_neg, X.obj0.zero_add] at h2
         exact h2.symm
       refine ⟨{ h := ⟨fun _ => X.obj1.zero, fun _ _ => (X.obj1.zero_add X.obj1.zero).symm⟩
                 cond0 := fun u => by rw [hf0, hg0, hd0, X.obj0.zero_add]
                 cond1 := fun u => by rw [hf1, hg1, X.obj1.zero_add] }, ?_⟩
       intro β
       cases β with
       | mk bh _ _ =>
         cases bh with
         | mk bf badd =>
           have e : bf = fun _ => X.obj1.zero := by
             funext u; cases u
             have h : bf PUnit.unit = X.obj1.add (bf PUnit.unit) (bf PUnit.unit) := badd PUnit.unit PUnit.unit
             have h2 := congrArg (X.obj1.add (X.obj1.neg (bf PUnit.unit))) h
             rw [X.obj1.add_left_neg, ← X.obj1.add_assoc, X.obj1.add_left_neg, X.obj1.zero_add] at h2
             exact h2.symm
           cases e; rfl⟩

/-! ### Part 4: 2-Biproducts, 2-Kernels, 2-Cokernels, and Homotopy Groups in $\mathbf{Pic}$ -/

/-- Universal property of a 2-biproduct `X ⊕ Y` in a pointed $(2,1)$-category. -/
structure IsBiproduct21 (C : PointedCat21.{u}) (X Y B : C.Obj)
    (p1 : (C.Hom B X).Obj) (p2 : (C.Hom B Y).Obj)
    (i1 : (C.Hom X B).Obj) (i2 : (C.Hom Y B).Obj) : Prop where
  p1_i1 : Nonempty ((C.Hom X X).Hom (C.comp1 p1 i1) (C.id1 X))
  p2_i2 : Nonempty ((C.Hom Y Y).Hom (C.comp1 p2 i2) (C.id1 Y))
  p1_i2 : Nonempty ((C.Hom Y X).Hom (C.comp1 p1 i2) (zeroMor21 C Y X))
  p2_i1 : Nonempty ((C.Hom X Y).Hom (C.comp1 p2 i1) (zeroMor21 C X Y))
  isProd : ∀ A : C.Obj,
    IsGpdEquiv (G := C.Hom A B) (H := prodGpd (C.Hom A X) (C.Hom A Y))
      { obj := fun f => (C.comp1 p1 f, C.comp1 p2 f)
        map := fun α => (C.comp2 ((C.Hom B X).id p1) α, C.comp2 ((C.Hom B Y).id p2) α)
        map_id := fun f => Prod.ext (C.comp2_id p1 f) (C.comp2_id p2 f)
        map_comp := fun β α => Prod.ext
          (by dsimp only [prodGpd]; rw [← C.comp2_interchange, (C.Hom B X).id_comp])
          (by dsimp only [prodGpd]; rw [← C.comp2_interchange, (C.Hom B Y).id_comp]) }
  isCoprod : ∀ A : C.Obj,
    IsGpdEquiv (G := C.Hom B A) (H := prodGpd (C.Hom X A) (C.Hom Y A))
      { obj := fun g => (C.comp1 g i1, C.comp1 g i2)
        map := fun β => (C.comp2 β ((C.Hom X B).id i1), C.comp2 β ((C.Hom Y B).id i2))
        map_id := fun g => Prod.ext (C.comp2_id g i1) (C.comp2_id g i2)
        map_comp := fun β2 β1 => Prod.ext
          (by dsimp only [prodGpd]; rw [← C.comp2_interchange, (C.Hom X B).id_comp])
          (by dsimp only [prodGpd]; rw [← C.comp2_interchange, (C.Hom Y B).id_comp]) }

/-- Direct sum (2-biproduct) of two strict Picard groupoids. -/
def picBiprod (P Q : PicObj.{u}) : PicObj.{u} where
  obj1 := prodAb P.obj1 Q.obj1
  obj0 := prodAb P.obj0 Q.obj0
  d := ⟨fun a => (P.d.toFun a.1, Q.d.toFun a.2),
        fun a b => Prod.ext (P.d.map_add a.1 b.1) (Q.d.map_add a.2 b.2)⟩

/-- First projection from `picBiprod P Q`. -/
def picBiprodP1 (P Q : PicObj.{u}) : PicHom (picBiprod P Q) P where
  f1 := ⟨Prod.fst, fun _ _ => rfl⟩
  f0 := ⟨Prod.fst, fun _ _ => rfl⟩
  comm := fun _ => rfl

/-- Second projection from `picBiprod P Q`. -/
def picBiprodP2 (P Q : PicObj.{u}) : PicHom (picBiprod P Q) Q where
  f1 := ⟨Prod.snd, fun _ _ => rfl⟩
  f0 := ⟨Prod.snd, fun _ _ => rfl⟩
  comm := fun _ => rfl

/-- First inclusion into `picBiprod P Q`. -/
def picBiprodI1 (P Q : PicObj.{u}) : PicHom P (picBiprod P Q) where
  f1 := ⟨fun a => (a, Q.obj1.zero), fun _ _ => Prod.ext rfl (Q.obj1.zero_add Q.obj1.zero).symm⟩
  f0 := ⟨fun x => (x, Q.obj0.zero), fun _ _ => Prod.ext rfl (Q.obj0.zero_add Q.obj0.zero).symm⟩
  comm := fun _ => Prod.ext rfl (by
    have h := Q.d.map_add Q.obj1.zero Q.obj1.zero
    rw [Q.obj1.zero_add] at h
    have h2 := congrArg (Q.obj0.add (Q.obj0.neg (Q.d.toFun Q.obj1.zero))) h
    rw [Q.obj0.add_left_neg, ← Q.obj0.add_assoc, Q.obj0.add_left_neg, Q.obj0.zero_add] at h2
    exact h2)

/-- Second inclusion into `picBiprod P Q`. -/
def picBiprodI2 (P Q : PicObj.{u}) : PicHom Q (picBiprod P Q) where
  f1 := ⟨fun b => (P.obj1.zero, b), fun _ _ => Prod.ext (P.obj1.zero_add P.obj1.zero).symm rfl⟩
  f0 := ⟨fun y => (P.obj0.zero, y), fun _ _ => Prod.ext (P.obj0.zero_add P.obj0.zero).symm rfl⟩
  comm := fun _ => Prod.ext (by
    have h := P.d.map_add P.obj1.zero P.obj1.zero
    rw [P.obj1.zero_add] at h
    have h2 := congrArg (P.obj0.add (P.obj0.neg (P.d.toFun P.obj1.zero))) h
    rw [P.obj0.add_left_neg, ← P.obj0.add_assoc, P.obj0.add_left_neg, P.obj0.zero_add] at h2
    exact h2) rfl

/-- A 2-kernel cone over `f : P → Q` with vertex `A` in `PicCat21`. -/
structure KerConeObj {P Q : PicObj.{u}} (f : PicHom P Q) (A : PicObj.{u}) where
  g : PicHom A P
  α : Pic2Cell (zeroMor21 PicCat21 A Q) (PicCat21.comp1 f g)

/-- Morphism of 2-kernel cones over `f : P → Q`. -/
structure KerConeHom {P Q : PicObj.{u}} {f : PicHom P Q} {A : PicObj.{u}}
    (c1 c2 : KerConeObj f A) where
  θ : Pic2Cell c1.g c2.g
  compat : (PicCat21.Hom A Q).comp (PicCat21.comp2 ((PicCat21.Hom P Q).id f) θ) c1.α = c2.α

/-- Groupoid of 2-kernel cones over `f : P → Q` with vertex `A`. -/
def kerConeGpd {P Q : PicObj.{u}} (f : PicHom P Q) (A : PicObj.{u}) : Groupoid.{u} where
  Obj := KerConeObj f A
  Hom := KerConeHom
  id := fun c => ⟨(PicCat21.Hom A P).id c.g, by erw [PicCat21.comp2_id, (PicCat21.Hom A Q).id_comp]⟩
  comp := fun m2 m1 =>
    ⟨(PicCat21.Hom A P).comp m2.θ m1.θ, by
      erw [← (PicCat21.Hom P Q).id_comp ((PicCat21.Hom P Q).id f), PicCat21.comp2_interchange,
          (PicCat21.Hom A Q).comp_assoc, m1.compat, m2.compat]⟩
  inv := fun m =>
    ⟨(PicCat21.Hom A P).inv m.θ, by
      erw [← m.compat, ← (PicCat21.Hom A Q).comp_assoc, ← PicCat21.comp2_interchange,
          (PicCat21.Hom P Q).id_comp, (PicCat21.Hom A P).inv_comp, PicCat21.comp2_id,
          (PicCat21.Hom A Q).id_comp]⟩
  id_comp := fun m => by cases m; dsimp only; congr 1; exact (PicCat21.Hom A P).id_comp _
  comp_id := fun m => by cases m; dsimp only; congr 1; exact (PicCat21.Hom A P).comp_id _
  comp_assoc := fun m3 m2 m1 => by cases m3; cases m2; cases m1; dsimp only; congr 1; exact (PicCat21.Hom A P).comp_assoc _ _ _
  inv_comp := fun m => by cases m; dsimp only; congr 1; exact (PicCat21.Hom A P).inv_comp _
  comp_inv := fun m => by cases m; dsimp only; congr 1; exact (PicCat21.Hom A P).comp_inv _

/-- Universal property of a 2-kernel `(K, k, κ)` of `f : P → Q` in `PicCat21`. -/
def IsKernel21 {P Q : PicObj.{u}} (f : PicHom P Q) (K : PicObj.{u})
    (k : PicHom K P)
    (κ : Pic2Cell (zeroMor21 PicCat21 K Q) (PicCat21.comp1 f k)) : Prop :=
  ∀ A : PicObj.{u},
    IsGpdEquiv (G := PicCat21.Hom A K) (H := kerConeGpd f A)
      { obj := fun u =>
          { g := PicCat21.comp1 k u
            α := PicCat21.comp2 κ ((PicCat21.Hom A K).id u) }
        map := fun {u1 u2} θ =>
          { θ := PicCat21.comp2 ((PicCat21.Hom K P).id k) θ
            compat := by
              dsimp only [PicCat21, picHomGpd, homAb]
              congr 1
              congr 1
              funext x
              have hz : ∀ (M N : AbGroup.{u}) (m : AbHom M N), m.toFun M.zero = N.zero := by
                intro M N m
                have h := m.map_add M.zero M.zero
                rw [M.zero_add] at h
                have h2 := congrArg (N.add (N.neg (m.toFun M.zero))) h
                rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
                exact h2.symm
              rw [hz K.obj1 P.obj1 k.f1, hz P.obj1 Q.obj1 f.f1, Q.obj1.zero_add,
                  P.obj1.add_comm _ P.obj1.zero, P.obj1.zero_add,
                  Q.obj1.add_comm _ Q.obj1.zero, Q.obj1.zero_add,
                  ← θ.cond0, κ.h.map_add, Q.obj1.zero_add]
              apply congrArg (Q.obj1.add (κ.h.toFun (u1.f0.toFun x)))
              have hc := κ.cond1 (θ.h.toFun x)
              change Q.obj1.add Q.obj1.zero (κ.h.toFun (K.d.toFun (θ.h.toFun x))) =
                f.f1.toFun (k.f1.toFun (θ.h.toFun x)) at hc
              rw [Q.obj1.zero_add] at hc
              exact hc.symm }
        map_id := fun u => by
          dsimp only [kerConeGpd]; congr 1; exact PicCat21.comp2_id k u
        map_comp := fun β α => by
          dsimp only [kerConeGpd]; congr 1
          erw [← PicCat21.comp2_interchange, (PicCat21.Hom K P).id_comp] }

/-- A 2-cokernel cocone under `f : P → Q` with vertex `B` in `PicCat21`. -/
structure CokerConeObj {P Q : PicObj.{u}} (f : PicHom P Q) (B : PicObj.{u}) where
  g : PicHom Q B
  β : Pic2Cell (zeroMor21 PicCat21 P B) (PicCat21.comp1 g f)

/-- Morphism of 2-cokernel cocones under `f : P → Q`. -/
structure CokerConeHom {P Q : PicObj.{u}} {f : PicHom P Q} {B : PicObj.{u}}
    (c1 c2 : CokerConeObj f B) where
  θ : Pic2Cell c1.g c2.g
  compat : (PicCat21.Hom P B).comp (PicCat21.comp2 θ ((PicCat21.Hom P Q).id f)) c1.β = c2.β

/-- Groupoid of 2-cokernel cocones under `f : P → Q` with vertex `B`. -/
def cokerConeGpd {P Q : PicObj.{u}} (f : PicHom P Q) (B : PicObj.{u}) : Groupoid.{u} where
  Obj := CokerConeObj f B
  Hom := CokerConeHom
  id := fun c => ⟨(PicCat21.Hom Q B).id c.g, by erw [PicCat21.comp2_id, (PicCat21.Hom P B).id_comp]⟩
  comp := fun m2 m1 =>
    ⟨(PicCat21.Hom Q B).comp m2.θ m1.θ, by
      erw [← (PicCat21.Hom P Q).id_comp ((PicCat21.Hom P Q).id f), PicCat21.comp2_interchange,
          (PicCat21.Hom P B).comp_assoc, m1.compat, m2.compat]⟩
  inv := fun m =>
    ⟨(PicCat21.Hom Q B).inv m.θ, by
      erw [← m.compat, ← (PicCat21.Hom P B).comp_assoc, ← PicCat21.comp2_interchange,
          (PicCat21.Hom P Q).id_comp, (PicCat21.Hom Q B).inv_comp, PicCat21.comp2_id,
          (PicCat21.Hom P B).id_comp]⟩
  id_comp := fun m => by cases m; dsimp only; congr 1; exact (PicCat21.Hom Q B).id_comp _
  comp_id := fun m => by cases m; dsimp only; congr 1; exact (PicCat21.Hom Q B).comp_id _
  comp_assoc := fun m3 m2 m1 => by cases m3; cases m2; cases m1; dsimp only; congr 1; exact (PicCat21.Hom Q B).comp_assoc _ _ _
  inv_comp := fun m => by cases m; dsimp only; congr 1; exact (PicCat21.Hom Q B).inv_comp _
  comp_inv := fun m => by cases m; dsimp only; congr 1; exact (PicCat21.Hom Q B).comp_inv _

/-- Universal property of a 2-cokernel `(W, q, γ)` of `f : P → Q` in `PicCat21`. -/
def IsCokernel21 {P Q : PicObj.{u}} (f : PicHom P Q) (W : PicObj.{u})
    (q : PicHom Q W)
    (γ : Pic2Cell (zeroMor21 PicCat21 P W) (PicCat21.comp1 q f)) : Prop :=
  ∀ B : PicObj.{u},
    IsGpdEquiv (G := PicCat21.Hom W B) (H := cokerConeGpd f B)
      { obj := fun u =>
          { g := PicCat21.comp1 u q
            β :=
              { h := ⟨fun x => u.f1.toFun (γ.h.toFun x), fun x y => by rw [γ.h.map_add, u.f1.map_add]⟩
                cond0 := fun x => by
                  change B.obj0.add B.obj0.zero (B.d.toFun (u.f1.toFun (γ.h.toFun x))) =
                    u.f0.toFun (q.f0.toFun (f.f0.toFun x))
                  rw [B.obj0.zero_add, ← u.comm]
                  have hc := γ.cond0 x
                  change W.obj0.add W.obj0.zero (W.d.toFun (γ.h.toFun x)) = q.f0.toFun (f.f0.toFun x) at hc
                  rw [W.obj0.zero_add] at hc
                  rw [hc]
                cond1 := fun a => by
                  change B.obj1.add B.obj1.zero (u.f1.toFun (γ.h.toFun (P.d.toFun a))) =
                    u.f1.toFun (q.f1.toFun (f.f1.toFun a))
                  rw [B.obj1.zero_add]
                  have hc := γ.cond1 a
                  change W.obj1.add W.obj1.zero (γ.h.toFun (P.d.toFun a)) = q.f1.toFun (f.f1.toFun a) at hc
                  rw [W.obj1.zero_add] at hc
                  rw [hc] } }
        map := fun {u1 u2} θ =>
          { θ := PicCat21.comp2 θ ((PicCat21.Hom Q W).id q)
            compat := by
              dsimp only [PicCat21, picHomGpd, homAb]
              congr 1
              congr 1
              funext x
              have hz : ∀ (M N : AbGroup.{u}) (m : AbHom M N), m.toFun M.zero = N.zero := by
                intro M N m
                have h := m.map_add M.zero M.zero
                rw [M.zero_add] at h
                have h2 := congrArg (N.add (N.neg (m.toFun M.zero))) h
                rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
                exact h2.symm
              rw [hz Q.obj1 W.obj1 q.f1, hz W.obj1 B.obj1 u2.f1, B.obj1.zero_add, B.obj1.zero_add]
              have hc := γ.cond0 x
              change W.obj0.add W.obj0.zero (W.d.toFun (γ.h.toFun x)) = q.f0.toFun (f.f0.toFun x) at hc
              rw [W.obj0.zero_add] at hc
              rw [← hc, θ.cond1] }
        map_id := fun u => by
          dsimp only [cokerConeGpd]; congr 1; exact PicCat21.comp2_id u q
        map_comp := fun β α => by
          dsimp only [cokerConeGpd]; congr 1
          erw [← PicCat21.comp2_interchange, (PicCat21.Hom Q W).id_comp] }

/-- Degree-0 abelian group of the strict 2-kernel `picKer f`. -/
def picKerObj0 {P Q : PicObj.{u}} (f : PicHom P Q) : AbGroup.{u} where
  Carrier := { p : P.obj0.Carrier × Q.obj1.Carrier // f.f0.toFun p.1 = Q.d.toFun p.2 }
  zero := ⟨(P.obj0.zero, Q.obj1.zero), by
    have hz : ∀ (M N : AbGroup.{u}) (m : AbHom M N), m.toFun M.zero = N.zero := by
      intro M N m
      have h := m.map_add M.zero M.zero
      rw [M.zero_add] at h
      have h2 := congrArg (N.add (N.neg (m.toFun M.zero))) h
      rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
      exact h2.symm
    rw [hz P.obj0 Q.obj0 f.f0, hz Q.obj1 Q.obj0 Q.d]⟩
  add := fun x y => ⟨(P.obj0.add x.1.1 y.1.1, Q.obj1.add x.1.2 y.1.2), by
    rw [f.f0.map_add, Q.d.map_add, x.2, y.2]⟩
  neg := fun x => ⟨(P.obj0.neg x.1.1, Q.obj1.neg x.1.2), by
    have hn : ∀ (M N : AbGroup.{u}) (m : AbHom M N) (z : M.Carrier),
        m.toFun (M.neg z) = N.neg (m.toFun z) := by
      intro M N m z
      have hz : m.toFun M.zero = N.zero := by
        have h := m.map_add M.zero M.zero
        rw [M.zero_add] at h
        have h2 := congrArg (N.add (N.neg (m.toFun M.zero))) h
        rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
        exact h2.symm
      have h1 : N.add (m.toFun (M.neg z)) (m.toFun z) = N.zero := by
        rw [← m.map_add, M.add_left_neg, hz]
      have h2 := congrArg (fun t => N.add t (N.neg (m.toFun z))) h1
      rw [N.zero_add, N.add_assoc, N.add_comm (m.toFun z), N.add_left_neg,
          N.add_comm _ N.zero, N.zero_add] at h2
      exact h2
    rw [hn P.obj0 Q.obj0 f.f0, hn Q.obj1 Q.obj0 Q.d, x.2]⟩
  add_assoc := fun x y z => Subtype.ext (Prod.ext (P.obj0.add_assoc _ _ _) (Q.obj1.add_assoc _ _ _))
  zero_add := fun x => Subtype.ext (Prod.ext (P.obj0.zero_add _) (Q.obj1.zero_add _))
  add_comm := fun x y => Subtype.ext (Prod.ext (P.obj0.add_comm _ _) (Q.obj1.add_comm _ _))
  add_left_neg := fun x => Subtype.ext (Prod.ext (P.obj0.add_left_neg _) (Q.obj1.add_left_neg _))

/-- The strict 2-kernel `ker(f)` of a 1-morphism `f : P → Q` in `PicCat21`. -/
def picKer {P Q : PicObj.{u}} (f : PicHom P Q) : PicObj.{u} where
  obj1 := P.obj1
  obj0 := picKerObj0 f
  d :=
    { toFun := fun a => ⟨(P.d.toFun a, f.f1.toFun a), f.comm a⟩
      map_add := fun a b => Subtype.ext (Prod.ext (P.d.map_add a b) (f.f1.map_add a b)) }

/-- Canonical projection `k : ker(f) → P`. -/
def picKerMap {P Q : PicObj.{u}} (f : PicHom P Q) : PicHom (picKer f) P where
  f1 := ⟨fun a => a, fun _ _ => rfl⟩
  f0 := ⟨fun x => x.1.1, fun _ _ => rfl⟩
  comm := fun _ => rfl

/-- Canonical 2-cell `κ : 0 ⇒ f ∘ k`. -/
def picKerCell {P Q : PicObj.{u}} (f : PicHom P Q) :
    Pic2Cell (zeroMor21 PicCat21 (picKer f) Q) (PicCat21.comp1 f (picKerMap f)) where
  h := ⟨fun x => x.1.2, fun _ _ => rfl⟩
  cond0 := fun x => by
    change Q.obj0.add Q.obj0.zero (Q.d.toFun x.1.2) = f.f0.toFun x.1.1
    rw [Q.obj0.zero_add, x.2]
  cond1 := fun a => by
    change Q.obj1.add Q.obj1.zero (f.f1.toFun a) = f.f1.toFun a
    rw [Q.obj1.zero_add]

/-- Equivalence relation on `P.obj0 × Q.obj1` defining the degree-1 quotient of `picCoker f`. -/
def CokerRel {P Q : PicObj.{u}} (f : PicHom P Q) (u v : P.obj0.Carrier × Q.obj1.Carrier) : Prop :=
  ∃ a : P.obj1.Carrier,
    P.obj0.add u.1 (P.d.toFun a) = v.1 ∧ Q.obj1.add u.2 (Q.obj1.neg (f.f1.toFun a)) = v.2

/-- Degree-1 abelian group of the strict 2-cokernel `picCoker f`. -/
def picCokerObj1 {P Q : PicObj.{u}} (f : PicHom P Q) : AbGroup.{u} where
  Carrier := Quot (CokerRel f)
  zero := Quot.mk _ (P.obj0.zero, Q.obj1.zero)
  add := fun x y => Quot.lift
    (fun u => Quot.lift
      (fun v => Quot.mk (CokerRel f) (P.obj0.add u.1 v.1, Q.obj1.add u.2 v.2))
      (fun v1 v2 h => by
        rcases h with ⟨a, h1, h2⟩
        apply Quot.sound
        exact ⟨a, by rw [← h1, P.obj0.add_assoc], by rw [← h2, Q.obj1.add_assoc]⟩) y)
    (fun u1 u2 h => by
      induction y using Quot.ind with | _ v =>
      rcases h with ⟨a, h1, h2⟩
      apply Quot.sound
      refine ⟨a, ?_, ?_⟩
      · dsimp only; rw [← h1, P.obj0.add_assoc, P.obj0.add_comm v.1 (P.d.toFun a), ← P.obj0.add_assoc]
      · dsimp only; rw [← h2, Q.obj1.add_assoc, Q.obj1.add_comm v.2 (Q.obj1.neg (f.f1.toFun a)), ← Q.obj1.add_assoc]) x
  neg := Quot.lift
    (fun u => Quot.mk _ (P.obj0.neg u.1, Q.obj1.neg u.2))
    (fun u v h => by
      rcases h with ⟨a, h1, h2⟩
      apply Quot.sound
      have hn : ∀ (M N : AbGroup.{u}) (m : AbHom M N) (z : M.Carrier),
          m.toFun (M.neg z) = N.neg (m.toFun z) := by
        intro M N m z
        have hz : m.toFun M.zero = N.zero := by
          have h0 := m.map_add M.zero M.zero
          rw [M.zero_add] at h0
          have h0' := congrArg (N.add (N.neg (m.toFun M.zero))) h0
          rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h0'
          exact h0'.symm
        have h01 : N.add (m.toFun (M.neg z)) (m.toFun z) = N.zero := by
          rw [← m.map_add, M.add_left_neg, hz]
        have h02 := congrArg (fun t => N.add t (N.neg (m.toFun z))) h01
        rw [N.zero_add, N.add_assoc, N.add_comm (m.toFun z), N.add_left_neg,
            N.add_comm _ N.zero, N.zero_add] at h02
        exact h02
      have hneg_add : ∀ (M : AbGroup.{u}) (x y : M.Carrier),
          M.add (M.neg x) (M.neg y) = M.neg (M.add x y) := by
        intro M x y
        have h01 : M.add (M.add (M.neg x) (M.neg y)) (M.add x y) = M.zero := by
          rw [M.add_assoc, ← M.add_assoc (M.neg y), M.add_comm (M.neg y) x,
              M.add_assoc x, M.add_left_neg, M.add_comm x M.zero, M.zero_add, M.add_left_neg]
        have h02 := congrArg (fun t => M.add t (M.neg (M.add x y))) h01
        rw [M.zero_add, M.add_assoc, M.add_comm (M.add x y), M.add_left_neg,
            M.add_comm _ M.zero, M.zero_add] at h02
        exact h02
      refine ⟨P.obj1.neg a, ?_, ?_⟩
      · rw [hn P.obj1 P.obj0 P.d, hneg_add, h1]
      · rw [hn P.obj1 Q.obj1 f.f1, hneg_add, h2])
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ u =>
    induction y using Quot.ind with | _ v =>
    induction z using Quot.ind with | _ w =>
    exact congrArg (Quot.mk (CokerRel f)) (Prod.ext (P.obj0.add_assoc u.1 v.1 w.1) (Q.obj1.add_assoc u.2 v.2 w.2))
  zero_add := fun x => by
    induction x using Quot.ind with | _ u =>
    exact congrArg (Quot.mk (CokerRel f)) (Prod.ext (P.obj0.zero_add u.1) (Q.obj1.zero_add u.2))
  add_comm := fun x y => by
    induction x using Quot.ind with | _ u =>
    induction y using Quot.ind with | _ v =>
    exact congrArg (Quot.mk (CokerRel f)) (Prod.ext (P.obj0.add_comm u.1 v.1) (Q.obj1.add_comm u.2 v.2))
  add_left_neg := fun x => by
    induction x using Quot.ind with | _ u =>
    exact congrArg (Quot.mk (CokerRel f)) (Prod.ext (P.obj0.add_left_neg u.1) (Q.obj1.add_left_neg u.2))

/-- The strict 2-cokernel `coker(f)` of a 1-morphism `f : P → Q` in `PicCat21`. -/
def picCoker {P Q : PicObj.{u}} (f : PicHom P Q) : PicObj.{u} where
  obj1 := picCokerObj1 f
  obj0 := Q.obj0
  d :=
    { toFun := Quot.lift (r := CokerRel f)
        (fun u => Q.obj0.add (f.f0.toFun u.1) (Q.d.toFun u.2))
        (fun u v h => by
          rcases h with ⟨a, h1, h2⟩
          rw [← h1, ← h2, f.f0.map_add, Q.d.map_add, f.comm]
          have h0 : Q.d.toFun Q.obj1.zero = Q.obj0.zero := by
            have hh := Q.d.map_add Q.obj1.zero Q.obj1.zero
            rw [Q.obj1.zero_add] at hh
            have hh2 := congrArg (Q.obj0.add (Q.obj0.neg (Q.d.toFun Q.obj1.zero))) hh
            rw [Q.obj0.add_left_neg, ← Q.obj0.add_assoc, Q.obj0.add_left_neg, Q.obj0.zero_add] at hh2
            exact hh2.symm
          have hcancel : Q.obj0.add (Q.d.toFun (f.f1.toFun a)) (Q.d.toFun (Q.obj1.neg (f.f1.toFun a))) = Q.obj0.zero := by
            rw [← Q.d.map_add, Q.obj1.add_comm, Q.obj1.add_left_neg, h0]
          rw [Q.obj0.add_assoc, ← Q.obj0.add_assoc (Q.d.toFun (f.f1.toFun a)),
              Q.obj0.add_comm (Q.d.toFun (f.f1.toFun a)) (Q.d.toFun u.2),
              Q.obj0.add_assoc (Q.d.toFun u.2), hcancel,
              Q.obj0.add_comm (Q.d.toFun u.2) Q.obj0.zero, Q.obj0.zero_add])
      map_add := fun x y => by
        induction x using Quot.ind with | _ u =>
        induction y using Quot.ind with | _ v =>
        change Q.obj0.add (f.f0.toFun (P.obj0.add u.1 v.1)) (Q.d.toFun (Q.obj1.add u.2 v.2)) =
          Q.obj0.add (Q.obj0.add (f.f0.toFun u.1) (Q.d.toFun u.2)) (Q.obj0.add (f.f0.toFun v.1) (Q.d.toFun v.2))
        rw [f.f0.map_add, Q.d.map_add, Q.obj0.add_assoc, Q.obj0.add_assoc]
        apply congrArg (Q.obj0.add (f.f0.toFun u.1))
        rw [← Q.obj0.add_assoc, Q.obj0.add_comm (f.f0.toFun v.1), Q.obj0.add_assoc] }

/-- Canonical map `q : Q → coker(f)`. -/
def picCokerMap {P Q : PicObj.{u}} (f : PicHom P Q) : PicHom Q (picCoker f) where
  f1 := ⟨fun b => Quot.mk (CokerRel f) (P.obj0.zero, b),
         fun b1 b2 => congrArg (Quot.mk (CokerRel f)) (Prod.ext (P.obj0.zero_add P.obj0.zero).symm rfl)⟩
  f0 := ⟨fun y => y, fun _ _ => rfl⟩
  comm := fun b => by
    change Q.d.toFun b = Q.obj0.add (f.f0.toFun P.obj0.zero) (Q.d.toFun b)
    have hz : f.f0.toFun P.obj0.zero = Q.obj0.zero := by
      have hh := f.f0.map_add P.obj0.zero P.obj0.zero
      rw [P.obj0.zero_add] at hh
      have hh2 := congrArg (Q.obj0.add (Q.obj0.neg (f.f0.toFun P.obj0.zero))) hh
      rw [Q.obj0.add_left_neg, ← Q.obj0.add_assoc, Q.obj0.add_left_neg, Q.obj0.zero_add] at hh2
      exact hh2.symm
    rw [hz, Q.obj0.zero_add]

/-- Canonical 2-cell `γ : 0 ⇒ q ∘ f`. -/
def picCokerCell {P Q : PicObj.{u}} (f : PicHom P Q) :
    Pic2Cell (zeroMor21 PicCat21 P (picCoker f)) (PicCat21.comp1 (picCokerMap f) f) where
  h := ⟨fun x => Quot.mk (CokerRel f) (x, Q.obj1.zero),
        fun x1 x2 => congrArg (Quot.mk (CokerRel f)) (Prod.ext rfl (Q.obj1.zero_add Q.obj1.zero).symm)⟩
  cond0 := fun x => by
    change Q.obj0.add Q.obj0.zero (Q.obj0.add (f.f0.toFun x) (Q.d.toFun Q.obj1.zero)) = f.f0.toFun x
    have h0 : Q.d.toFun Q.obj1.zero = Q.obj0.zero := by
      have hh := Q.d.map_add Q.obj1.zero Q.obj1.zero
      rw [Q.obj1.zero_add] at hh
      have hh2 := congrArg (Q.obj0.add (Q.obj0.neg (Q.d.toFun Q.obj1.zero))) hh
      rw [Q.obj0.add_left_neg, ← Q.obj0.add_assoc, Q.obj0.add_left_neg, Q.obj0.zero_add] at hh2
      exact hh2.symm
    rw [Q.obj0.zero_add, h0, Q.obj0.add_comm, Q.obj0.zero_add]
  cond1 := fun a => by
    change Quot.mk (CokerRel f) (P.obj0.add P.obj0.zero (P.d.toFun a), Q.obj1.add Q.obj1.zero Q.obj1.zero) =
      Quot.mk (CokerRel f) (P.obj0.zero, f.f1.toFun a)
    rw [P.obj0.zero_add, Q.obj1.zero_add]
    symm
    apply Quot.sound
    exact ⟨a, P.obj0.zero_add (P.d.toFun a), by rw [Q.obj1.add_comm, Q.obj1.add_left_neg]⟩

/-- Loop functor `Ω P := ker(0 → P)` in `PicCat21`. -/
def picOmega (P : PicObj.{u}) : PicObj.{u} :=
  picKer (PicCat21.fromZero P)

/-- Suspension functor `Σ P := coker(P → 0)` in `PicCat21`. -/
def picSigma (P : PicObj.{u}) : PicObj.{u} :=
  picCoker (PicCat21.toZero P)

/-! ### Part 5: Homotopy Groups $\pi_1, \pi_0$, Connecting Maps, and Canonical Comparisons -/

/-- The fundamental group `π₁(P) = ker(∂_P)` of a strict Picard groupoid. -/
def pi1 (P : PicObj.{u}) : AbGroup.{u} where
  Carrier := { a : P.obj1.Carrier // P.d.toFun a = P.obj0.zero }
  zero := ⟨P.obj1.zero, by
    have hh := P.d.map_add P.obj1.zero P.obj1.zero
    rw [P.obj1.zero_add] at hh
    have hh2 := congrArg (P.obj0.add (P.obj0.neg (P.d.toFun P.obj1.zero))) hh
    rw [P.obj0.add_left_neg, ← P.obj0.add_assoc, P.obj0.add_left_neg, P.obj0.zero_add] at hh2
    exact hh2.symm⟩
  add := fun a b => ⟨P.obj1.add a.1 b.1, by rw [P.d.map_add, a.2, b.2, P.obj0.zero_add]⟩
  neg := fun a => ⟨P.obj1.neg a.1, by
    have h0 : P.d.toFun P.obj1.zero = P.obj0.zero := by
      have hh := P.d.map_add P.obj1.zero P.obj1.zero
      rw [P.obj1.zero_add] at hh
      have hh2 := congrArg (P.obj0.add (P.obj0.neg (P.d.toFun P.obj1.zero))) hh
      rw [P.obj0.add_left_neg, ← P.obj0.add_assoc, P.obj0.add_left_neg, P.obj0.zero_add] at hh2
      exact hh2.symm
    have h1 := P.d.map_add (P.obj1.neg a.1) a.1
    rw [P.obj1.add_left_neg, h0, a.2, P.obj0.add_comm _ P.obj0.zero, P.obj0.zero_add] at h1
    exact h1.symm⟩
  add_assoc := fun a b c => Subtype.ext (P.obj1.add_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext (P.obj1.zero_add a.1)
  add_comm := fun a b => Subtype.ext (P.obj1.add_comm a.1 b.1)
  add_left_neg := fun a => Subtype.ext (P.obj1.add_left_neg a.1)

/-- Relation on `P.obj0` modulo `im(∂_P)`. -/
def Pi0Rel (P : PicObj.{u}) (x y : P.obj0.Carrier) : Prop :=
  ∃ a : P.obj1.Carrier, P.obj0.add x (P.d.toFun a) = y

/-- The group of connected components `π₀(P) = coker(∂_P)` of a strict Picard groupoid. -/
def pi0 (P : PicObj.{u}) : AbGroup.{u} where
  Carrier := Quot (Pi0Rel P)
  zero := Quot.mk _ P.obj0.zero
  add := fun x y => Quot.lift
    (fun a => Quot.lift
      (fun b => Quot.mk (Pi0Rel P) (P.obj0.add a b))
      (fun y1 y2 h => by
        rcases h with ⟨c, h1⟩
        apply Quot.sound; exact ⟨c, by rw [← h1, P.obj0.add_assoc]⟩) y)
    (fun x1 x2 h => by
      induction y using Quot.ind with | _ b =>
      rcases h with ⟨c, h1⟩
      apply Quot.sound
      exact ⟨c, by rw [← h1, P.obj0.add_assoc, P.obj0.add_comm b (P.d.toFun c), ← P.obj0.add_assoc]⟩) x
  neg := Quot.lift
    (fun x => Quot.mk _ (P.obj0.neg x))
    (fun x y h => by
      rcases h with ⟨a, h1⟩
      apply Quot.sound
      have hn : P.d.toFun (P.obj1.neg a) = P.obj0.neg (P.d.toFun a) := by
        have h0 : P.d.toFun P.obj1.zero = P.obj0.zero := by
          have hh := P.d.map_add P.obj1.zero P.obj1.zero
          rw [P.obj1.zero_add] at hh
          have hh2 := congrArg (P.obj0.add (P.obj0.neg (P.d.toFun P.obj1.zero))) hh
          rw [P.obj0.add_left_neg, ← P.obj0.add_assoc, P.obj0.add_left_neg, P.obj0.zero_add] at hh2
          exact hh2.symm
        have h01 : P.obj0.add (P.d.toFun (P.obj1.neg a)) (P.d.toFun a) = P.obj0.zero := by
          rw [← P.d.map_add, P.obj1.add_left_neg, h0]
        have h02 := congrArg (fun t => P.obj0.add t (P.obj0.neg (P.d.toFun a))) h01
        rw [P.obj0.zero_add, P.obj0.add_assoc, P.obj0.add_comm (P.d.toFun a), P.obj0.add_left_neg,
            P.obj0.add_comm _ P.obj0.zero, P.obj0.zero_add] at h02
        exact h02
      have hneg_add : P.obj0.add (P.obj0.neg x) (P.obj0.neg (P.d.toFun a)) =
          P.obj0.neg (P.obj0.add x (P.d.toFun a)) := by
        have h01 : P.obj0.add (P.obj0.add (P.obj0.neg x) (P.obj0.neg (P.d.toFun a)))
            (P.obj0.add x (P.d.toFun a)) = P.obj0.zero := by
          rw [P.obj0.add_assoc, ← P.obj0.add_assoc (P.obj0.neg (P.d.toFun a)),
              P.obj0.add_comm (P.obj0.neg (P.d.toFun a)) x, P.obj0.add_assoc x,
              P.obj0.add_left_neg, P.obj0.add_comm x P.obj0.zero, P.obj0.zero_add,
              P.obj0.add_left_neg]
        have h02 := congrArg (fun t => P.obj0.add t (P.obj0.neg (P.obj0.add x (P.d.toFun a)))) h01
        rw [P.obj0.zero_add, P.obj0.add_assoc, P.obj0.add_comm (P.obj0.add x (P.d.toFun a)),
            P.obj0.add_left_neg, P.obj0.add_comm _ P.obj0.zero, P.obj0.zero_add] at h02
        exact h02
      exact ⟨P.obj1.neg a, by rw [hn, hneg_add, h1]⟩)
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk (Pi0Rel P)) (P.obj0.add_assoc a b c)
  zero_add := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk (Pi0Rel P)) (P.obj0.zero_add a)
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk (Pi0Rel P)) (P.obj0.add_comm a b)
  add_left_neg := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk (Pi0Rel P)) (P.obj0.add_left_neg a)

/-- Induced homomorphism on `π₁`. -/
def pi1Map {P Q : PicObj.{u}} (f : PicHom P Q) : AbHom (pi1 P) (pi1 Q) where
  toFun := fun a => ⟨f.f1.toFun a.1, by
    rw [← f.comm, a.2]
    have hh := f.f0.map_add P.obj0.zero P.obj0.zero
    rw [P.obj0.zero_add] at hh
    have hh2 := congrArg (Q.obj0.add (Q.obj0.neg (f.f0.toFun P.obj0.zero))) hh
    rw [Q.obj0.add_left_neg, ← Q.obj0.add_assoc, Q.obj0.add_left_neg, Q.obj0.zero_add] at hh2
    exact hh2.symm⟩
  map_add := fun a b => Subtype.ext (f.f1.map_add a.1 b.1)

/-- Induced homomorphism on `π₀`. -/
def pi0Map {P Q : PicObj.{u}} (f : PicHom P Q) : AbHom (pi0 P) (pi0 Q) where
  toFun := Quot.lift (r := Pi0Rel P) (fun x => Quot.mk (Pi0Rel Q) (f.f0.toFun x)) (fun x y h => by
    rcases h with ⟨a, h1⟩
    apply Quot.sound
    exact ⟨f.f1.toFun a, by rw [← f.comm, ← f.f0.map_add, h1]⟩)
  map_add := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk (Pi0Rel Q)) (f.f0.map_add a b)

/-- A 1-morphism of strict Picard groupoids is a weak equivalence if it induces
isomorphisms on both `π₁` and `π₀`. -/
def IsWeakEquivPic {P Q : PicObj.{u}} (f : PicHom P Q) : Prop :=
  IsAbIso (pi1Map f) ∧ IsAbIso (pi0Map f)

/-- A strict Picard groupoid is weakly trivial if both `π₁` and `π₀` are trivial. -/
def IsWeaklyTrivialPic (P : PicObj.{u}) : Prop :=
  (∀ a : (pi1 P).Carrier, a = (pi1 P).zero) ∧ (∀ x : (pi0 P).Carrier, x = (pi0 P).zero)

/-- Connecting homomorphism `π₁(Q) → π₀(ker f)` in the 6-term kernel sequence. -/
def kerConnect {P Q : PicObj.{u}} (f : PicHom P Q) : AbHom (pi1 Q) (pi0 (picKer f)) where
  toFun := fun b =>
    Quot.mk (Pi0Rel (picKer f)) ⟨(P.obj0.zero, b.1), by
      have hz : f.f0.toFun P.obj0.zero = Q.obj0.zero := by
        have hh := f.f0.map_add P.obj0.zero P.obj0.zero
        rw [P.obj0.zero_add] at hh
        have hh2 := congrArg (Q.obj0.add (Q.obj0.neg (f.f0.toFun P.obj0.zero))) hh
        rw [Q.obj0.add_left_neg, ← Q.obj0.add_assoc, Q.obj0.add_left_neg, Q.obj0.zero_add] at hh2
        exact hh2.symm
      rw [hz, b.2]⟩
  map_add := fun b1 b2 =>
    congrArg (Quot.mk (Pi0Rel (picKer f))) (Subtype.ext (Prod.ext (P.obj0.zero_add P.obj0.zero).symm rfl))

/-- Connecting homomorphism `π₁(coker f) → π₀(P)` in the 6-term cokernel sequence. -/
def cokerConnect {P Q : PicObj.{u}} (f : PicHom P Q) : AbHom (pi1 (picCoker f)) (pi0 P) where
  toFun := fun z =>
    Quot.lift (r := CokerRel f) (fun u : P.obj0.Carrier × Q.obj1.Carrier => Quot.mk (Pi0Rel P) u.1)
      (fun u v h => by rcases h with ⟨a, h1, _⟩; apply Quot.sound; exact ⟨a, h1⟩) z.1
  map_add := fun z1 z2 => by
    cases z1 with
    | mk v1 _ =>
      cases z2 with
      | mk v2 _ =>
        induction v1 using Quot.ind with | _ u1 =>
        induction v2 using Quot.ind with | _ u2 => rfl

/-- Canonical comparison map `P → ker(coker f)` induced by `(picCokerMap f, picCokerCell f)`. -/
def toKerCoker {P Q : PicObj.{u}} (f : PicHom P Q) :
    PicHom P (picKer (picCokerMap f)) where
  f1 := f.f1
  f0 :=
    { toFun := fun x =>
        ⟨(f.f0.toFun x, Quot.mk (CokerRel f) (x, Q.obj1.zero)), by
          change f.f0.toFun x = Q.obj0.add (f.f0.toFun x) (Q.d.toFun Q.obj1.zero)
          have h0 : Q.d.toFun Q.obj1.zero = Q.obj0.zero := by
            have hh := Q.d.map_add Q.obj1.zero Q.obj1.zero
            rw [Q.obj1.zero_add] at hh
            have hh2 := congrArg (Q.obj0.add (Q.obj0.neg (Q.d.toFun Q.obj1.zero))) hh
            rw [Q.obj0.add_left_neg, ← Q.obj0.add_assoc, Q.obj0.add_left_neg, Q.obj0.zero_add] at hh2
            exact hh2.symm
          rw [h0, Q.obj0.add_comm, Q.obj0.zero_add]⟩
      map_add := fun x1 x2 =>
        Subtype.ext (Prod.ext (f.f0.map_add x1 x2)
          (congrArg (Quot.mk (CokerRel f)) (Prod.ext rfl (Q.obj1.zero_add Q.obj1.zero).symm))) }
  comm := fun a => by
    apply Subtype.ext
    apply Prod.ext (f.comm a)
    change Quot.mk (CokerRel f) (P.d.toFun a, Q.obj1.zero) = Quot.mk (CokerRel f) (P.obj0.zero, f.f1.toFun a)
    symm
    apply Quot.sound
    exact ⟨a, P.obj0.zero_add (P.d.toFun a), by rw [Q.obj1.add_comm, Q.obj1.add_left_neg]⟩

/-- Canonical comparison map `coker(ker f) → Q` induced by `(picKerMap f, picKerCell f)`. -/
def fromCokerKer {P Q : PicObj.{u}} (f : PicHom P Q) :
    PicHom (picCoker (picKerMap f)) Q where
  f1 :=
    { toFun := Quot.lift (r := CokerRel (picKerMap f))
        (fun u : (picKerObj0 f).Carrier × P.obj1.Carrier => Q.obj1.add u.1.1.2 (f.f1.toFun u.2))
        (fun u v h => by
          rcases h with ⟨a, h1, h2⟩
          have h1' : Q.obj1.add u.1.1.2 (f.f1.toFun a) = v.1.1.2 :=
            congrArg (fun p => p.1.2) h1
          let a' : P.obj1.Carrier := a
          have h2' : P.obj1.add u.2 (P.obj1.neg a') = v.2 := h2
          have hn : f.f1.toFun (P.obj1.neg a') = Q.obj1.neg (f.f1.toFun a') := by
            have hz : f.f1.toFun P.obj1.zero = Q.obj1.zero := by
              have hh := f.f1.map_add P.obj1.zero P.obj1.zero
              rw [P.obj1.zero_add] at hh
              have hh2 := congrArg (Q.obj1.add (Q.obj1.neg (f.f1.toFun P.obj1.zero))) hh
              rw [Q.obj1.add_left_neg, ← Q.obj1.add_assoc, Q.obj1.add_left_neg, Q.obj1.zero_add] at hh2
              exact hh2.symm
            have h01 : Q.obj1.add (f.f1.toFun (P.obj1.neg a')) (f.f1.toFun a') = Q.obj1.zero := by
              rw [← f.f1.map_add, P.obj1.add_left_neg, hz]
            have h02 := congrArg (fun t => Q.obj1.add t (Q.obj1.neg (f.f1.toFun a'))) h01
            rw [Q.obj1.zero_add, Q.obj1.add_assoc, Q.obj1.add_comm (f.f1.toFun a'), Q.obj1.add_left_neg,
                Q.obj1.add_comm _ Q.obj1.zero, Q.obj1.zero_add] at h02
            exact h02
          rw [← h1', ← h2', f.f1.map_add, hn, Q.obj1.add_assoc,
              ← Q.obj1.add_assoc (f.f1.toFun a), Q.obj1.add_comm (f.f1.toFun a) (f.f1.toFun u.2),
              Q.obj1.add_assoc (f.f1.toFun u.2), Q.obj1.add_comm (f.f1.toFun a),
              Q.obj1.add_left_neg, Q.obj1.add_comm (f.f1.toFun u.2) Q.obj1.zero, Q.obj1.zero_add])
      map_add := fun x y => by
        induction x using Quot.ind with | _ u =>
        induction y using Quot.ind with | _ v =>
        change Q.obj1.add (Q.obj1.add u.1.1.2 v.1.1.2) (f.f1.toFun (P.obj1.add u.2 v.2)) =
          Q.obj1.add (Q.obj1.add u.1.1.2 (f.f1.toFun u.2)) (Q.obj1.add v.1.1.2 (f.f1.toFun v.2))
        rw [f.f1.map_add, Q.obj1.add_assoc, Q.obj1.add_assoc]
        apply congrArg (Q.obj1.add u.1.1.2)
        rw [← Q.obj1.add_assoc, Q.obj1.add_comm v.1.1.2, Q.obj1.add_assoc] }
  f0 := f.f0
  comm := fun z => by
    induction z using Quot.ind with | _ u =>
    change f.f0.toFun (P.obj0.add u.1.1.1 (P.d.toFun u.2)) =
      Q.d.toFun (Q.obj1.add u.1.1.2 (f.f1.toFun u.2))
    rw [f.f0.map_add, Q.d.map_add, u.1.2, f.comm]

/-- Canonical Postnikov projection `η_P : P → Ω(Σ P)`. -/
def picPostnikovProj (P : PicObj.{u}) : PicHom P (picOmega (picSigma P)) where
  f1 := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  f0 :=
    { toFun := fun x => ⟨(PUnit.unit, Quot.mk (CokerRel (PicCat21.toZero P)) (x, PUnit.unit)), rfl⟩
      map_add := fun _ _ => Subtype.ext (Prod.ext rfl rfl) }
  comm := fun a => by
    apply Subtype.ext
    dsimp only [picOmega, picKer]
    apply Prod.ext
    · rfl
    change Quot.mk (CokerRel (PicCat21.toZero P)) (P.d.toFun a, PUnit.unit) =
      Quot.mk (CokerRel (PicCat21.toZero P)) (P.obj0.zero, PUnit.unit)
    symm
    apply Quot.sound
    exact ⟨a, P.obj0.zero_add (P.d.toFun a), rfl⟩

/-- Canonical Postnikov inclusion `ε_P : Σ(Ω P) → P`. -/
def picPostnikovIncl (P : PicObj.{u}) : PicHom (picSigma (picOmega P)) P where
  f1 :=
    { toFun := Quot.lift (r := CokerRel (PicCat21.toZero (picOmega P)))
        (fun u : (picKerObj0 (PicCat21.fromZero P)).Carrier × PUnit => u.1.1.2)
        (fun u v h => by
          rcases h with ⟨_, h1, _⟩
          have h1' : P.obj1.add u.1.1.2 P.obj1.zero = v.1.1.2 := congrArg (fun p => p.1.2) h1
          rw [P.obj1.add_comm, P.obj1.zero_add] at h1'
          exact h1')
      map_add := fun x y => by
        induction x using Quot.ind with | _ _ =>
        induction y using Quot.ind with | _ _ => rfl }
  f0 := ⟨fun _ => P.obj0.zero, fun _ _ => (P.obj0.zero_add P.obj0.zero).symm⟩
  comm := fun z => by
    induction z using Quot.ind with | _ u =>
    change P.obj0.zero = P.d.toFun u.1.1.2
    exact u.1.2

/-- Comparison map `Σ(Ω P) → ker(η_P)` showing `Σ(Ω P)` is the homotopy fiber of `P → Ω(Σ P)`. -/
def picPostnikovKerComp (P : PicObj.{u}) :
    PicHom (picSigma (picOmega P)) (picKer (picPostnikovProj P)) where
  f1 := (picPostnikovIncl P).f1
  f0 := ⟨fun _ => (picKerObj0 (picPostnikovProj P)).zero,
         fun _ _ => ((picKerObj0 (picPostnikovProj P)).zero_add _).symm⟩
  comm := fun z => by
    induction z using Quot.ind with | _ u =>
    apply Subtype.ext
    dsimp only [picKer, picKerObj0, picPostnikovIncl]
    exact Prod.ext u.1.2 rfl

/-- Comparison map `coker(ε_P) → Ω(Σ P)` showing `Ω(Σ P)` is the homotopy cofiber of `Σ(Ω P) → P`. -/
def picPostnikovCokerComp (P : PicObj.{u}) :
    PicHom (picCoker (picPostnikovIncl P)) (picOmega (picSigma P)) where
  f1 := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  f0 := (picPostnikovProj P).f0
  comm := fun z => by
    induction z using Quot.ind with | _ u =>
    apply Subtype.ext
    dsimp only [picOmega, picKer, picPostnikovProj, picCoker]
    apply Prod.ext
    · rfl
    change Quot.mk (CokerRel (PicCat21.toZero P)) (P.obj0.add P.obj0.zero (P.d.toFun u.2), PUnit.unit) =
      Quot.mk (CokerRel (PicCat21.toZero P)) (P.obj0.zero, PUnit.unit)
    rw [P.obj0.zero_add]
    symm
    apply Quot.sound
    exact ⟨u.2, P.obj0.zero_add (P.d.toFun u.2), rfl⟩

/-- Concrete 0-truncated Picard groupoid `ℤ[0] = (0 → ℤ)`. -/
def picZ0 : PicObj.{0} where
  obj1 := zeroAb.{0}
  obj0 := intAb
  d := ⟨fun _ => intAb.zero, fun _ _ => rfl⟩

/-- Concrete 1-connected Picard groupoid `ℤ[1] = (ℤ → 0)`. -/
def picZ1 : PicObj.{0} where
  obj1 := intAb
  obj0 := zeroAb.{0}
  d := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

/-! ### Main Theorem -/

/-- Complete characterization of stability for $(1,1)$- and $(2,1)$-categories:
literal $(\infty,1)$-stability collapses $(1,1)$- and $(2,1)$-categories to $0$, whereas
the $(2,1)$-category $\mathbf{Pic}$ of strict Picard groupoids realizes the genuine
2-abelian / truncated-stable theory. -/
theorem main :
    -- (1) Literal stability collapse for (1,1)-categories:
    (∀ (C : PointedCat1.{u}) (Ω : C.Obj → C.Obj),
      (∀ X, IsLoopObj1 C X (Ω X)) →
      (∀ X, Nonempty (Iso1 C.toCat1 (Ω X) C.zero)) ∧
      (IsEssSurj1 C.toCat1 Ω → ∀ X, Nonempty (Iso1 C.toCat1 X C.zero))) ∧
    -- (2) Literal stability collapse for (2,1)-categories:
    (∀ (C : PointedCat21.{u}) (Ω : C.Obj → C.Obj),
      (∀ X, IsHomotopyLoop21 C X (Ω X)) →
      (∀ A X, IsDiscreteGpd (C.Hom A (Ω X))) ∧
      (∀ X, Nonempty (Equiv21 C.toCat21 (Ω (Ω X)) C.zero)) ∧
      (IsEssSurj21 C.toCat21 Ω → ∀ X, Nonempty (Equiv21 C.toCat21 X C.zero))) ∧
    -- (3) Pic is a pointed (2,1)-category self-enriched in Picard groupoids,
    --     with 2-biproducts, strict 2-kernels, and strict 2-cokernels:
    (∀ (P Q : PicObj.{u}),
      (∃ F : GpdFunctor (PicCat21.Hom P Q) (picToGpd (picInternalHom P Q)), IsGpdEquiv F) ∧
      IsBiproduct21 PicCat21 P Q (picBiprod P Q)
        (picBiprodP1 P Q) (picBiprodP2 P Q) (picBiprodI1 P Q) (picBiprodI2 P Q) ∧
      (∀ f : PicHom P Q,
        IsKernel21 f (picKer f) (picKerMap f) (picKerCell f) ∧
        IsCokernel21 f (picCoker f) (picCokerMap f) (picCokerCell f))) ∧
    -- (4) Truncated stability in Pic: Ω is a homotopy loop, Ω² ≃ 0, Σ² ≃ 0,
    --     Σ ⊣ Ω adjunction, and canonical Postnikov fiber-cofiber sequence:
    (∀ (P Q : PicObj.{u}),
      IsHomotopyLoop21 PicCat21 P (picOmega P) ∧
      Nonempty (Equiv21 PicCat21.toCat21 (picOmega (picOmega P)) PicCat21.zero) ∧
      Nonempty (Equiv21 PicCat21.toCat21 (picSigma (picSigma P)) PicCat21.zero) ∧
      (∃ Adj : GpdFunctor (PicCat21.Hom (picSigma P) Q) (PicCat21.Hom P (picOmega Q)),
        IsGpdEquiv Adj) ∧
      ((∀ a : (pi1 P).Carrier, a = (pi1 P).zero) → IsWeakEquivPic (picPostnikovProj P)) ∧
      ((∀ x : (pi0 P).Carrier, x = (pi0 P).zero) → IsWeakEquivPic (picPostnikovIncl P)) ∧
      IsWeakEquivPic (picPostnikovKerComp P) ∧
      IsWeakEquivPic (picPostnikovCokerComp P)) ∧
    -- (5) Dupont–Vitale 2-abelian 6-term exactness, ker/coker laws, and non-triviality separation:
    ((∀ {P Q : PicObj.{u}} (f : PicHom P Q),
      (∀ a b, (pi1Map (picKerMap f)).toFun a = (pi1Map (picKerMap f)).toFun b → a = b) ∧
      IsExactAt (pi1Map (picKerMap f)) (pi1Map f) ∧
      IsExactAt (pi1Map f) (kerConnect f) ∧
      IsExactAt (kerConnect f) (pi0Map (picKerMap f)) ∧
      IsExactAt (pi0Map (picKerMap f)) (pi0Map f) ∧
      IsExactAt (pi1Map f) (pi1Map (picCokerMap f)) ∧
      IsExactAt (pi1Map (picCokerMap f)) (cokerConnect f) ∧
      IsExactAt (cokerConnect f) (pi0Map f) ∧
      IsExactAt (pi0Map f) (pi0Map (picCokerMap f)) ∧
      (∀ y, ∃ x, (pi0Map (picCokerMap f)).toFun x = y) ∧
      (IsWeaklyTrivialPic (picKer f) → IsWeakEquivPic (toKerCoker f)) ∧
      (IsWeaklyTrivialPic (picCoker f) → IsWeakEquivPic (fromCokerKer f))) ∧
     ¬ IsWeaklyTrivialPic picZ0 ∧
     ¬ IsWeaklyTrivialPic picZ1 ∧
     IsWeaklyTrivialPic (picCoker (picKerMap (PicCat21.toZero picZ0))) ∧
     ¬ IsWeaklyTrivialPic (picKer (picCokerMap (PicCat21.toZero picZ0)))) := by
  sorry

end OMA.S_mo_180746
