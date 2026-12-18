import Mathlib.Logic.Equiv.Defs

/-!
# Hereditary Torsion Theories and Ore Localization in Abelian Categories

Formalization of MathOverflow 410758:
*On the not so clear relationship between torsion theories and localization for a newcomer*.

We formalize both directions of the correspondence between hereditary torsion theories
and exact (Gabriel / Ore) localizations on an abelian category, together with the
canonical non-degenerate witness in the category of abelian groups (`AbCat`) given by
torsion vs. torsion-free abelian groups and rationalization.
-/

namespace OMA.S_mo_410758

/-- A preadditive (here additive-hom) category with objects and morphisms in `Type 1`. -/
structure AddCat where
  Obj : Type 1
  Hom : Obj → Obj → Type 1
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  zero : ∀ X Y, Hom X Y
  add : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y}, Hom X Y → Hom X Y
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  zero_add : ∀ {X Y} (f : Hom X Y), add (zero X Y) f = f
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  add_left_neg : ∀ {X Y} (f : Hom X Y), add (neg f) f = zero X Y
  comp_zero : ∀ {X Y Z} (f : Hom X Y), comp (zero Y Z) f = zero X Z
  zero_comp : ∀ {X Y Z} (g : Hom Y Z), comp g (zero X Y) = zero X Z
  comp_add : ∀ {X Y Z} (g : Hom Y Z) (f1 f2 : Hom X Y),
    comp g (add f1 f2) = add (comp g f1) (comp g f2)
  add_comp : ∀ {X Y Z} (g1 g2 : Hom Y Z) (f : Hom X Y),
    comp (add g1 g2) f = add (comp g1 f) (comp g2 f)

/-- A morphism `f : X → Y` in `C` is an isomorphism. -/
def IsIso (C : AddCat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- An isomorphism between two objects of `C`. -/
structure Iso (C : AddCat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv_id : C.comp inv hom = C.id X
  inv_hom_id : C.comp hom inv = C.id Y

/-- Monomorphism in an additive category. -/
def IsMono (C : AddCat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ {Z : C.Obj} (g : C.Hom Z X), C.comp f g = C.zero Z Y → g = C.zero Z X

/-- Epimorphism in an additive category. -/
def IsEpi (C : AddCat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ {Z : C.Obj} (g : C.Hom Y Z), C.comp g f = C.zero X Z → g = C.zero Y Z

/-- Zero object predicate: `X` is a zero object iff `id X = 0`. -/
def IsZeroObj (C : AddCat) (X : C.Obj) : Prop :=
  C.id X = C.zero X X

/-- Kernel specification for a morphism `f : X → Y`. -/
structure KernelData (C : AddCat) {X Y : C.Obj} (f : C.Hom X Y) where
  obj : C.Obj
  ι : C.Hom obj X
  condition : C.comp f ι = C.zero obj Y
  lift : ∀ {Z : C.Obj} (h : C.Hom Z X), C.comp f h = C.zero Z Y → C.Hom Z obj
  fac : ∀ {Z : C.Obj} (h : C.Hom Z X) (hh : C.comp f h = C.zero Z Y),
    C.comp ι (lift h hh) = h
  uniq : ∀ {Z : C.Obj} (h : C.Hom Z X) (hh : C.comp f h = C.zero Z Y) (k : C.Hom Z obj),
    C.comp ι k = h → k = lift h hh

/-- Cokernel specification for a morphism `f : X → Y`. -/
structure CokernelData (C : AddCat) {X Y : C.Obj} (f : C.Hom X Y) where
  obj : C.Obj
  π : C.Hom Y obj
  condition : C.comp π f = C.zero X obj
  desc : ∀ {Z : C.Obj} (h : C.Hom Y Z), C.comp h f = C.zero X Z → C.Hom obj Z
  fac : ∀ {Z : C.Obj} (h : C.Hom Y Z) (hh : C.comp h f = C.zero X Z),
    C.comp (desc h hh) π = h
  uniq : ∀ {Z : C.Obj} (h : C.Hom Y Z) (hh : C.comp h f = C.zero X Z) (k : C.Hom obj Z),
    C.comp k π = h → k = desc h hh

/-- Pullback specification for a cospan `f : X → Z ← Y : g`. -/
structure PullbackData (C : AddCat) {X Y Z : C.Obj} (f : C.Hom X Z) (g : C.Hom Y Z) where
  obj : C.Obj
  fst : C.Hom obj X
  snd : C.Hom obj Y
  condition : C.comp f fst = C.comp g snd
  lift : ∀ {W : C.Obj} (u : C.Hom W X) (v : C.Hom W Y),
    C.comp f u = C.comp g v → C.Hom W obj
  fac_fst : ∀ {W : C.Obj} (u : C.Hom W X) (v : C.Hom W Y) (h : C.comp f u = C.comp g v),
    C.comp fst (lift u v h) = u
  fac_snd : ∀ {W : C.Obj} (u : C.Hom W X) (v : C.Hom W Y) (h : C.comp f u = C.comp g v),
    C.comp snd (lift u v h) = v
  uniq : ∀ {W : C.Obj} (u : C.Hom W X) (v : C.Hom W Y) (h : C.comp f u = C.comp g v)
    (k : C.Hom W obj), C.comp fst k = u → C.comp snd k = v → k = lift u v h

/-- Pushout specification for a span `X ← Z → Y`. -/
structure PushoutData (C : AddCat) {Z X Y : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y) where
  obj : C.Obj
  inl : C.Hom X obj
  inr : C.Hom Y obj
  condition : C.comp inl f = C.comp inr g
  desc : ∀ {W : C.Obj} (u : C.Hom X W) (v : C.Hom Y W),
    C.comp u f = C.comp v g → C.Hom obj W
  fac_inl : ∀ {W : C.Obj} (u : C.Hom X W) (v : C.Hom Y W) (h : C.comp u f = C.comp v g),
    C.comp (desc u v h) inl = u
  fac_inr : ∀ {W : C.Obj} (u : C.Hom X W) (v : C.Hom Y W) (h : C.comp u f = C.comp v g),
    C.comp (desc u v h) inr = v
  uniq : ∀ {W : C.Obj} (u : C.Hom X W) (v : C.Hom Y W) (h : C.comp u f = C.comp v g)
    (k : C.Hom obj W), C.comp k inl = u → C.comp k inr = v → k = desc u v h

/-- Epi-mono factorization of a morphism `f : X → Y`. -/
structure ImageFactorization (C : AddCat) {X Y : C.Obj} (f : C.Hom X Y) where
  obj : C.Obj
  epi : C.Hom X obj
  mono : C.Hom obj Y
  isEpi : IsEpi C epi
  isMono : IsMono C mono
  fac : C.comp mono epi = f

/-- An abelian category with chosen zero object, kernels, cokernels, pullbacks,
pushouts, and epi-mono factorizations satisfying the standard exactness axioms. -/
structure AbelianCat extends AddCat where
  zeroObj : Obj
  isZero_zeroObj : IsZeroObj toAddCat zeroObj
  ker : ∀ {X Y : Obj} (f : Hom X Y), KernelData toAddCat f
  coker : ∀ {X Y : Obj} (f : Hom X Y), CokernelData toAddCat f
  pullback : ∀ {X Y Z : Obj} (f : Hom X Z) (g : Hom Y Z), PullbackData toAddCat f g
  pushout : ∀ {Z X Y : Obj} (f : Hom Z X) (g : Hom Z Y), PushoutData toAddCat f g
  imageFac : ∀ {X Y : Obj} (f : Hom X Y), ImageFactorization toAddCat f
  mono_is_ker_coker : ∀ {X Y : Obj} (m : Hom X Y), IsMono toAddCat m →
    ∀ {Z : Obj} (h : Hom Z Y), comp (coker m).π h = zero Z (coker m).obj →
    ∃ k : Hom Z X, comp m k = h
  epi_is_coker_ker : ∀ {X Y : Obj} (e : Hom X Y), IsEpi toAddCat e →
    ∀ {Z : Obj} (h : Hom X Z), comp h (ker e).ι = zero (ker e).obj Z →
    ∃ k : Hom Y Z, comp k e = h
  pullback_epi : ∀ {X Y Z : Obj} (e : Hom X Z) (f : Hom Y Z),
    IsEpi toAddCat e → IsEpi toAddCat (pullback e f).snd
  pushout_mono : ∀ {Z X Y : Obj} (m : Hom Z X) (f : Hom Z Y),
    IsMono toAddCat m → IsMono toAddCat (pushout m f).inr

/-- Short exact sequence `0 → A → B → C → 0` in an abelian category. -/
structure ShortExact (A : AbelianCat) {X Y Z : A.Obj} (i : A.Hom X Y) (p : A.Hom Y Z) : Prop where
  isMono : IsMono A.toAddCat i
  isEpi : IsEpi A.toAddCat p
  comp_zero : A.comp p i = A.zero X Z
  exact : ∀ {W : A.Obj} (h : A.Hom W Y), A.comp p h = A.zero W Z → ∃ k : A.Hom W X, A.comp i k = h

/-- A hereditary torsion theory `(T, F)` on an abelian category `A`. -/
structure HereditaryTorsionTheory (A : AbelianCat) where
  T : A.Obj → Prop
  F : A.Obj → Prop
  orth : ∀ {X Y : A.Obj}, T X → F Y → ∀ f : A.Hom X Y, f = A.zero X Y
  max_T : ∀ {X : A.Obj}, (∀ {Y : A.Obj}, F Y → ∀ f : A.Hom X Y, f = A.zero X Y) → T X
  max_F : ∀ {Y : A.Obj}, (∀ {X : A.Obj}, T X → ∀ f : A.Hom X Y, f = A.zero X Y) → F Y
  decomp : ∀ X : A.Obj, ∃ (TX FX : A.Obj) (i : A.Hom TX X) (p : A.Hom X FX),
    T TX ∧ F FX ∧ ShortExact A i p
  hereditary : ∀ {X Y : A.Obj} (m : A.Hom X Y), IsMono A.toAddCat m → T Y → T X

/-- A Serre subcategory of an abelian category `A`. -/
structure SerreSubcategory (A : AbelianCat) (S : A.Obj → Prop) : Prop where
  zero_mem : S A.zeroObj
  iso_closed : ∀ {X Y : A.Obj}, Nonempty (Iso A.toAddCat X Y) → S Y → S X
  sub_closed : ∀ {X Y : A.Obj} (m : A.Hom X Y), IsMono A.toAddCat m → S Y → S X
  quot_closed : ∀ {X Y : A.Obj} (e : A.Hom X Y), IsEpi A.toAddCat e → S X → S Y
  ext_closed : ∀ {X Y Z : A.Obj} (i : A.Hom X Y) (p : A.Hom Y Z),
    ShortExact A i p → S X → S Z → S Y

/-- The class of `T`-isomorphisms associated to a torsion class `T`:
morphisms whose kernel and cokernel both lie in `T`. -/
def TorsionIsoClass (A : AbelianCat) (T : A.Obj → Prop) :
    ∀ {X Y : A.Obj}, A.Hom X Y → Prop :=
  fun f => T (A.ker f).obj ∧ T (A.coker f).obj

/-- A two-sided multiplicative system (Gabriel-Zisman / Ore calculus of fractions)
in an additive category. -/
structure TwoSidedOreClass (C : AddCat) (W : ∀ {X Y : C.Obj}, C.Hom X Y → Prop) : Prop where
  id_mem : ∀ X : C.Obj, W (C.id X)
  comp_mem : ∀ {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y},
    W g → W f → W (C.comp g f)
  right_ore : ∀ {X Y Z : C.Obj} (s : C.Hom X Z) (f : C.Hom Y Z), W s →
    ∃ (P : C.Obj) (t : C.Hom P Y) (g : C.Hom P X), W t ∧ C.comp s g = C.comp f t
  left_ore : ∀ {Z X Y : C.Obj} (s : C.Hom Z X) (f : C.Hom Z Y), W s →
    ∃ (Q : C.Obj) (t : C.Hom Y Q) (g : C.Hom X Q), W t ∧ C.comp g s = C.comp t f
  right_cancel : ∀ {X Y Z : C.Obj} (s : C.Hom Y Z) (f : C.Hom X Y), W s →
    C.comp s f = C.zero X Z → ∃ (P : C.Obj) (t : C.Hom P X), W t ∧ C.comp f t = C.zero P Y
  left_cancel : ∀ {X Y Z : C.Obj} (s : C.Hom X Y) (f : C.Hom Y Z), W s →
    C.comp f s = C.zero X Z → ∃ (Q : C.Obj) (t : C.Hom Z Q), W t ∧ C.comp t f = C.zero Y Q

/-- An additive functor between additive categories. -/
structure AddFunctor (C D : AddCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)
  map_zero : ∀ X Y : C.Obj, map (C.zero X Y) = D.zero (obj X) (obj Y)
  map_add : ∀ {X Y : C.Obj} (f g : C.Hom X Y),
    map (C.add f g) = D.add (map f) (map g)

/-- Composition of additive functors. -/
def compAddFunctor {C D E : AddCat} (G : AddFunctor D E) (F : AddFunctor C D) :
    AddFunctor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]
  map_zero X Y := by rw [F.map_zero, G.map_zero]
  map_add f g := by rw [F.map_add, G.map_add]

/-- A natural transformation between additive functors. -/
structure NatTrans {C D : AddCat} (F G : AddFunctor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (G.map f) (app X) = D.comp (app Y) (F.map f)

/-- A natural isomorphism between additive functors. -/
structure NatIso {C D : AddCat} (F G : AddFunctor C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  hom_inv_id : ∀ X : C.Obj, D.comp (inv.app X) (hom.app X) = D.id (F.obj X)
  inv_hom_id : ∀ X : C.Obj, D.comp (hom.app X) (inv.app X) = D.id (G.obj X)

/-- Universal additive localization of an abelian category `A` at a class of morphisms `W`
with object kernel `T`. -/
structure UniversalAdditiveLocalization (A : AbelianCat)
    (W : ∀ {X Y : A.Obj}, A.Hom X Y → Prop) (T : A.Obj → Prop) where
  Loc : AddCat
  Q : AddFunctor A.toAddCat Loc
  inverts : ∀ {X Y : A.Obj} (w : A.Hom X Y), W w → IsIso Loc (Q.map w)
  kernel_iff : ∀ X : A.Obj, IsZeroObj Loc (Q.obj X) ↔ T X
  factor : ∀ (D : AddCat) (F : AddFunctor A.toAddCat D),
    (∀ {X Y : A.Obj} (w : A.Hom X Y), W w → IsIso D (F.map w)) →
    ∃ (G : AddFunctor Loc D), Nonempty (NatIso (compAddFunctor G Q) F)
  uniq : ∀ (D : AddCat) (F : AddFunctor A.toAddCat D) (G1 G2 : AddFunctor Loc D)
    (α1 : NatIso (compAddFunctor G1 Q) F) (α2 : NatIso (compAddFunctor G2 Q) F),
    ∃ (β : NatIso G1 G2),
      (∀ X : A.Obj, D.comp (α2.hom.app X) (β.hom.app (Q.obj X)) = α1.hom.app X) ∧
      (∀ (γ : NatTrans G1 G2),
        (∀ X : A.Obj, D.comp (α2.hom.app X) (γ.app (Q.obj X)) = α1.hom.app X) →
        ∀ Z : Loc.Obj, γ.app Z = β.hom.app Z)

/-- An exact localization adjunction `Q ⊣ R` between abelian categories `A` and `B`,
where `Q` preserves kernels and cokernels and the counit `Q R ≅ Id` is a natural isomorphism. -/
structure ExactLocalizationAdjunction (A B : AbelianCat) where
  Q : AddFunctor A.toAddCat B.toAddCat
  R : AddFunctor B.toAddCat A.toAddCat
  unit : ∀ X : A.Obj, A.Hom X (R.obj (Q.obj X))
  unit_nat : ∀ {X Y : A.Obj} (f : A.Hom X Y),
    A.comp (R.map (Q.map f)) (unit X) = A.comp (unit Y) f
  counit : ∀ Y : B.Obj, Iso B.toAddCat (Q.obj (R.obj Y)) Y
  counit_nat : ∀ {Y1 Y2 : B.Obj} (g : B.Hom Y1 Y2),
    B.comp g (counit Y1).hom = B.comp (counit Y2).hom (Q.map (R.map g))
  triangle_Q : ∀ X : A.Obj, B.comp (counit (Q.obj X)).hom (Q.map (unit X)) = B.id (Q.obj X)
  triangle_R : ∀ Y : B.Obj, A.comp (R.map (counit Y).hom) (unit (R.obj Y)) = A.id (R.obj Y)
  Q_exact_ker : ∀ {X Y : A.Obj} (f : A.Hom X Y),
    IsZeroObj B.toAddCat (Q.obj (A.ker f).obj) ↔ IsZeroObj B.toAddCat (B.ker (Q.map f)).obj
  Q_exact_coker : ∀ {X Y : A.Obj} (f : A.Hom X Y),
    IsZeroObj B.toAddCat (Q.obj (A.coker f).obj) ↔ IsZeroObj B.toAddCat (B.coker (Q.map f)).obj

/-- An abelian group (carrier in `Type 0`). -/
structure AbGrp where
  carrier : Type 0
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- Homomorphism of abelian groups. -/
structure AbHom (G H : AbGrp) where
  toFun : G.carrier → H.carrier
  map_zero : toFun G.zero = H.zero
  map_add : ∀ x y, toFun (G.add x y) = H.add (toFun x) (toFun y)

/-- Natural-number scalar multiplication in an abelian group. -/
def abNsmul (G : AbGrp) : Nat → G.carrier → G.carrier
  | 0, _ => G.zero
  | n + 1, x => G.add (abNsmul G n x) x

/-- Torsion abelian group: every element is annihilated by some positive integer. -/
def IsTorsionAb (G : AbGrp) : Prop :=
  ∀ x : G.carrier, ∃ n : Nat, 0 < n ∧ abNsmul G n x = G.zero

/-- Torsion-free abelian group: no nonzero element is annihilated by a positive integer. -/
def IsTorsionFreeAb (G : AbGrp) : Prop :=
  ∀ x : G.carrier, ∀ n : Nat, 0 < n → abNsmul G n x = G.zero → x = G.zero

/-- The additive group of integers `ℤ`. -/
def ZGrp : AbGrp where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg

/-- The cyclic group `ℤ / 2ℤ` of order 2. -/
def Z2Grp : AbGrp where
  carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  add_left_neg := by intro a; cases a <;> rfl

/-- The multiplication-by-2 endomorphism `ℤ → ℤ`. -/
def mulTwoZ : AbHom ZGrp ZGrp where
  toFun n := Int.add n n
  map_zero := rfl
  map_add := fun (x y : Int) => by
    change (x + y) + (x + y) = (x + x) + (y + y)
    omega

/-- Main theorem (MO 410758):
1. Every hereditary torsion theory `(T, F)` on an abelian category `A` defines a Serre
   subcategory `T` and a two-sided Ore class `W(T) = { f | ker f ∈ T ∧ coker f ∈ T }`
   admitting a universal additive localization `Q : A → A[W(T)⁻¹]` with object kernel `T`.
2. Conversely, every exact localization adjunction `Q ⊣ R` between abelian categories
   induces a hereditary torsion theory `(T_Q, F_Q)` with `T_Q = { X | Q(X) ≅ 0 }` and
   `F_Q = T_Q⊥`, and `Q` inverts a morphism `f` if and only if `f ∈ W(T_Q)`.
3. Non-degeneracy witness: the category of abelian groups (`AbGrp`) carries an `AbelianCat`
   structure in which `(IsTorsionAb, IsTorsionFreeAb)` is a hereditary torsion theory
   induced by an exact localization adjunction, `Z2Grp` is a nonzero torsion group,
   `ZGrp` is a nonzero torsion-free group, and `mulTwoZ : ZGrp → ZGrp` belongs to
   `W(IsTorsionAb)` without being an isomorphism in `Ab`. -/
theorem main :
    (∀ (A : AbelianCat) (TT : HereditaryTorsionTheory A),
      SerreSubcategory A TT.T ∧
      TwoSidedOreClass A.toAddCat (TorsionIsoClass A TT.T) ∧
      Nonempty (UniversalAdditiveLocalization A (TorsionIsoClass A TT.T) TT.T)) ∧
    (∀ (A B : AbelianCat) (L : ExactLocalizationAdjunction A B),
      let TQ : A.Obj → Prop := fun X => IsZeroObj B.toAddCat (L.Q.obj X)
      let FQ : A.Obj → Prop := fun Y => ∀ {X : A.Obj}, TQ X → ∀ f : A.Hom X Y, f = A.zero X Y
      (∃ TT : HereditaryTorsionTheory A, TT.T = TQ ∧ TT.F = FQ) ∧
      (∀ {X Y : A.Obj} (f : A.Hom X Y),
        IsIso B.toAddCat (L.Q.map f) ↔ TorsionIsoClass A TQ f)) ∧
    (∃ (AbCat : AbelianCat) (eObj : AbCat.Obj ≃ AbGrp)
       (eHom : ∀ X Y : AbCat.Obj, AbCat.Hom X Y ≃ AbHom (eObj X) (eObj Y)),
      (∀ X, (eHom X X (AbCat.id X)).toFun = id) ∧
      (∀ {X Y Z} (g : AbCat.Hom Y Z) (f : AbCat.Hom X Y) (a : (eObj X).carrier),
        (eHom X Z (AbCat.comp g f)).toFun a =
        (eHom Y Z g).toFun ((eHom X Y f).toFun a)) ∧
      (∃ (B : AbelianCat) (L : ExactLocalizationAdjunction AbCat B),
        ∀ X : AbCat.Obj, IsZeroObj B.toAddCat (L.Q.obj X) ↔ IsTorsionAb (eObj X)) ∧
      (∃ TT : HereditaryTorsionTheory AbCat,
        (∀ X, TT.T X ↔ IsTorsionAb (eObj X)) ∧
        (∀ X, TT.F X ↔ IsTorsionFreeAb (eObj X))) ∧
      IsTorsionAb Z2Grp ∧ ¬ IsZeroObj AbCat.toAddCat (eObj.symm Z2Grp) ∧
      IsTorsionFreeAb ZGrp ∧ ¬ IsTorsionAb ZGrp ∧
      let m2 : AbCat.Hom (eObj.symm ZGrp) (eObj.symm ZGrp) :=
        (eHom (eObj.symm ZGrp) (eObj.symm ZGrp)).symm
          (by simpa [Equiv.apply_symm_apply] using mulTwoZ)
      TorsionIsoClass AbCat (fun X => IsTorsionAb (eObj X)) m2 ∧
      ¬ IsIso AbCat.toAddCat m2) := by
  sorry

end OMA.S_mo_410758
