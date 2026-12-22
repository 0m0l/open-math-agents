import Mathlib.Init

/-!
# Formalization of MathOverflow 401180:
# Classifying spaces of monoidal categories and deloopings

Given a category C, its classifying space is the geometric realization |N_•(C)| of its
ordinary nerve. When C is monoidal, we can deloop it to a one-object bicategory BC and take
its Duskin nerve N^D_•(BC) (Kerodon, Tag 00FJ). When C is braided monoidal, we can deloop it
twice to a tricategory BBC and take its Street nerve N^S_•(BBC).

This file formalizes the exact homotopy-theoretic relationship between the three nerves:
1. For any monoidal category C, N^D_•(BC) is path-connected, and its edge-path fundamental
   group pi_1(N^D_•(BC)) satisfies the universal property of the Grothendieck group
   completion of the monoid pi_0(N_•(C)).
2. The canonical comparison map pi_0(N_•(C)) -> pi_1(N^D_•(BC)) is a bijection (matching
   |N_•(C)| ~ Omega |N^D_•(BC)| on pi_0) if and only if C is grouplike.
3. For any braided monoidal category C, pi_0(N_•(C)) is commutative, N^S_•(BBC) is simply
   connected (pi_0 = *, pi_1 = *), and pi_2(N^S_•(BBC)) is abelian and canonically
   isomorphic to pi_1(N^D_•(BC)) — WITHOUT requiring C to be grouplike (because N^D_•(BC)
   is already connected and hence grouplike as an H-space).
4. For the non-grouplike discrete braided monoidal category (Nat, +, 0), pi_0(N_•) = Nat
   while pi_1(N^D_•) = Int = pi_2(N^S_•), so the first delooping strictly performs group
   completion whereas the second delooping is an exact shift.
5. For any abelian group A viewed as a discrete braided monoidal category C_A, the Duskin
   nerve N^D_•(BC_A) is simplicially isomorphic to the Eilenberg-MacLane complex K(A, 1),
   and the Street nerve N^S_•(BBC_A) is simplicially isomorphic to K(A, 2).
-/

namespace OMA.S_mo_401180

/-! ### Section 1: Small Categories, Monoidal Categories, and Braided Monoidal Categories -/

/-- A small category with explicit identity and associativity laws. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- A monoidal category equipped with tensor bifunctor, unit object, natural associator,
    left and right unitors, and the Mac Lane pentagon and triangle coherence axioms. -/
structure MonoidalCat where
  cat : SmallCat
  tensorObj : cat.Obj → cat.Obj → cat.Obj
  tensorHom : ∀ {X1 Y1 X2 Y2 : cat.Obj},
    cat.Hom X1 Y1 → cat.Hom X2 Y2 → cat.Hom (tensorObj X1 X2) (tensorObj Y1 Y2)
  unit : cat.Obj
  tensor_id : ∀ X Y : cat.Obj,
    tensorHom (cat.id X) (cat.id Y) = cat.id (tensorObj X Y)
  tensor_comp : ∀ {X1 Y1 Z1 X2 Y2 Z2 : cat.Obj}
    (f1 : cat.Hom X1 Y1) (g1 : cat.Hom Y1 Z1)
    (f2 : cat.Hom X2 Y2) (g2 : cat.Hom Y2 Z2),
    tensorHom (cat.comp f1 g1) (cat.comp f2 g2) =
      cat.comp (tensorHom f1 f2) (tensorHom g1 g2)
  assocFwd : ∀ X Y Z : cat.Obj,
    cat.Hom (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assocBwd : ∀ X Y Z : cat.Obj,
    cat.Hom (tensorObj X (tensorObj Y Z)) (tensorObj (tensorObj X Y) Z)
  assoc_fwd_bwd : ∀ X Y Z : cat.Obj,
    cat.comp (assocFwd X Y Z) (assocBwd X Y Z) = cat.id (tensorObj (tensorObj X Y) Z)
  assoc_bwd_fwd : ∀ X Y Z : cat.Obj,
    cat.comp (assocBwd X Y Z) (assocFwd X Y Z) = cat.id (tensorObj X (tensorObj Y Z))
  assoc_nat : ∀ {X1 X2 Y1 Y2 Z1 Z2 : cat.Obj}
    (f : cat.Hom X1 X2) (g : cat.Hom Y1 Y2) (h : cat.Hom Z1 Z2),
    cat.comp (tensorHom (tensorHom f g) h) (assocFwd X2 Y2 Z2) =
      cat.comp (assocFwd X1 Y1 Z1) (tensorHom f (tensorHom g h))
  luFwd : ∀ X : cat.Obj, cat.Hom (tensorObj unit X) X
  luBwd : ∀ X : cat.Obj, cat.Hom X (tensorObj unit X)
  lu_fwd_bwd : ∀ X : cat.Obj, cat.comp (luFwd X) (luBwd X) = cat.id (tensorObj unit X)
  lu_bwd_fwd : ∀ X : cat.Obj, cat.comp (luBwd X) (luFwd X) = cat.id X
  lu_nat : ∀ {X Y : cat.Obj} (f : cat.Hom X Y),
    cat.comp (tensorHom (cat.id unit) f) (luFwd Y) = cat.comp (luFwd X) f
  ruFwd : ∀ X : cat.Obj, cat.Hom (tensorObj X unit) X
  ruBwd : ∀ X : cat.Obj, cat.Hom X (tensorObj X unit)
  ru_fwd_bwd : ∀ X : cat.Obj, cat.comp (ruFwd X) (ruBwd X) = cat.id (tensorObj X unit)
  ru_bwd_fwd : ∀ X : cat.Obj, cat.comp (ruBwd X) (ruFwd X) = cat.id X
  ru_nat : ∀ {X Y : cat.Obj} (f : cat.Hom X Y),
    cat.comp (tensorHom f (cat.id unit)) (ruFwd Y) = cat.comp (ruFwd X) f
  pentagon : ∀ W X Y Z : cat.Obj,
    cat.comp (tensorHom (assocFwd W X Y) (cat.id Z))
      (cat.comp (assocFwd W (tensorObj X Y) Z) (tensorHom (cat.id W) (assocFwd X Y Z))) =
    cat.comp (assocFwd (tensorObj W X) Y Z) (assocFwd W X (tensorObj Y Z))
  triangle : ∀ X Y : cat.Obj,
    cat.comp (assocFwd X unit Y) (tensorHom (cat.id X) (luFwd Y)) =
      tensorHom (ruFwd X) (cat.id Y)

/-- A braided monoidal category: a monoidal category with a natural braiding isomorphism
    satisfying both Mac Lane hexagon coherence axioms. -/
structure BraidedMonoidalCat where
  mon : MonoidalCat
  braidFwd : ∀ X Y : mon.cat.Obj,
    mon.cat.Hom (mon.tensorObj X Y) (mon.tensorObj Y X)
  braidBwd : ∀ X Y : mon.cat.Obj,
    mon.cat.Hom (mon.tensorObj Y X) (mon.tensorObj X Y)
  braid_fwd_bwd : ∀ X Y : mon.cat.Obj,
    mon.cat.comp (braidFwd X Y) (braidBwd X Y) = mon.cat.id (mon.tensorObj X Y)
  braid_bwd_fwd : ∀ X Y : mon.cat.Obj,
    mon.cat.comp (braidBwd X Y) (braidFwd X Y) = mon.cat.id (mon.tensorObj Y X)
  braid_nat : ∀ {X1 X2 Y1 Y2 : mon.cat.Obj}
    (f : mon.cat.Hom X1 X2) (g : mon.cat.Hom Y1 Y2),
    mon.cat.comp (mon.tensorHom f g) (braidFwd X2 Y2) =
      mon.cat.comp (braidFwd X1 Y1) (mon.tensorHom g f)
  hexagon1 : ∀ X Y Z : mon.cat.Obj,
    mon.cat.comp (mon.assocFwd X Y Z)
      (mon.cat.comp (braidFwd X (mon.tensorObj Y Z)) (mon.assocFwd Y Z X)) =
    mon.cat.comp (mon.tensorHom (braidFwd X Y) (mon.cat.id Z))
      (mon.cat.comp (mon.assocFwd Y X Z) (mon.tensorHom (mon.cat.id Y) (braidFwd X Z)))
  hexagon2 : ∀ X Y Z : mon.cat.Obj,
    mon.cat.comp (mon.assocBwd X Y Z)
      (mon.cat.comp (braidFwd (mon.tensorObj X Y) Z) (mon.assocBwd Z X Y)) =
    mon.cat.comp (mon.tensorHom (mon.cat.id X) (braidFwd Y Z))
      (mon.cat.comp (mon.assocBwd X Z Y) (mon.tensorHom (braidFwd X Z) (mon.cat.id Y)))

/-! ### Section 2: Monoids, Groups, Abelian Groups, and Group Completion -/

/-- A monoid structure on a type. -/
structure MonoidObj where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a

/-- A group structure extending a monoid. -/
structure GroupObj extends MonoidObj where
  inv : Carrier → Carrier
  mul_left_inv : ∀ a : Carrier, mul (inv a) a = one
  mul_right_inv : ∀ a : Carrier, mul a (inv a) = one

/-- An abelian group structure. -/
structure AbGroupObj extends GroupObj where
  mul_comm : ∀ a b : Carrier, mul a b = mul b a

/-- A monoid homomorphism. -/
structure MonoidHom (M N : MonoidObj) where
  toFun : M.Carrier → N.Carrier
  map_one : toFun M.one = N.one
  map_mul : ∀ a b : M.Carrier, toFun (M.mul a b) = N.mul (toFun a) (toFun b)

/-- A group homomorphism. -/
structure GroupHom (G H : GroupObj) where
  toFun : G.Carrier → H.Carrier
  map_one : toFun G.one = H.one
  map_mul : ∀ a b : G.Carrier, toFun (G.mul a b) = H.mul (toFun a) (toFun b)

/-- A group isomorphism. -/
structure GroupIso (G H : GroupObj) where
  toHom : GroupHom G H
  invHom : GroupHom H G
  left_inv : ∀ x : G.Carrier, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y : H.Carrier, toHom.toFun (invHom.toFun y) = y

/-- A monoid isomorphism. -/
structure MonoidIso (M N : MonoidObj) where
  toHom : MonoidHom M N
  invHom : MonoidHom N M
  left_inv : ∀ x : M.Carrier, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y : N.Carrier, toHom.toFun (invHom.toFun y) = y

/-- A monoid is grouplike if every element admits a two-sided inverse. -/
def IsGrouplike (M : MonoidObj) : Prop :=
  ∀ x : M.Carrier, ∃ y : M.Carrier, M.mul x y = M.one ∧ M.mul y x = M.one

/-- Universal property of the Grothendieck group completion of a monoid M:
    every monoid homomorphism M -> H into a group H factors uniquely through eta : M -> G. -/
def IsGroupCompletion (M : MonoidObj) (G : GroupObj)
    (η : MonoidHom M G.toMonoidObj) : Prop :=
  ∀ (H : GroupObj) (f : MonoidHom M H.toMonoidObj),
    ∃ g : GroupHom G H,
      (∀ m : M.Carrier, g.toFun (η.toFun m) = f.toFun m) ∧
      ∀ g' : GroupHom G H,
        (∀ m : M.Carrier, g'.toFun (η.toFun m) = f.toFun m) →
        ∀ x : G.Carrier, g'.toFun x = g.toFun x

/-- Bijectivity of a function. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y : α, f x = f y → x = y) ∧ (∀ y : β, ∃ x : α, f x = y)

/-! ### Section 3: 3-Truncated Simplicial Sets and Simplicial Isomorphisms -/

/-- A 3-truncated simplicial set with exact face maps, degeneracies, and simplicial identities. -/
structure SimplicialSet3 where
  S0 : Type
  S1 : Type
  S2 : Type
  S3 : Type
  d0_1 : S1 → S0
  d1_1 : S1 → S0
  s0_0 : S0 → S1
  d0_2 : S2 → S1
  d1_2 : S2 → S1
  d2_2 : S2 → S1
  s0_1 : S1 → S2
  s1_1 : S1 → S2
  d0_3 : S3 → S2
  d1_3 : S3 → S2
  d2_3 : S3 → S2
  d3_3 : S3 → S2
  d0_s0_0 : ∀ x : S0, d0_1 (s0_0 x) = x
  d1_s0_0 : ∀ x : S0, d1_1 (s0_0 x) = x
  d0_d0_2 : ∀ σ : S2, d0_1 (d0_2 σ) = d0_1 (d1_2 σ)
  d0_d2_2 : ∀ σ : S2, d0_1 (d2_2 σ) = d1_1 (d0_2 σ)
  d1_d1_2 : ∀ σ : S2, d1_1 (d1_2 σ) = d1_1 (d2_2 σ)
  d0_s0_1 : ∀ e : S1, d0_2 (s0_1 e) = e
  d1_s0_1 : ∀ e : S1, d1_2 (s0_1 e) = e
  d2_s0_1 : ∀ e : S1, d2_2 (s0_1 e) = s0_0 (d1_1 e)
  d0_s1_1 : ∀ e : S1, d0_2 (s1_1 e) = s0_0 (d0_1 e)
  d1_s1_1 : ∀ e : S1, d1_2 (s1_1 e) = e
  d2_s1_1 : ∀ e : S1, d2_2 (s1_1 e) = e
  d0_d0_3 : ∀ τ : S3, d0_2 (d0_3 τ) = d0_2 (d1_3 τ)
  d0_d2_3 : ∀ τ : S3, d0_2 (d2_3 τ) = d1_2 (d0_3 τ)
  d0_d3_3 : ∀ τ : S3, d0_2 (d3_3 τ) = d2_2 (d0_3 τ)
  d1_d1_3 : ∀ τ : S3, d1_2 (d1_3 τ) = d1_2 (d2_3 τ)
  d1_d3_3 : ∀ τ : S3, d1_2 (d3_3 τ) = d2_2 (d1_3 τ)
  d2_d2_3 : ∀ τ : S3, d2_2 (d2_3 τ) = d2_2 (d3_3 τ)

/-- An isomorphism of 3-truncated simplicial sets commuting with all face and degeneracy maps. -/
structure SimplicialIso3 (X Y : SimplicialSet3) where
  f0 : X.S0 → Y.S0
  g0 : Y.S0 → X.S0
  f1 : X.S1 → Y.S1
  g1 : Y.S1 → X.S1
  f2 : X.S2 → Y.S2
  g2 : Y.S2 → X.S2
  f3 : X.S3 → Y.S3
  g3 : Y.S3 → X.S3
  fg0 : ∀ x, g0 (f0 x) = x
  gf0 : ∀ y, f0 (g0 y) = y
  fg1 : ∀ x, g1 (f1 x) = x
  gf1 : ∀ y, f1 (g1 y) = y
  fg2 : ∀ x, g2 (f2 x) = x
  gf2 : ∀ y, f2 (g2 y) = y
  fg3 : ∀ x, g3 (f3 x) = x
  gf3 : ∀ y, f3 (g3 y) = y
  map_d0_1 : ∀ e, f0 (X.d0_1 e) = Y.d0_1 (f1 e)
  map_d1_1 : ∀ e, f0 (X.d1_1 e) = Y.d1_1 (f1 e)
  map_s0_0 : ∀ x, f1 (X.s0_0 x) = Y.s0_0 (f0 x)
  map_d0_2 : ∀ σ, f1 (X.d0_2 σ) = Y.d0_2 (f2 σ)
  map_d1_2 : ∀ σ, f1 (X.d1_2 σ) = Y.d1_2 (f2 σ)
  map_d2_2 : ∀ σ, f1 (X.d2_2 σ) = Y.d2_2 (f2 σ)
  map_s0_1 : ∀ e, f2 (X.s0_1 e) = Y.s0_1 (f1 e)
  map_s1_1 : ∀ e, f2 (X.s1_1 e) = Y.s1_1 (f1 e)
  map_d0_3 : ∀ τ, f2 (X.d0_3 τ) = Y.d0_3 (f3 τ)
  map_d1_3 : ∀ τ, f2 (X.d1_3 τ) = Y.d1_3 (f3 τ)
  map_d2_3 : ∀ τ, f2 (X.d2_3 τ) = Y.d2_3 (f3 τ)
  map_d3_3 : ∀ τ, f2 (X.d3_3 τ) = Y.d3_3 (f3 τ)

/-! ### Section 4: The Three Nerves — Ordinary, Duskin (BC), and Street (BBC) -/

/-- 1-simplices of the ordinary nerve N_•(C): morphisms X -> Y. -/
structure Nerve1 (C : SmallCat) where
  src : C.Obj
  tgt : C.Obj
  hom : C.Hom src tgt

/-- 2-simplices of the ordinary nerve N_•(C): composable pairs X -> Y -> Z. -/
structure Nerve2 (C : SmallCat) where
  v0 : C.Obj
  v1 : C.Obj
  v2 : C.Obj
  f01 : C.Hom v0 v1
  f12 : C.Hom v1 v2

/-- 3-simplices of the ordinary nerve N_•(C): composable triples W -> X -> Y -> Z. -/
structure Nerve3 (C : SmallCat) where
  v0 : C.Obj
  v1 : C.Obj
  v2 : C.Obj
  v3 : C.Obj
  f01 : C.Hom v0 v1
  f12 : C.Hom v1 v2
  f23 : C.Hom v2 v3

/-- The ordinary nerve N_•(C) of a small category C. -/
def ordinaryNerve (C : SmallCat) : SimplicialSet3 where
  S0 := C.Obj
  S1 := Nerve1 C
  S2 := Nerve2 C
  S3 := Nerve3 C
  d0_1 := fun e => e.tgt
  d1_1 := fun e => e.src
  s0_0 := fun X => ⟨X, X, C.id X⟩
  d0_2 := fun σ => ⟨σ.v1, σ.v2, σ.f12⟩
  d1_2 := fun σ => ⟨σ.v0, σ.v2, C.comp σ.f01 σ.f12⟩
  d2_2 := fun σ => ⟨σ.v0, σ.v1, σ.f01⟩
  s0_1 := fun e => ⟨e.src, e.src, e.tgt, C.id e.src, e.hom⟩
  s1_1 := fun e => ⟨e.src, e.tgt, e.tgt, e.hom, C.id e.tgt⟩
  d0_3 := fun τ => ⟨τ.v1, τ.v2, τ.v3, τ.f12, τ.f23⟩
  d1_3 := fun τ => ⟨τ.v0, τ.v2, τ.v3, C.comp τ.f01 τ.f12, τ.f23⟩
  d2_3 := fun τ => ⟨τ.v0, τ.v1, τ.v3, τ.f01, C.comp τ.f12 τ.f23⟩
  d3_3 := fun τ => ⟨τ.v0, τ.v1, τ.v2, τ.f01, τ.f12⟩
  d0_s0_0 := fun _ => rfl
  d1_s0_0 := fun _ => rfl
  d0_d0_2 := fun _ => rfl
  d0_d2_2 := fun _ => rfl
  d1_d1_2 := fun _ => rfl
  d0_s0_1 := fun _ => rfl
  d1_s0_1 := fun e => by cases e; simp [C.id_comp]
  d2_s0_1 := fun _ => rfl
  d0_s1_1 := fun _ => rfl
  d1_s1_1 := fun e => by cases e; simp [C.comp_id]
  d2_s1_1 := fun _ => rfl
  d0_d0_3 := fun _ => rfl
  d0_d2_3 := fun _ => rfl
  d0_d3_3 := fun _ => rfl
  d1_d1_3 := fun τ => by cases τ; simp [C.comp_assoc]
  d1_d3_3 := fun _ => rfl
  d2_d2_3 := fun _ => rfl

/-- 2-simplices of the Duskin nerve N^D_•(BC) of the delooping bicategory BC:
    three objects X01, X12, X02 with a 2-cell alpha : X01 ⊗ X12 -> X02 (Kerodon, Tag 00FJ). -/
structure Duskin2 (M : MonoidalCat) where
  X01 : M.cat.Obj
  X12 : M.cat.Obj
  X02 : M.cat.Obj
  cell : M.cat.Hom (M.tensorObj X01 X12) X02

/-- 3-simplices of the Duskin nerve N^D_•(BC): six 1-cells and four 2-cells satisfying
    the exact associativity coherence equation in M. -/
structure Duskin3 (M : MonoidalCat) where
  X01 : M.cat.Obj
  X12 : M.cat.Obj
  X23 : M.cat.Obj
  X02 : M.cat.Obj
  X13 : M.cat.Obj
  X03 : M.cat.Obj
  c012 : M.cat.Hom (M.tensorObj X01 X12) X02
  c123 : M.cat.Hom (M.tensorObj X12 X23) X13
  c023 : M.cat.Hom (M.tensorObj X02 X23) X03
  c013 : M.cat.Hom (M.tensorObj X01 X13) X03
  coh :
    M.cat.comp (M.tensorHom c012 (M.cat.id X23)) c023 =
    M.cat.comp (M.assocFwd X01 X12 X23)
      (M.cat.comp (M.tensorHom (M.cat.id X01) c123) c013)

/-- The Duskin nerve N^D_•(BC) of the one-object delooping bicategory BC (Kerodon, Tag 00FJ). -/
def duskinNerve (M : MonoidalCat) : SimplicialSet3 where
  S0 := Unit
  S1 := M.cat.Obj
  S2 := Duskin2 M
  S3 := Duskin3 M
  d0_1 := fun _ => ()
  d1_1 := fun _ => ()
  s0_0 := fun _ => M.unit
  d0_2 := fun σ => σ.X12
  d1_2 := fun σ => σ.X02
  d2_2 := fun σ => σ.X01
  s0_1 := fun X => ⟨M.unit, X, X, M.luFwd X⟩
  s1_1 := fun X => ⟨X, M.unit, X, M.ruFwd X⟩
  d0_3 := fun τ => ⟨τ.X12, τ.X23, τ.X13, τ.c123⟩
  d1_3 := fun τ => ⟨τ.X02, τ.X23, τ.X03, τ.c023⟩
  d2_3 := fun τ => ⟨τ.X01, τ.X13, τ.X03, τ.c013⟩
  d3_3 := fun τ => ⟨τ.X01, τ.X12, τ.X02, τ.c012⟩
  d0_s0_0 := fun () => rfl
  d1_s0_0 := fun () => rfl
  d0_d0_2 := fun _ => rfl
  d0_d2_2 := fun _ => rfl
  d1_d1_2 := fun _ => rfl
  d0_s0_1 := fun _ => rfl
  d1_s0_1 := fun _ => rfl
  d2_s0_1 := fun _ => rfl
  d0_s1_1 := fun _ => rfl
  d1_s1_1 := fun _ => rfl
  d2_s1_1 := fun _ => rfl
  d0_d0_3 := fun _ => rfl
  d0_d2_3 := fun _ => rfl
  d0_d3_3 := fun _ => rfl
  d1_d1_3 := fun _ => rfl
  d1_d3_3 := fun _ => rfl
  d2_d2_3 := fun _ => rfl

/-- 3-simplices of the Street nerve N^S_•(BBC) of the double delooping tricategory BBC:
    four 2-cells X012, X023, X013, X123 with a 3-cell X023 ⊗ X012 -> X013 ⊗ X123. -/
structure Street3 (B : BraidedMonoidalCat) where
  X012 : B.mon.cat.Obj
  X023 : B.mon.cat.Obj
  X013 : B.mon.cat.Obj
  X123 : B.mon.cat.Obj
  cell : B.mon.cat.Hom (B.mon.tensorObj X023 X012) (B.mon.tensorObj X013 X123)

/-- The Street nerve N^S_•(BBC) of the double delooping tricategory BBC of a braided
    monoidal category B. -/
def streetNerve (B : BraidedMonoidalCat) : SimplicialSet3 where
  S0 := Unit
  S1 := Unit
  S2 := B.mon.cat.Obj
  S3 := Street3 B
  d0_1 := fun _ => ()
  d1_1 := fun _ => ()
  s0_0 := fun _ => ()
  d0_2 := fun _ => ()
  d1_2 := fun _ => ()
  d2_2 := fun _ => ()
  s0_1 := fun _ => B.mon.unit
  s1_1 := fun _ => B.mon.unit
  d0_3 := fun τ => τ.X123
  d1_3 := fun τ => τ.X023
  d2_3 := fun τ => τ.X013
  d3_3 := fun τ => τ.X012
  d0_s0_0 := fun () => rfl
  d1_s0_0 := fun () => rfl
  d0_d0_2 := fun _ => rfl
  d0_d2_2 := fun _ => rfl
  d1_d1_2 := fun _ => rfl
  d0_s0_1 := fun () => rfl
  d1_s0_1 := fun () => rfl
  d2_s0_1 := fun () => rfl
  d0_s1_1 := fun () => rfl
  d1_s1_1 := fun () => rfl
  d2_s1_1 := fun () => rfl
  d0_d0_3 := fun _ => rfl
  d0_d2_3 := fun _ => rfl
  d0_d3_3 := fun _ => rfl
  d1_d1_3 := fun _ => rfl
  d1_d3_3 := fun _ => rfl
  d2_d2_3 := fun _ => rfl

/-! ### Section 5: Simplicial Homotopy Invariants pi_0, pi_1, and pi_2 -/

/-- Edge-connectivity relation on 0-simplices of a simplicial set. -/
inductive Pi0Rel (X : SimplicialSet3) : X.S0 → X.S0 → Prop where
  | edge (e : X.S1) : Pi0Rel X (X.d1_1 e) (X.d0_1 e)

/-- The set of path components pi_0(X) of a simplicial set X. -/
def pi0 (X : SimplicialSet3) : Type := Quot (Pi0Rel X)

/-- Monoid structure on pi_0(N_•(M)) induced by the tensor product of a monoidal category M. -/
def pi0Monoid (M : MonoidalCat) : MonoidObj where
  Carrier := pi0 (ordinaryNerve M.cat)
  mul := fun a b =>
    Quot.liftOn a
      (fun X => Quot.liftOn b
        (fun Y => Quot.mk (Pi0Rel (ordinaryNerve M.cat)) (M.tensorObj X Y))
        (fun _ _ h => by
          cases h with
          | edge e =>
            exact Quot.sound (Pi0Rel.edge (X := ordinaryNerve M.cat)
              (Nerve1.mk (M.tensorObj X e.src) (M.tensorObj X e.tgt)
                (M.tensorHom (M.cat.id X) e.hom)))))
      (fun _ _ h => by
        induction b using Quot.ind with
        | _ Y =>
          cases h with
          | edge e =>
            exact Quot.sound (Pi0Rel.edge (X := ordinaryNerve M.cat)
              (Nerve1.mk (M.tensorObj e.src Y) (M.tensorObj e.tgt Y)
                (M.tensorHom e.hom (M.cat.id Y)))))
  one := Quot.mk (Pi0Rel (ordinaryNerve M.cat)) M.unit
  mul_assoc := fun a b c => by
    induction a using Quot.ind with | _ X =>
    induction b using Quot.ind with | _ Y =>
    induction c using Quot.ind with | _ Z =>
    exact Quot.sound (Pi0Rel.edge (X := ordinaryNerve M.cat)
      (Nerve1.mk (M.tensorObj (M.tensorObj X Y) Z)
        (M.tensorObj X (M.tensorObj Y Z)) (M.assocFwd X Y Z)))
  one_mul := fun a => by
    induction a using Quot.ind with | _ X =>
    exact Quot.sound (Pi0Rel.edge (X := ordinaryNerve M.cat)
      (Nerve1.mk (M.tensorObj M.unit X) X (M.luFwd X)))
  mul_one := fun a => by
    induction a using Quot.ind with | _ X =>
    exact Quot.sound (Pi0Rel.edge (X := ordinaryNerve M.cat)
      (Nerve1.mk (M.tensorObj X M.unit) X (M.ruFwd X)))

/-- Signed letters (forward or backward generators) for simplicial edge-path / 2-sphere groups. -/
inductive SignedGen (α : Type) where
  | pos : α → SignedGen α
  | neg : α → SignedGen α

/-- Formal inverse of a word of signed generators. -/
def wordInv {α : Type} : List (SignedGen α) → List (SignedGen α)
  | [] => []
  | SignedGen.pos a :: rest => wordInv rest ++ [SignedGen.neg a]
  | SignedGen.neg a :: rest => wordInv rest ++ [SignedGen.pos a]

/-- Fundamental group relations on 1-simplex edge words for a reduced simplicial set (S0 = Unit). -/
inductive Pi1Rel (X : SimplicialSet3) : List (SignedGen X.S1) → List (SignedGen X.S1) → Prop where
  | cancel_pos_neg (u v : List (SignedGen X.S1)) (e : X.S1) :
      Pi1Rel X (u ++ [SignedGen.pos e, SignedGen.neg e] ++ v) (u ++ v)
  | cancel_neg_pos (u v : List (SignedGen X.S1)) (e : X.S1) :
      Pi1Rel X (u ++ [SignedGen.neg e, SignedGen.pos e] ++ v) (u ++ v)
  | degen (u v : List (SignedGen X.S1)) (x : X.S0) :
      Pi1Rel X (u ++ [SignedGen.pos (X.s0_0 x)] ++ v) (u ++ v)
  | simplex2 (u v : List (SignedGen X.S1)) (σ : X.S2) :
      Pi1Rel X (u ++ [SignedGen.pos (X.d2_2 σ), SignedGen.pos (X.d0_2 σ)] ++ v)
               (u ++ [SignedGen.pos (X.d1_2 σ)] ++ v)

/-- Generic quotient group on words of signed generators modulo a congruence-closed
    cancellation relation R. -/
def wordGroup {α : Type} (R : List (SignedGen α) → List (SignedGen α) → Prop)
    (h_pn : ∀ u v a, R (u ++ [SignedGen.pos a, SignedGen.neg a] ++ v) (u ++ v))
    (h_np : ∀ u v a, R (u ++ [SignedGen.neg a, SignedGen.pos a] ++ v) (u ++ v))
    (h_app : ∀ {w1 w2} (u v), R w1 w2 → R (u ++ w1 ++ v) (u ++ w2 ++ v)) : GroupObj :=
  let hleft : ∀ w : List (SignedGen α), Quot.mk R (wordInv w ++ w) = Quot.mk R [] := fun w => by
    induction w with
    | nil => rfl
    | cons g rest ih =>
      cases g with
      | pos a =>
        change Quot.mk R ((wordInv rest ++ [SignedGen.neg a]) ++ (SignedGen.pos a :: rest)) = _
        have h1 : (wordInv rest ++ [SignedGen.neg a]) ++ (SignedGen.pos a :: rest) =
            wordInv rest ++ [SignedGen.neg a, SignedGen.pos a] ++ rest := by
          simp [List.append_assoc]
        rw [h1]
        exact (Quot.sound (h_np (wordInv rest) rest a)).trans ih
      | neg a =>
        change Quot.mk R ((wordInv rest ++ [SignedGen.pos a]) ++ (SignedGen.neg a :: rest)) = _
        have h1 : (wordInv rest ++ [SignedGen.pos a]) ++ (SignedGen.neg a :: rest) =
            wordInv rest ++ [SignedGen.pos a, SignedGen.neg a] ++ rest := by
          simp [List.append_assoc]
        rw [h1]
        exact (Quot.sound (h_pn (wordInv rest) rest a)).trans ih
  let hright : ∀ w : List (SignedGen α), Quot.mk R (w ++ wordInv w) = Quot.mk R [] := fun w => by
    induction w with
    | nil => rfl
    | cons g rest ih =>
      cases g with
      | pos a =>
        change Quot.mk R ((SignedGen.pos a :: rest) ++ (wordInv rest ++ [SignedGen.neg a])) = _
        have hmid : Quot.mk R ([SignedGen.pos a] ++ (rest ++ wordInv rest) ++ [SignedGen.neg a]) =
            Quot.mk R ([SignedGen.pos a] ++ [] ++ [SignedGen.neg a]) :=
          congrArg
            (Quot.lift (fun t => Quot.mk R ([SignedGen.pos a] ++ t ++ [SignedGen.neg a]))
              (fun _ _ hr => Quot.sound (h_app [SignedGen.pos a] [SignedGen.neg a] hr))) ih
        have h1 : (SignedGen.pos a :: rest) ++ (wordInv rest ++ [SignedGen.neg a]) =
            [SignedGen.pos a] ++ (rest ++ wordInv rest) ++ [SignedGen.neg a] := by
          simp [List.append_assoc]
        rw [h1, hmid]
        simpa using Quot.sound (h_pn [] [] a)
      | neg a =>
        change Quot.mk R ((SignedGen.neg a :: rest) ++ (wordInv rest ++ [SignedGen.pos a])) = _
        have hmid : Quot.mk R ([SignedGen.neg a] ++ (rest ++ wordInv rest) ++ [SignedGen.pos a]) =
            Quot.mk R ([SignedGen.neg a] ++ [] ++ [SignedGen.pos a]) :=
          congrArg
            (Quot.lift (fun t => Quot.mk R ([SignedGen.neg a] ++ t ++ [SignedGen.pos a]))
              (fun _ _ hr => Quot.sound (h_app [SignedGen.neg a] [SignedGen.pos a] hr))) ih
        have h1 : (SignedGen.neg a :: rest) ++ (wordInv rest ++ [SignedGen.pos a]) =
            [SignedGen.neg a] ++ (rest ++ wordInv rest) ++ [SignedGen.pos a] := by
          simp [List.append_assoc]
        rw [h1, hmid]
        simpa using Quot.sound (h_np [] [] a)
  { Carrier := Quot R
    mul := fun a b =>
      Quot.liftOn a
        (fun u => Quot.liftOn b (fun v => Quot.mk R (u ++ v))
          (fun _ _ hr => by simpa [List.append_assoc] using Quot.sound (h_app u [] hr)))
        (fun _ _ hr => by
          induction b using Quot.ind with | _ v =>
          simpa [List.append_assoc] using Quot.sound (h_app [] v hr))
    one := Quot.mk R []
    inv := fun a => Quot.liftOn a (fun w => Quot.mk R (wordInv w)) (fun w1 w2 hr => by
      have h1 : Quot.mk R ((wordInv w1 ++ w1) ++ wordInv w2) =
          Quot.mk R (wordInv w1 ++ (w2 ++ wordInv w2)) := by
        simpa [List.append_assoc] using Quot.sound (h_app (wordInv w1) (wordInv w2) hr)
      have hL : Quot.mk R ((wordInv w1 ++ w1) ++ wordInv w2) = Quot.mk R (wordInv w2) :=
        congrArg
          (Quot.lift (fun t => Quot.mk R (t ++ wordInv w2))
            (fun _ _ h => by simpa [List.append_assoc] using Quot.sound (h_app [] (wordInv w2) h)))
          (hleft w1)
      have hR : Quot.mk R (wordInv w1 ++ (w2 ++ wordInv w2)) = Quot.mk R (wordInv w1) := by
        simpa [List.append_nil] using congrArg
          (Quot.lift (fun t => Quot.mk R (wordInv w1 ++ t))
            (fun _ _ h => by simpa [List.append_assoc] using Quot.sound (h_app (wordInv w1) [] h)))
          (hright w2)
      exact hR.symm.trans (h1.symm.trans hL))
    mul_assoc := fun a b c => by
      induction a using Quot.ind with | _ u =>
      induction b using Quot.ind with | _ v =>
      induction c using Quot.ind with | _ w =>
      change Quot.mk R ((u ++ v) ++ w) = Quot.mk R (u ++ (v ++ w))
      rw [List.append_assoc]
    one_mul := fun a => by
      induction a using Quot.ind with | _ u => rfl
    mul_one := fun a => by
      induction a using Quot.ind with | _ u =>
      change Quot.mk R (u ++ []) = Quot.mk R u
      rw [List.append_nil]
    mul_left_inv := fun a => by
      induction a using Quot.ind with | _ u => exact hleft u
    mul_right_inv := fun a => by
      induction a using Quot.ind with | _ u => exact hright u }

/-- The edge-path fundamental group pi_1(X) of a reduced simplicial set X (with X.S0 = Unit). -/
def pi1Reduced (X : SimplicialSet3) : GroupObj :=
  wordGroup (Pi1Rel X)
    (fun u v e => Pi1Rel.cancel_pos_neg u v e)
    (fun u v e => Pi1Rel.cancel_neg_pos u v e)
    (fun u v h => by
      cases h with
      | cancel_pos_neg a b e =>
        simpa [List.append_assoc] using Pi1Rel.cancel_pos_neg (X := X) (u ++ a) (b ++ v) e
      | cancel_neg_pos a b e =>
        simpa [List.append_assoc] using Pi1Rel.cancel_neg_pos (X := X) (u ++ a) (b ++ v) e
      | degen a b x =>
        simpa [List.append_assoc] using Pi1Rel.degen (X := X) (u ++ a) (b ++ v) x
      | simplex2 a b σ =>
        simpa [List.append_assoc] using Pi1Rel.simplex2 (X := X) (u ++ a) (b ++ v) σ)

/-- Second homotopy group relations on 2-simplex words for a doubly-reduced simplicial set
    (X.S0 = Unit and X.S1 = Unit): generated by 2-simplices modulo degeneracies and the
    3-simplex boundary equation [d1_3 tau] * [d3_3 tau] = [d2_3 tau] * [d0_3 tau]. -/
inductive Pi2Rel (X : SimplicialSet3) : List (SignedGen X.S2) → List (SignedGen X.S2) → Prop where
  | cancel_pos_neg (u v : List (SignedGen X.S2)) (σ : X.S2) :
      Pi2Rel X (u ++ [SignedGen.pos σ, SignedGen.neg σ] ++ v) (u ++ v)
  | cancel_neg_pos (u v : List (SignedGen X.S2)) (σ : X.S2) :
      Pi2Rel X (u ++ [SignedGen.neg σ, SignedGen.pos σ] ++ v) (u ++ v)
  | degen0 (u v : List (SignedGen X.S2)) (e : X.S1) :
      Pi2Rel X (u ++ [SignedGen.pos (X.s0_1 e)] ++ v) (u ++ v)
  | degen1 (u v : List (SignedGen X.S2)) (e : X.S1) :
      Pi2Rel X (u ++ [SignedGen.pos (X.s1_1 e)] ++ v) (u ++ v)
  | simplex3 (u v : List (SignedGen X.S2)) (τ : X.S3) :
      Pi2Rel X (u ++ [SignedGen.pos (X.d1_3 τ), SignedGen.pos (X.d3_3 τ)] ++ v)
               (u ++ [SignedGen.pos (X.d2_3 τ), SignedGen.pos (X.d0_3 τ)] ++ v)

/-- The simplicial second homotopy group pi_2(X) of a doubly-reduced simplicial set X. -/
def pi2DoubleReduced (X : SimplicialSet3) : GroupObj :=
  wordGroup (Pi2Rel X)
    (fun u v σ => Pi2Rel.cancel_pos_neg u v σ)
    (fun u v σ => Pi2Rel.cancel_neg_pos u v σ)
    (fun u v h => by
      cases h with
      | cancel_pos_neg a b σ =>
        simpa [List.append_assoc] using Pi2Rel.cancel_pos_neg (X := X) (u ++ a) (b ++ v) σ
      | cancel_neg_pos a b σ =>
        simpa [List.append_assoc] using Pi2Rel.cancel_neg_pos (X := X) (u ++ a) (b ++ v) σ
      | degen0 a b e =>
        simpa [List.append_assoc] using Pi2Rel.degen0 (X := X) (u ++ a) (b ++ v) e
      | degen1 a b e =>
        simpa [List.append_assoc] using Pi2Rel.degen1 (X := X) (u ++ a) (b ++ v) e
      | simplex3 a b τ =>
        simpa [List.append_assoc] using Pi2Rel.simplex3 (X := X) (u ++ a) (b ++ v) τ)

/-! ### Section 6: Discrete Braided Monoidal Categories & Eilenberg-MacLane Models K(A,1), K(A,2) -/

/-- Discrete small category on a type alpha (morphisms are equalities). -/
def discreteCat (α : Type) : SmallCat where
  Obj := α
  Hom := fun x y => PLift (x = y)
  id := fun _ => ⟨rfl⟩
  comp := fun f g => ⟨f.down.trans g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- Discrete braided monoidal category associated to a commutative monoid M. -/
def discreteBraidedCat (M : MonoidObj) (hcomm : ∀ a b : M.Carrier, M.mul a b = M.mul b a) :
    BraidedMonoidalCat where
  mon := {
    cat := discreteCat M.Carrier
    tensorObj := M.mul
    tensorHom := fun f g => ⟨by rw [f.down, g.down]⟩
    unit := M.one
    tensor_id := fun _ _ => rfl
    tensor_comp := fun _ _ _ _ => rfl
    assocFwd := fun a b c => ⟨M.mul_assoc a b c⟩
    assocBwd := fun a b c => ⟨(M.mul_assoc a b c).symm⟩
    assoc_fwd_bwd := fun _ _ _ => rfl
    assoc_bwd_fwd := fun _ _ _ => rfl
    assoc_nat := fun _ _ _ => rfl
    luFwd := fun a => ⟨M.one_mul a⟩
    luBwd := fun a => ⟨(M.one_mul a).symm⟩
    lu_fwd_bwd := fun _ => rfl
    lu_bwd_fwd := fun _ => rfl
    lu_nat := fun _ => rfl
    ruFwd := fun a => ⟨M.mul_one a⟩
    ruBwd := fun a => ⟨(M.mul_one a).symm⟩
    ru_fwd_bwd := fun _ => rfl
    ru_bwd_fwd := fun _ => rfl
    ru_nat := fun _ => rfl
    pentagon := fun _ _ _ _ => rfl
    triangle := fun _ _ => rfl
  }
  braidFwd := fun a b => ⟨hcomm a b⟩
  braidBwd := fun a b => ⟨(hcomm a b).symm⟩
  braid_fwd_bwd := fun _ _ => rfl
  braid_bwd_fwd := fun _ _ => rfl
  braid_nat := fun _ _ => rfl
  hexagon1 := fun _ _ _ => rfl
  hexagon2 := fun _ _ _ => rfl

/-- Additive monoid (Nat, +, 0). -/
def natMonoid : MonoidObj where
  Carrier := Nat
  mul := Nat.add
  one := 0
  mul_assoc := Nat.add_assoc
  one_mul := Nat.zero_add
  mul_one := Nat.add_zero

/-- Additive group (Int, +, 0, -). -/
def intGroup : GroupObj where
  Carrier := Int
  mul := Int.add
  one := 0
  inv := Int.neg
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  mul_left_inv := Int.add_left_neg
  mul_right_inv := Int.add_right_neg

/-- 2-simplices of the Eilenberg-MacLane complex K(A, 1): 1-cocycles a01 + a12 = a02. -/
structure EMK1_2 (A : AbGroupObj) where
  a01 : A.Carrier
  a12 : A.Carrier
  a02 : A.Carrier
  cocycle : A.mul a01 a12 = a02

/-- 3-simplices of the Eilenberg-MacLane complex K(A, 1): coherent 1-cocycle tetrahedra. -/
structure EMK1_3 (A : AbGroupObj) where
  a01 : A.Carrier
  a12 : A.Carrier
  a23 : A.Carrier
  a02 : A.Carrier
  a13 : A.Carrier
  a03 : A.Carrier
  c012 : A.mul a01 a12 = a02
  c123 : A.mul a12 a23 = a13
  c023 : A.mul a02 a23 = a03
  c013 : A.mul a01 a13 = a03

/-- The 3-truncated Eilenberg-MacLane simplicial set K(A, 1) for an abelian group A. -/
def emK1 (A : AbGroupObj) : SimplicialSet3 where
  S0 := Unit
  S1 := A.Carrier
  S2 := EMK1_2 A
  S3 := EMK1_3 A
  d0_1 := fun _ => ()
  d1_1 := fun _ => ()
  s0_0 := fun _ => A.one
  d0_2 := fun σ => σ.a12
  d1_2 := fun σ => σ.a02
  d2_2 := fun σ => σ.a01
  s0_1 := fun a => ⟨A.one, a, a, A.one_mul a⟩
  s1_1 := fun a => ⟨a, A.one, a, A.mul_one a⟩
  d0_3 := fun τ => ⟨τ.a12, τ.a23, τ.a13, τ.c123⟩
  d1_3 := fun τ => ⟨τ.a02, τ.a23, τ.a03, τ.c023⟩
  d2_3 := fun τ => ⟨τ.a01, τ.a13, τ.a03, τ.c013⟩
  d3_3 := fun τ => ⟨τ.a01, τ.a12, τ.a02, τ.c012⟩
  d0_s0_0 := fun () => rfl
  d1_s0_0 := fun () => rfl
  d0_d0_2 := fun _ => rfl
  d0_d2_2 := fun _ => rfl
  d1_d1_2 := fun _ => rfl
  d0_s0_1 := fun _ => rfl
  d1_s0_1 := fun _ => rfl
  d2_s0_1 := fun _ => rfl
  d0_s1_1 := fun _ => rfl
  d1_s1_1 := fun _ => rfl
  d2_s1_1 := fun _ => rfl
  d0_d0_3 := fun _ => rfl
  d0_d2_3 := fun _ => rfl
  d0_d3_3 := fun _ => rfl
  d1_d1_3 := fun _ => rfl
  d1_d3_3 := fun _ => rfl
  d2_d2_3 := fun _ => rfl

/-- 3-simplices of the Eilenberg-MacLane complex K(A, 2): 2-cocycles a023 + a012 = a013 + a123. -/
structure EMK2_3 (A : AbGroupObj) where
  a012 : A.Carrier
  a023 : A.Carrier
  a013 : A.Carrier
  a123 : A.Carrier
  cocycle : A.mul a023 a012 = A.mul a013 a123

/-- The 3-truncated Eilenberg-MacLane simplicial set K(A, 2) for an abelian group A. -/
def emK2 (A : AbGroupObj) : SimplicialSet3 where
  S0 := Unit
  S1 := Unit
  S2 := A.Carrier
  S3 := EMK2_3 A
  d0_1 := fun _ => ()
  d1_1 := fun _ => ()
  s0_0 := fun _ => ()
  d0_2 := fun _ => ()
  d1_2 := fun _ => ()
  d2_2 := fun _ => ()
  s0_1 := fun _ => A.one
  s1_1 := fun _ => A.one
  d0_3 := fun τ => τ.a123
  d1_3 := fun τ => τ.a023
  d2_3 := fun τ => τ.a013
  d3_3 := fun τ => τ.a012
  d0_s0_0 := fun () => rfl
  d1_s0_0 := fun () => rfl
  d0_d0_2 := fun _ => rfl
  d0_d2_2 := fun _ => rfl
  d1_d1_2 := fun _ => rfl
  d0_s0_1 := fun () => rfl
  d1_s0_1 := fun () => rfl
  d2_s0_1 := fun () => rfl
  d0_s1_1 := fun () => rfl
  d1_s1_1 := fun () => rfl
  d2_s1_1 := fun () => rfl
  d0_d0_3 := fun _ => rfl
  d0_d2_3 := fun _ => rfl
  d0_d3_3 := fun _ => rfl
  d1_d1_3 := fun _ => rfl
  d1_d3_3 := fun _ => rfl
  d2_d2_3 := fun _ => rfl

/-! ### Section 7: Main Theorem -/

/-- Complete structural characterization of the relationship between the ordinary nerve
    N_•(C), the Duskin delooping nerve N^D_•(BC), and the Street double-delooping nerve
    N^S_•(BBC):
    1. (First delooping = group completion) For every monoidal category M, N^D_•(BM) is
       connected, pi_1(N^D_•(BM)) is the universal Grothendieck group completion of
       pi_0(N_•(M)), and the canonical comparison map pi_0(N_•(M)) -> pi_1(N^D_•(BM)) is
       a bijection iff pi_0(N_•(M)) is grouplike.
    2. (Second delooping = exact shift) For every braided monoidal category B, pi_0(N_•(B))
       is commutative, N^S_•(BBB) is simply connected (pi_0 and pi_1 are trivial), and
       pi_2(N^S_•(BBB)) is abelian and canonically isomorphic to pi_1(N^D_•(BB)) without
       any grouplike assumption on B.
    3. (Non-grouplike separation) For the discrete braided monoidal category (Nat, +, 0),
       pi_0(N_•) ~= Nat is not grouplike while pi_1(N^D_•) ~= Int ~= pi_2(N^S_•).
    4. (Eilenberg-MacLane delooping) For every abelian group A viewed as a discrete braided
       monoidal category C_A, N^D_•(BC_A) ~= K(A, 1) and N^S_•(BBC_A) ~= K(A, 2) as
       3-truncated simplicial sets, with pi_1(N^D_•(BC_A)) ~= A ~= pi_2(N^S_•(BBC_A)). -/
theorem main :
    (∀ M : MonoidalCat,
      (∀ x y : pi0 (duskinNerve M), x = y) ∧
      ∃ η : MonoidHom (pi0Monoid M) (pi1Reduced (duskinNerve M)).toMonoidObj,
        IsGroupCompletion (pi0Monoid M) (pi1Reduced (duskinNerve M)) η ∧
        (IsBijective η.toFun ↔ IsGrouplike (pi0Monoid M))) ∧
    (∀ B : BraidedMonoidalCat,
      (∀ a b : (pi0Monoid B.mon).Carrier,
        (pi0Monoid B.mon).mul a b = (pi0Monoid B.mon).mul b a) ∧
      (∀ x y : pi0 (streetNerve B), x = y) ∧
      (∀ x y : (pi1Reduced (streetNerve B)).Carrier, x = y) ∧
      (∀ a b : (pi2DoubleReduced (streetNerve B)).Carrier,
        (pi2DoubleReduced (streetNerve B)).mul a b =
        (pi2DoubleReduced (streetNerve B)).mul b a) ∧
      Nonempty (GroupIso (pi1Reduced (duskinNerve B.mon))
                         (pi2DoubleReduced (streetNerve B)))) ∧
    (let CN := discreteBraidedCat natMonoid Nat.add_comm;
      Nonempty (MonoidIso (pi0Monoid CN.mon) natMonoid) ∧
      ¬ IsGrouplike (pi0Monoid CN.mon) ∧
      Nonempty (GroupIso (pi1Reduced (duskinNerve CN.mon)) intGroup) ∧
      Nonempty (GroupIso (pi2DoubleReduced (streetNerve CN)) intGroup)) ∧
    (∀ A : AbGroupObj,
      let CA := discreteBraidedCat A.toGroupObj.toMonoidObj A.mul_comm;
      IsGrouplike (pi0Monoid CA.mon) ∧
      Nonempty (SimplicialIso3 (duskinNerve CA.mon) (emK1 A)) ∧
      Nonempty (SimplicialIso3 (streetNerve CA) (emK2 A)) ∧
      Nonempty (GroupIso (pi1Reduced (duskinNerve CA.mon)) A.toGroupObj) ∧
      Nonempty (GroupIso (pi2DoubleReduced (streetNerve CA)) A.toGroupObj)) := by
  sorry

end OMA.S_mo_401180
