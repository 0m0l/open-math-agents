import Mathlib.Init

/-!
# Inverting interval projections and invariance of presheaves

Source: https://mathoverflow.net/questions/155690

For the first question, specialize the cylinder to X times the affine line.
A presheaf on a category where the projection is invertible must send it to a
bijection. More generally, for an invariant presheaf on the original category,
both endpoint maps act by the inverse of projection pullback. Consequently
elementary affine-line homotopies induce equal maps. This explains the
necessity of invariance for theories descending through that localization.

The other clauses give elementary examples involving polynomial coefficients,
pointed types, smash products and conjugacy. They do not construct the motivic
homotopy category or compute motivic homotopy groups.
-/

namespace OMA.S_mo_155690

structure Bijection (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

structure A1SiteData (Obj : Type) where
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  cyl : Obj → Obj
  proj : ∀ X, Hom (cyl X) X
  i0 : ∀ X, Hom X (cyl X)
  i1 : ∀ X, Hom X (cyl X)
  proj_i0 : ∀ X, comp (proj X) (i0 X) = id X
  proj_i1 : ∀ X, comp (proj X) (i1 X) = id X

structure Presheaf {Obj : Type} (S : A1SiteData Obj) where
  val : Obj → Type
  map : ∀ {X Y}, S.Hom X Y → val Y → val X
  map_id : ∀ X (a : val X), map (S.id X) a = a
  map_comp : ∀ {X Y Z} (g : S.Hom Y Z) (f : S.Hom X Y) (a : val Z),
    map (S.comp g f) a = map f (map g a)

def ElemA1Homotopic {Obj : Type} {S : A1SiteData Obj} {X Y : Obj} (f g : S.Hom X Y) : Prop :=
  ∃ H : S.Hom (S.cyl X) Y, S.comp H (S.i0 X) = f ∧ S.comp H (S.i1 X) = g

def IsA1Invariant {Obj : Type} {S : A1SiteData Obj} (F : Presheaf S) : Prop :=
  ∀ X : Obj,
    (∀ a b : F.val X, F.map (S.proj X) a = F.map (S.proj X) b → a = b) ∧
    (∀ b : F.val (S.cyl X), ∃ a : F.val X, F.map (S.proj X) a = b)

def ProjectionsInverted {Obj : Type} (S : A1SiteData Obj) : Prop :=
  ∀ X : Obj, ∃ s : S.Hom X (S.cyl X),
    S.comp (S.proj X) s = S.id X ∧ S.comp s (S.proj X) = S.id (S.cyl X)

structure IntPoly where
  coeff : Nat → Int
  degBound : Nat
  vanish : ∀ k : Nat, degBound < k → coeff k = 0

def constPoly (c : Int) : IntPoly where
  coeff := fun k => match k with | 0 => c | _ + 1 => 0
  degBound := 0
  vanish := fun k hk => by
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero 0 hk)
    | succ _ => rfl

def polyT : IntPoly where
  coeff := fun k => match k with | 1 => 1 | _ => 0
  degBound := 1
  vanish := fun k hk => by
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero 1 hk)
    | succ k' =>
      cases k' with
      | zero => exact False.elim (Nat.lt_irrefl 1 hk)
      | succ _ => rfl

def polyMulCoeff (p q : Nat → Int) : Nat → Int
  | 0 => p 0 * q 0
  | n + 1 =>
    let rec aux : Nat → Int
      | 0 => p 0 * q (n + 1)
      | i + 1 => p (i + 1) * q (n - i) + aux i
    aux (n + 1)

def Part1A1Invariance : Prop :=

  (∀ {Obj : Type} (S : A1SiteData Obj) (F : Presheaf S),
      (IsA1Invariant F ↔
        ∀ X : Obj,
          (∀ a : F.val X, F.map (S.i0 X) (F.map (S.proj X) a) = a) ∧
          (∀ b : F.val (S.cyl X), F.map (S.proj X) (F.map (S.i0 X) b) = b)) ∧
      (IsA1Invariant F →
        (∀ (X : Obj) (b : F.val (S.cyl X)), F.map (S.i0 X) b = F.map (S.i1 X) b) ∧
        (∀ {X Y : Obj} (f g : S.Hom X Y),
          ElemA1Homotopic f g → ∀ a : F.val Y, F.map f a = F.map g a))) ∧

  (∀ {Obj : Type} (S : A1SiteData Obj) (F : Presheaf S),
      ProjectionsInverted S → IsA1Invariant F) ∧

  ((¬ ∃ c : Int, (constPoly c).coeff = polyT.coeff) ∧
   (∀ p q : Int, p * q = 1 → p = 1 ∨ p = -1) ∧
   (∀ p q : Nat → Int, polyMulCoeff p q 0 = p 0 * q 0))

structure PointedType where
  Carrier : Type
  pt : Carrier

structure PointedMap (X Y : PointedType) where
  toFun : X.Carrier → Y.Carrier
  map_pt : toFun X.pt = Y.pt

def addBasepoint (X : Type) : PointedType where
  Carrier := Option X
  pt := none

def ptUnit : PointedType where
  Carrier := Unit
  pt := ()

def SmashRel (X Y : PointedType) (a b : X.Carrier × Y.Carrier) : Prop :=
  a = b ∨ ((a.1 = X.pt ∨ a.2 = Y.pt) ∧ (b.1 = X.pt ∨ b.2 = Y.pt))

def smashProd (X Y : PointedType) : PointedType where
  Carrier := Quot (SmashRel X Y)
  pt := Quot.mk (SmashRel X Y) (X.pt, Y.pt)

def sphereZero : PointedType := addBasepoint Unit

inductive S3 : Type where
  | id | r | r2 | s | sr | sr2
  deriving DecidableEq

def s3Mul : S3 → S3 → S3
  | S3.id, x => x
  | x, S3.id => x
  | S3.r, S3.r => S3.r2
  | S3.r, S3.r2 => S3.id
  | S3.r, S3.s => S3.sr2
  | S3.r, S3.sr => S3.s
  | S3.r, S3.sr2 => S3.sr
  | S3.r2, S3.r => S3.id
  | S3.r2, S3.r2 => S3.r
  | S3.r2, S3.s => S3.sr
  | S3.r2, S3.sr => S3.sr2
  | S3.r2, S3.sr2 => S3.s
  | S3.s, S3.r => S3.sr
  | S3.s, S3.r2 => S3.sr2
  | S3.s, S3.s => S3.id
  | S3.s, S3.sr => S3.r
  | S3.s, S3.sr2 => S3.r2
  | S3.sr, S3.r => S3.sr2
  | S3.sr, S3.r2 => S3.s
  | S3.sr, S3.s => S3.r2
  | S3.sr, S3.sr => S3.id
  | S3.sr, S3.sr2 => S3.r
  | S3.sr2, S3.r => S3.s
  | S3.sr2, S3.r2 => S3.sr
  | S3.sr2, S3.s => S3.r
  | S3.sr2, S3.sr => S3.r2
  | S3.sr2, S3.sr2 => S3.id

def s3Inv : S3 → S3
  | S3.id => S3.id
  | S3.r => S3.r2
  | S3.r2 => S3.r
  | S3.s => S3.s
  | S3.sr => S3.sr
  | S3.sr2 => S3.sr2

def S3Conj (a b : S3) : Prop :=
  ∃ g : S3, s3Mul (s3Mul g a) (s3Inv g) = b

def Part2PointedVsUnpointed : Prop :=

  (∀ (X : Type) (Y : PointedType),
      Nonempty (Bijection (PointedMap (addBasepoint X) Y) (X → Y.Carrier))) ∧

  ((∀ X : PointedType,
      (∃ f : PointedMap ptUnit X, ∀ g : PointedMap ptUnit X, g = f) ∧
      (∃ f : PointedMap X ptUnit, ∀ g : PointedMap X ptUnit, g = f)) ∧
   (¬ Nonempty (Unit → Empty))) ∧

  ((∀ X : PointedType, Nonempty (Bijection (smashProd sphereZero X).Carrier X.Carrier)) ∧
   (∀ X Y : Type,
      Nonempty (Bijection (addBasepoint (X × Y)).Carrier
                          (smashProd (addBasepoint X) (addBasepoint Y)).Carrier))) ∧

  ((∀ a b c : S3, s3Mul (s3Mul a b) c = s3Mul a (s3Mul b c)) ∧
   (∀ a : S3, s3Mul a (s3Inv a) = S3.id) ∧
   S3.s ≠ S3.sr ∧
   S3Conj S3.s S3.sr)

theorem main :
    Part1A1Invariance ∧
    Part2PointedVsUnpointed := by
  sorry

end OMA.S_mo_155690
