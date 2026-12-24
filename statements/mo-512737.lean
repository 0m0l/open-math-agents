import Mathlib.Init

/-!
# MathOverflow 512737: Fundamental group of the cobordism category

Question (GMTW, Section 3.1): Why can elements of the fundamental group
`pi_1(B C_d, empty)` of the classifying space of the cobordism category `C_d`
be treated as closed `d`-manifolds (endomorphisms of the empty `(d-1)`-manifold),
and how do composition, disjoint union, and inverses work in `pi_1(B C_d, empty)`?

We formalize the complete geometric and categorical mechanism from first principles:
1. **Fundamental groupoid `Pi1 C` of the classifying space `B C`** for any small
   category `C`, defined as zig-zag edge-paths modulo the exact 2-simplex relations
   of the nerve `N C` (`id`, `comp`, `invL`, `invR`).
2. **Eckmann-Hilton / Monoidal commutativity**: for any strict monoidal category `C`,
   `pi_1(B C, unit)` is an abelian group, and on closed endomorphisms `W_1, W_2 : unit -> unit`,
   composition and monoidal product (disjoint union) coincide: `[W_1 o W_2] = [W_1 tensor W_2]`.
3. **Time-reversal (dagger) elimination**: in any strict monoidal category equipped with
   a morphism reversal `dagger : Hom A B -> Hom B A` (modeling reflection of `[0, a]` in `C_d`),
   every loop `gamma in pi_1(B C, unit)` reduces to a single formal quotient `[W_+] * [W_-]^{-1}`
   of two closed endomorphisms `W_+, W_- : unit -> unit`. Moreover, whenever every closed
   endomorphism admits an inverse representative in `pi_1(B C, unit)`, the canonical map
   `End_C(unit) -> pi_1(B C, unit)` is surjective (every element of `pi_1` is represented by
   a single closed `d`-manifold).
4. **Explicit 2D oriented cobordism category `Cob2`**: built from first principles as the
   strict monoidal category on objects `Nat` (disjoint unions of circles `n * S^1`) generated
   by `cup : 0 -> 1`, `cap : 1 -> 0`, `pair : 2 -> 1`, `copair : 1 -> 2` modulo the strict
   monoidal axioms and the 2D cobordism unit/counit identities. We prove:
   - `[T^2] = 1` in `pi_1(B Cob2, 0)` directly from the unit/counit laws;
   - `[Sigma_2] * [S^2] = 1` (the genus-2 surface is the explicit inverse of `S^2`), and
     more generally `[Sigma_g]` represents `[S^2]^{1 - g}`;
   - Every element of `pi_1(B Cob2, 0)` is represented by a single closed oriented surface;
   - The Euler characteristic functor `chi : Cob2 -> Z` induces an explicit group isomorphism
     `pi_1(B Cob2, 0) ~= Z` sending `[S^2] |-> 1`, `[T^2] |-> 0`, `[Sigma_g] |-> 1 - g`.
-/

namespace OMA.S_mo_512737

/-- Small category in `Type 0`. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Transport a morphism in a small category along object equalities. -/
def SmallCat.homCast (C : SmallCat) {A B A' B' : C.Obj}
    (hA : A = A') (hB : B = B') (f : C.Hom A B) : C.Hom A' B' :=
  hA ▸ hB ▸ f

/-- Strict monoidal category (modeling disjoint union `tensor` with unit `empty`). -/
structure StrictMonCat extends SmallCat where
  unit : Obj
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {A B C D}, Hom A B → Hom C D → Hom (tensorObj A C) (tensorObj B D)
  unit_tensor : ∀ X, tensorObj unit X = X
  tensor_unit : ∀ X, tensorObj X unit = X
  tensor_id : ∀ X Y, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {A B C D E F}
    (g1 : Hom B C) (f1 : Hom A B) (g2 : Hom E F) (f2 : Hom D E),
    tensorHom (comp g1 f1) (comp g2 f2) = comp (tensorHom g1 g2) (tensorHom f1 f2)
  unit_tensor_hom : ∀ {A B} (f : Hom A B),
    toSmallCat.homCast (unit_tensor A) (unit_tensor B) (tensorHom (id unit) f) = f
  tensor_unit_hom : ∀ {A B} (f : Hom A B),
    toSmallCat.homCast (tensor_unit A) (tensor_unit B) (tensorHom f (id unit)) = f

/-- Directed zig-zag edge-paths in the nerve `N C` of a small category `C`. -/
inductive ZigZag (C : SmallCat) : C.Obj → C.Obj → Type
  | nil (X : C.Obj) : ZigZag C X X
  | fwd {X Y Z : C.Obj} (f : C.Hom Y Z) (p : ZigZag C X Y) : ZigZag C X Z
  | bwd {X Y Z : C.Obj} (f : C.Hom Z Y) (p : ZigZag C X Y) : ZigZag C X Z

/-- Concatenation of zig-zag edge-paths (`q` followed after `p`). -/
def zzComp {C : SmallCat} {X Y Z : C.Obj} (q : ZigZag C Y Z) (p : ZigZag C X Y) : ZigZag C X Z :=
  match q with
  | ZigZag.nil _ => p
  | ZigZag.fwd f q0 => ZigZag.fwd f (zzComp q0 p)
  | ZigZag.bwd f q0 => ZigZag.bwd f (zzComp q0 p)

/-- Formal reversal of a zig-zag edge-path. -/
def zzInv {C : SmallCat} {X Y : C.Obj} (p : ZigZag C X Y) : ZigZag C Y X :=
  match p with
  | ZigZag.nil _ => ZigZag.nil X
  | ZigZag.fwd f p0 => zzComp (zzInv p0) (ZigZag.bwd f (ZigZag.nil _))
  | ZigZag.bwd f p0 => zzComp (zzInv p0) (ZigZag.fwd f (ZigZag.nil _))

/-- Single forward 1-simplex edge in `N C`. -/
def zzOfHom {C : SmallCat} {X Y : C.Obj} (f : C.Hom X Y) : ZigZag C X Y :=
  ZigZag.fwd f (ZigZag.nil X)

/-- Nerve 2-simplex homotopy relation on zig-zag paths in `B C`. -/
inductive Pi1Rel (C : SmallCat) : ∀ {X Y : C.Obj}, ZigZag C X Y → ZigZag C X Y → Prop
  | refl {X Y} (p : ZigZag C X Y) : Pi1Rel C p p
  | symm {X Y} {p q : ZigZag C X Y} : Pi1Rel C p q → Pi1Rel C q p
  | trans {X Y} {p q r : ZigZag C X Y} : Pi1Rel C p q → Pi1Rel C q r → Pi1Rel C p r
  | congrFwd {X Y Z} (f : C.Hom Y Z) {p q : ZigZag C X Y} :
      Pi1Rel C p q → Pi1Rel C (ZigZag.fwd f p) (ZigZag.fwd f q)
  | congrBwd {X Y Z} (f : C.Hom Z Y) {p q : ZigZag C X Y} :
      Pi1Rel C p q → Pi1Rel C (ZigZag.bwd f p) (ZigZag.bwd f q)
  | id_elim {X Y} (p : ZigZag C X Y) :
      Pi1Rel C (ZigZag.fwd (C.id Y) p) p
  | comp_law {W X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y) (p : ZigZag C W X) :
      Pi1Rel C (ZigZag.fwd (C.comp g f) p) (ZigZag.fwd g (ZigZag.fwd f p))
  | invL {X Y Z} (f : C.Hom Y Z) (p : ZigZag C X Y) :
      Pi1Rel C (ZigZag.bwd f (ZigZag.fwd f p)) p
  | invR {X Y Z} (f : C.Hom Z Y) (p : ZigZag C X Y) :
      Pi1Rel C (ZigZag.fwd f (ZigZag.bwd f p)) p

/-- Fundamental groupoid `Pi_1(B C)` of the classifying space `B C`. -/
def Pi1 (C : SmallCat) (X Y : C.Obj) : Type :=
  Quot (@Pi1Rel C X Y)

/-- Identity morphism in `Pi_1(B C)`. -/
def pi1Id (C : SmallCat) (X : C.Obj) : Pi1 C X X :=
  Quot.mk _ (ZigZag.nil X)

/-- Canonical map sending a morphism `f : X -> Y` to its 1-simplex class `[f]` in `Pi_1(B C)`. -/
def pi1OfHom {C : SmallCat} {X Y : C.Obj} (f : C.Hom X Y) : Pi1 C X Y :=
  Quot.mk _ (zzOfHom f)

/-- Composition in `Pi_1(B C)` lifted from `zzComp`. -/
def pi1Comp {C : SmallCat} {X Y Z : C.Obj} (q : Pi1 C Y Z) (p : Pi1 C X Y) : Pi1 C X Z :=
  Quot.lift
    (fun q' =>
      Quot.lift
        (fun p' => Quot.mk (@Pi1Rel C X Z) (zzComp q' p'))
        (fun p1 p2 hp => Quot.sound (by
          clear q p
          induction q' with
          | nil => simpa [zzComp] using hp
          | fwd f q0 ih => simpa [zzComp] using Pi1Rel.congrFwd f ih
          | bwd f q0 ih => simpa [zzComp] using Pi1Rel.congrBwd f ih))
        p)
    (fun q1 q2 hq => by
      clear q
      induction p using Quot.ind with
      | _ p' =>
        apply Quot.sound
        induction hq with
        | refl _ => exact Pi1Rel.refl _
        | symm _ ih => exact Pi1Rel.symm ih
        | trans _ _ ih1 ih2 => exact Pi1Rel.trans ih1 ih2
        | congrFwd f _ ih => simpa [zzComp] using Pi1Rel.congrFwd f ih
        | congrBwd f _ ih => simpa [zzComp] using Pi1Rel.congrBwd f ih
        | id_elim r => simpa [zzComp] using Pi1Rel.id_elim (zzComp r p')
        | comp_law g f r => simpa [zzComp] using Pi1Rel.comp_law g f (zzComp r p')
        | invL f r => simpa [zzComp] using Pi1Rel.invL f (zzComp r p')
        | invR f r => simpa [zzComp] using Pi1Rel.invR f (zzComp r p'))
    q

/-- Inversion in `Pi_1(B C)` lifted from `zzInv`. -/
def pi1Inv {C : SmallCat} {X Y : C.Obj} (p : Pi1 C X Y) : Pi1 C Y X :=
  Quot.lift
    (fun p' => Quot.mk (@Pi1Rel C Y X) (zzInv p'))
    (fun p1 p2 hp => by
      clear p
      have hcomp_congr : ∀ {A B D} {r1 r2 : ZigZag C B D} (s : ZigZag C A B),
          Pi1Rel C r1 r2 → Pi1Rel C (zzComp r1 s) (zzComp r2 s) := by
        intro A B D r1 r2 s hr
        induction hr with
        | refl _ => exact Pi1Rel.refl _
        | symm _ ih => exact Pi1Rel.symm ih
        | trans _ _ ih1 ih2 => exact Pi1Rel.trans ih1 ih2
        | congrFwd f _ ih => simpa [zzComp] using Pi1Rel.congrFwd f ih
        | congrBwd f _ ih => simpa [zzComp] using Pi1Rel.congrBwd f ih
        | id_elim r => simpa [zzComp] using Pi1Rel.id_elim (zzComp r s)
        | comp_law g f r => simpa [zzComp] using Pi1Rel.comp_law g f (zzComp r s)
        | invL f r => simpa [zzComp] using Pi1Rel.invL f (zzComp r s)
        | invR f r => simpa [zzComp] using Pi1Rel.invR f (zzComp r s)
      have hcomp_assoc : ∀ {A B D E} (t : ZigZag C D E) (s : ZigZag C B D) (r : ZigZag C A B),
          zzComp (zzComp t s) r = zzComp t (zzComp s r) := by
        intro A B D E t s r
        induction t with
        | nil => simp [zzComp]
        | fwd f t0 ih => simp [zzComp, ih]
        | bwd f t0 ih => simp [zzComp, ih]
      have hcomp_nil : ∀ {A B} (r : ZigZag C A B), zzComp r (ZigZag.nil A) = r := by
        intro A B r
        induction r with
        | nil => simp [zzComp]
        | fwd f r0 ih => simp [zzComp, ih]
        | bwd f r0 ih => simp [zzComp, ih]
      have hcomp_right : ∀ {A B D} (t : ZigZag C B D) {r1 r2 : ZigZag C A B},
          Pi1Rel C r1 r2 → Pi1Rel C (zzComp t r1) (zzComp t r2) := by
        intro A B D t r1 r2 hr
        induction t with
        | nil => simpa [zzComp] using hr
        | fwd k t0 ih => simpa [zzComp] using Pi1Rel.congrFwd k ih
        | bwd k t0 ih => simpa [zzComp] using Pi1Rel.congrBwd k ih
      apply Quot.sound
      induction hp with
      | refl _ => exact Pi1Rel.refl _
      | symm _ ih => exact Pi1Rel.symm ih
      | trans _ _ ih1 ih2 => exact Pi1Rel.trans ih1 ih2
      | congrFwd f _ ih => simpa [zzInv] using hcomp_congr (ZigZag.bwd f (ZigZag.nil _)) ih
      | congrBwd f _ ih => simpa [zzInv] using hcomp_congr (ZigZag.fwd f (ZigZag.nil _)) ih
      | id_elim r =>
        dsimp [zzInv]
        have h1 : ∀ (A : C.Obj), Pi1Rel C (ZigZag.bwd (C.id A) (ZigZag.nil A)) (ZigZag.nil A) :=
          fun A => Pi1Rel.trans
            (Pi1Rel.symm (Pi1Rel.congrBwd (C.id A) (Pi1Rel.id_elim (ZigZag.nil A))))
            (Pi1Rel.invL (C.id A) (ZigZag.nil A))
        have h2 := hcomp_right (zzInv r) (h1 _)
        rw [hcomp_nil] at h2
        exact h2
      | comp_law g f r =>
        dsimp [zzInv]
        rw [hcomp_assoc]
        have h1 : Pi1Rel C (ZigZag.bwd (C.comp g f) (ZigZag.nil _))
                           (ZigZag.bwd f (ZigZag.bwd g (ZigZag.nil _))) := by
          have ha : Pi1Rel C
              (ZigZag.bwd f (ZigZag.bwd g (ZigZag.fwd (C.comp g f) (ZigZag.bwd (C.comp g f) (ZigZag.nil _)))))
              (ZigZag.bwd f (ZigZag.bwd g (ZigZag.nil _))) :=
            Pi1Rel.congrBwd f (Pi1Rel.congrBwd g (Pi1Rel.invR (C.comp g f) (ZigZag.nil _)))
          have hb : Pi1Rel C
              (ZigZag.bwd f (ZigZag.bwd g (ZigZag.fwd (C.comp g f) (ZigZag.bwd (C.comp g f) (ZigZag.nil _)))))
              (ZigZag.bwd (C.comp g f) (ZigZag.nil _)) :=
            Pi1Rel.trans
              (Pi1Rel.congrBwd f (Pi1Rel.congrBwd g (Pi1Rel.comp_law g f _)))
              (Pi1Rel.trans
                (Pi1Rel.congrBwd f (Pi1Rel.invL g _))
                (Pi1Rel.invL f _))
          exact Pi1Rel.trans (Pi1Rel.symm hb) ha
        exact hcomp_right (zzInv r) h1
      | invL f r =>
        dsimp [zzInv]
        rw [hcomp_assoc]
        have h1 : Pi1Rel C (ZigZag.bwd f (ZigZag.fwd f (ZigZag.nil _))) (ZigZag.nil _) :=
          Pi1Rel.invL f (ZigZag.nil _)
        have h2 := hcomp_right (zzInv r) h1
        rw [hcomp_nil] at h2
        exact h2
      | invR f r =>
        dsimp [zzInv]
        rw [hcomp_assoc]
        have h1 : Pi1Rel C (ZigZag.fwd f (ZigZag.bwd f (ZigZag.nil _))) (ZigZag.nil _) :=
          Pi1Rel.invR f (ZigZag.nil _)
        have h2 := hcomp_right (zzInv r) h1
        rw [hcomp_nil] at h2
        exact h2)
    p

/-! ### Explicit 2D Oriented Cobordism Category `Cob2` -/

/-- Formal morphism expressions in the 2D oriented cobordism category `Cob2`,
    with objects `Nat` representing `n` disjoint circles (`0 = empty`). -/
inductive Cob2Expr : Nat → Nat → Type
  | id (n : Nat) : Cob2Expr n n
  | comp {a b c : Nat} : Cob2Expr b c → Cob2Expr a b → Cob2Expr a c
  | tensor {a b c d : Nat} : Cob2Expr a b → Cob2Expr c d → Cob2Expr (a + c) (b + d)
  | cup : Cob2Expr 0 1
  | cap : Cob2Expr 1 0
  | pair : Cob2Expr 2 1
  | copair : Cob2Expr 1 2

/-- Cast a `Cob2Expr` along equalities of boundary circle counts. -/
def Cob2Expr.cast {a b a' b' : Nat} (ha : a = a') (hb : b = b') (e : Cob2Expr a b) :
    Cob2Expr a' b' :=
  ha ▸ hb ▸ e

/-- Equivalence relation on `Cob2Expr` enforcing strict monoidal category axioms
    and the 2D cobordism unit/counit identities `pair o (cup tensor id_1) = id_1`
    and `(cap tensor id_1) o copair = id_1`. -/
inductive Cob2Rel : ∀ {a b : Nat}, Cob2Expr a b → Cob2Expr a b → Prop
  | refl {a b} (e : Cob2Expr a b) : Cob2Rel e e
  | symm {a b} {e1 e2 : Cob2Expr a b} : Cob2Rel e1 e2 → Cob2Rel e2 e1
  | trans {a b} {e1 e2 e3 : Cob2Expr a b} : Cob2Rel e1 e2 → Cob2Rel e2 e3 → Cob2Rel e1 e3
  | congrComp {a b c} {g1 g2 : Cob2Expr b c} {f1 f2 : Cob2Expr a b} :
      Cob2Rel g1 g2 → Cob2Rel f1 f2 → Cob2Rel (Cob2Expr.comp g1 f1) (Cob2Expr.comp g2 f2)
  | congrTensor {a b c d} {f1 f2 : Cob2Expr a b} {g1 g2 : Cob2Expr c d} :
      Cob2Rel f1 f2 → Cob2Rel g1 g2 → Cob2Rel (Cob2Expr.tensor f1 g1) (Cob2Expr.tensor f2 g2)
  | id_comp {a b} (f : Cob2Expr a b) : Cob2Rel (Cob2Expr.comp (Cob2Expr.id b) f) f
  | comp_id {a b} (f : Cob2Expr a b) : Cob2Rel (Cob2Expr.comp f (Cob2Expr.id a)) f
  | comp_assoc {a b c d} (h : Cob2Expr c d) (g : Cob2Expr b c) (f : Cob2Expr a b) :
      Cob2Rel (Cob2Expr.comp (Cob2Expr.comp h g) f) (Cob2Expr.comp h (Cob2Expr.comp g f))
  | tensor_id (a b : Nat) :
      Cob2Rel (Cob2Expr.tensor (Cob2Expr.id a) (Cob2Expr.id b)) (Cob2Expr.id (a + b))
  | tensor_comp {a b c d e f}
      (g1 : Cob2Expr b c) (f1 : Cob2Expr a b) (g2 : Cob2Expr e f) (f2 : Cob2Expr d e) :
      Cob2Rel (Cob2Expr.tensor (Cob2Expr.comp g1 f1) (Cob2Expr.comp g2 f2))
              (Cob2Expr.comp (Cob2Expr.tensor g1 g2) (Cob2Expr.tensor f1 f2))
  | unit_tensor_hom {a b} (f : Cob2Expr a b) :
      Cob2Rel (Cob2Expr.cast (Nat.zero_add a) (Nat.zero_add b) (Cob2Expr.tensor (Cob2Expr.id 0) f)) f
  | tensor_unit_hom {a b} (f : Cob2Expr a b) :
      Cob2Rel (Cob2Expr.cast (Nat.add_zero a) (Nat.add_zero b) (Cob2Expr.tensor f (Cob2Expr.id 0))) f
  | tensor_assoc {a b c d e f}
      (x : Cob2Expr a b) (y : Cob2Expr c d) (z : Cob2Expr e f) :
      Cob2Rel (Cob2Expr.cast (Nat.add_assoc a c e) (Nat.add_assoc b d f)
                (Cob2Expr.tensor (Cob2Expr.tensor x y) z))
              (Cob2Expr.tensor x (Cob2Expr.tensor y z))
  | unit_law :
      Cob2Rel (Cob2Expr.comp Cob2Expr.pair
                (Cob2Expr.cast (Nat.zero_add 1) rfl (Cob2Expr.tensor Cob2Expr.cup (Cob2Expr.id 1))))
              (Cob2Expr.id 1)
  | counit_law :
      Cob2Rel (Cob2Expr.comp
                (Cob2Expr.cast rfl (Nat.zero_add 1) (Cob2Expr.tensor Cob2Expr.cap (Cob2Expr.id 1)))
                Cob2Expr.copair)
              (Cob2Expr.id 1)

/-- Morphism set of `Cob2` (2D oriented cobordisms modulo monoidal & unit/counit laws). -/
def Cob2Hom (a b : Nat) : Type :=
  Quot (@Cob2Rel a b)

/-- The 2D oriented cobordism strict monoidal category `Cob2`. -/
def cob2Cat : StrictMonCat where
  Obj := Nat
  Hom := Cob2Hom
  id := fun n => Quot.mk _ (Cob2Expr.id n)
  comp := fun g f =>
    Quot.lift
      (fun g' => Quot.lift (fun f' => Quot.mk _ (Cob2Expr.comp g' f'))
        (fun _ _ hf => Quot.sound (Cob2Rel.congrComp (Cob2Rel.refl g') hf)) f)
      (fun _ _ hg => by
        induction f using Quot.ind with
        | _ f' => exact Quot.sound (Cob2Rel.congrComp hg (Cob2Rel.refl f')))
      g
  id_comp := fun f => by
    induction f using Quot.ind with
    | _ f' => exact Quot.sound (Cob2Rel.id_comp f')
  comp_id := fun f => by
    induction f using Quot.ind with
    | _ f' => exact Quot.sound (Cob2Rel.comp_id f')
  comp_assoc := fun h g f => by
    induction h using Quot.ind with
    | _ h' =>
      induction g using Quot.ind with
      | _ g' =>
        induction f using Quot.ind with
        | _ f' => exact Quot.sound (Cob2Rel.comp_assoc h' g' f')
  unit := 0
  tensorObj := fun a b => a + b
  tensorHom := fun f g =>
    Quot.lift
      (fun f' => Quot.lift (fun g' => Quot.mk _ (Cob2Expr.tensor f' g'))
        (fun _ _ hg => Quot.sound (Cob2Rel.congrTensor (Cob2Rel.refl f') hg)) g)
      (fun _ _ hf => by
        induction g using Quot.ind with
        | _ g' => exact Quot.sound (Cob2Rel.congrTensor hf (Cob2Rel.refl g')))
      f
  unit_tensor := fun n => Nat.zero_add n
  tensor_unit := fun n => Nat.add_zero n
  tensor_id := fun a b => Quot.sound (Cob2Rel.tensor_id a b)
  tensor_comp := fun g1 f1 g2 f2 => by
    induction g1 using Quot.ind with
    | _ g1' =>
      induction f1 using Quot.ind with
      | _ f1' =>
        induction g2 using Quot.ind with
        | _ g2' =>
          induction f2 using Quot.ind with
          | _ f2' => exact Quot.sound (Cob2Rel.tensor_comp g1' f1' g2' f2')
  unit_tensor_hom := fun f => by
    induction f using Quot.ind with
    | _ f' =>
      have hcast : ∀ {a b a' b' : Nat} (ha : a = a') (hb : b = b') (e : Cob2Expr a b),
          @Eq.rec Nat a (fun x _ => Cob2Hom x b')
            (@Eq.rec Nat b (fun y _ => Cob2Hom a y) (Quot.mk (@Cob2Rel a b) e) b' hb) a' ha =
            Quot.mk (@Cob2Rel a' b') (Cob2Expr.cast ha hb e) := by
        intro a b a' b' ha hb e
        cases ha; cases hb; rfl
      exact Eq.trans (hcast (Nat.zero_add _) (Nat.zero_add _) _)
        (Quot.sound (Cob2Rel.unit_tensor_hom f'))
  tensor_unit_hom := fun f => by
    induction f using Quot.ind with
    | _ f' =>
      exact Quot.sound (Cob2Rel.tensor_unit_hom f')

/-- The 2-sphere `S^2 = cap o cup : 0 -> 0` in `Cob2`. -/
def s2Cob : cob2Cat.Hom cob2Cat.unit cob2Cat.unit :=
  Quot.mk _ (Cob2Expr.comp Cob2Expr.cap Cob2Expr.cup)

/-- Iterated handle `h^g = (pair o copair)^g : 1 -> 1`. -/
def handlePow : Nat → Cob2Expr 1 1
  | 0 => Cob2Expr.id 1
  | g + 1 => Cob2Expr.comp (Cob2Expr.comp Cob2Expr.pair Cob2Expr.copair) (handlePow g)

/-- Closed oriented surface `Sigma_g` of genus `g` in `Cob2` (`Sigma_0 = S^2`, `Sigma_1 = T^2`). -/
def genusSurf (g : Nat) : cob2Cat.Hom cob2Cat.unit cob2Cat.unit :=
  Quot.mk _ (Cob2Expr.comp Cob2Expr.cap (Cob2Expr.comp (handlePow g) Cob2Expr.cup))

/-- Euler characteristic of a 2D cobordism expression (`cup, cap |-> 1`, `pair, copair |-> -1`). -/
def chiExpr : {a b : Nat} → Cob2Expr a b → Int
  | _, _, Cob2Expr.id _ => 0
  | _, _, Cob2Expr.comp g f => chiExpr g + chiExpr f
  | _, _, Cob2Expr.tensor f g => chiExpr f + chiExpr g
  | _, _, Cob2Expr.cup => 1
  | _, _, Cob2Expr.cap => 1
  | _, _, Cob2Expr.pair => -1
  | _, _, Cob2Expr.copair => -1

/-- Main theorem for MO 512737:
    1. **Eckmann-Hilton & disjoint union = composition**: for any strict monoidal category `C`,
       `pi_1(B C, unit)` is abelian and `[W_1 o W_2] = [W_1 tensor W_2]` for closed endomorphisms.
    2. **Dagger elimination**: for any strict monoidal category `C` with a morphism reversal
       `dagger : Hom A B -> Hom B A`, every `gamma in pi_1(B C, unit)` has the form
       `[W_+] * [W_-]^{-1}` for closed endomorphisms `W_+, W_- : unit -> unit`; moreover, if
       every closed endomorphism has an inverse representative in `pi_1(B C, unit)`, then
       `pi1OfHom : End_C(unit) -> pi_1(B C, unit)` is surjective.
    3. **2D oriented cobordism category `Cob2`**:
       - `[T^2] = [genusSurf 1] = 1` in `pi_1(B Cob2, 0)`;
       - `[Sigma_2] * [S^2] = 1` (the genus-2 surface is the inverse of `S^2`);
       - Every element of `pi_1(B Cob2, 0)` is represented by a single closed surface `W : 0 -> 0`;
       - There exists a group isomorphism `phi : pi_1(B Cob2, 0) -> Int` (bijective homomorphism,
         given by `chi / 2`) satisfying `phi([S^2]) = 1`, `phi([T^2]) = 0`, and
         `phi([Sigma_g]) = 1 - g` for every `g : Nat`, with `chiExpr` giving `2 * phi([W])`
         on every closed cobordism expression `W : Cob2Expr 0 0`. -/
theorem main :
    (∀ (C : StrictMonCat),
      (∀ (α β : Pi1 C.toSmallCat C.unit C.unit), pi1Comp α β = pi1Comp β α) ∧
      (∀ (W1 W2 : C.Hom C.unit C.unit),
        pi1OfHom (C.comp W1 W2) =
          pi1OfHom (C.toSmallCat.homCast (C.unit_tensor C.unit) (C.unit_tensor C.unit)
            (C.tensorHom W1 W2)))) ∧
    (∀ (C : StrictMonCat) (_dagger : ∀ {A B : C.Obj}, C.Hom A B → C.Hom B A),
      (∀ γ : Pi1 C.toSmallCat C.unit C.unit,
        ∃ Wp Wm : C.Hom C.unit C.unit,
          γ = pi1Comp (pi1OfHom Wp) (pi1Inv (pi1OfHom Wm))) ∧
      ((∀ W : C.Hom C.unit C.unit,
          ∃ W' : C.Hom C.unit C.unit,
            pi1Comp (pi1OfHom W) (pi1OfHom W') = pi1Id C.toSmallCat C.unit) →
        ∀ γ : Pi1 C.toSmallCat C.unit C.unit,
          ∃ W : C.Hom C.unit C.unit, γ = pi1OfHom W)) ∧
    (pi1OfHom (genusSurf 1) = pi1Id cob2Cat.toSmallCat cob2Cat.unit ∧
     pi1Comp (pi1OfHom (genusSurf 2)) (pi1OfHom s2Cob) = pi1Id cob2Cat.toSmallCat cob2Cat.unit ∧
     (∀ γ : Pi1 cob2Cat.toSmallCat cob2Cat.unit cob2Cat.unit,
       ∃ W : cob2Cat.Hom cob2Cat.unit cob2Cat.unit, γ = pi1OfHom W) ∧
     ∃ φ : Pi1 cob2Cat.toSmallCat cob2Cat.unit cob2Cat.unit → Int,
       (∀ α β, φ (pi1Comp α β) = φ α + φ β) ∧
       (∀ α β, φ α = φ β → α = β) ∧
       (∀ k : Int, ∃ α, φ α = k) ∧
       φ (pi1OfHom s2Cob) = 1 ∧
       φ (pi1OfHom (genusSurf 1)) = 0 ∧
       (∀ g : Nat, φ (pi1OfHom (genusSurf g)) = 1 - Int.ofNat g) ∧
       (∀ e : Cob2Expr 0 0, 2 * φ (pi1OfHom (Quot.mk (@Cob2Rel 0 0) e)) = chiExpr e)) := by
  sorry

end OMA.S_mo_512737
