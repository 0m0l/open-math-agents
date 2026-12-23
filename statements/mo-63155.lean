import Mathlib.Logic.Equiv.Defs

/-
MathOverflow 63155:
"'non-Bousfield' localisations of model categories"
https://mathoverflow.net/questions/63155

Formalization of universal (possibly non-Bousfield) localization for categories with weak
equivalences and specifically for **poset model categories** `(P, ≤)` (the exact degenerate
setting asked about in MO 63155):
1. **Universal Relative-Category Localization (`TwoOfThreeClosure`)**: For any category
   with weak equivalences `(M, W)` and any class of morphisms `S`, the inductive 2-out-of-3
   closure `W_S := TwoOfThreeClosure (W ∪ S)` yields a universal localization
   `q_S : (M, W) → (M, W_S)` among all weak-equivalence-preserving functors sending `S` to
   weak equivalences.
2. **Universal Non-Bousfield Poset Localization (`PosetLoc P S`)**: For any poset `(P, ≤)`
   and any class of arrows `S ⊆ (≤)`, inverting `S` generates a preorder `PreorderClosure P S`,
   whose antisymmetrization quotient `PosetLoc P S := Quot (PosetLocRel P S)` is a bona fide
   poset (carrying its trivial model structure) with a monotone quotient functor
   `posetLocMap : P → PosetLoc P S` that sends every arrow in `S` to an equality and
   satisfies the exact universal property among all monotone functors into posets sending
   `S` to equalities (even when the underlying poset changes, i.e. non-Bousfield!).
3. **Why Bousfield Localization Fails vs. Succeeds on Posets (Non-Degenerate Witnesses on
   `Fin 3 = {0 < 1 < 2}`)**:
   - **Negative Bousfield witness (`S = {(0 ≤ 2)}`)**: In the minimal 2-out-of-3 closure
     `W_S` on `Fin 3`, keeping `C = all` cofibrations yields `F_S = RLP(C ∩ W_S)` for which
     the arrow `1 ≤ 2` admits **NO** `(C ∩ W_S, F_S)`-factorization — so left Bousfield
     localization on the same underlying poset fails! Yet the non-Bousfield quotient
     `PosetLoc (Fin 3) S` exists as a valid poset model category (collapsing `{0, 1, 2}` to
     a single point).
   - **Positive Bousfield & non-trivial quotient witness (`S' = {(0 ≤ 1)}`)**: Every arrow
     `x ≤ y` in `Fin 3` DOES admit a `(C ∩ W_{S'}, F_{S'})`-factorization (so left Bousfield
     localization on the same poset succeeds), and the non-Bousfield quotient
     `PosetLoc (Fin 3) S'` is a non-degenerate 2-element poset (`q(0) = q(1) ≠ q(2)`).
-/

namespace OMA.S_mo_63155

/-- A category equipped with a wide 2-out-of-3 class of weak equivalences. -/
structure RelCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  IsWeq : ∀ {X Y}, Hom X Y → Prop
  weq_id : ∀ X, IsWeq (id X)
  weq_comp : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z},
    IsWeq f → IsWeq g → IsWeq (comp g f)
  weq_of_comp_left : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z},
    IsWeq g → IsWeq (comp g f) → IsWeq f
  weq_of_comp_right : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z},
    IsWeq f → IsWeq (comp g f) → IsWeq g

/-- A functor between categories with weak equivalences. -/
structure RelFunctor (M N : RelCat) where
  obj : M.Obj → N.Obj
  map : ∀ {X Y}, M.Hom X Y → N.Hom (obj X) (obj Y)
  map_id : ∀ X, map (M.id X) = N.id (obj X)
  map_comp : ∀ {X Y Z} (g : M.Hom Y Z) (f : M.Hom X Y),
    map (M.comp g f) = N.comp (map g) (map f)
  map_weq : ∀ {X Y} (f : M.Hom X Y), M.IsWeq f → N.IsWeq (map f)

/-- Composition of relative-category functors. -/
def RelFunctor.comp {L M N : RelCat} (G : RelFunctor M N) (F : RelFunctor L M) :
    RelFunctor L N where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]
  map_weq f h := G.map_weq (F.map f) (F.map_weq f h)

/-- Inductive 2-out-of-3 closure of `M.IsWeq ∪ S` inside `M`. -/
inductive TwoOfThreeClosure (M : RelCat) (S : ∀ {X Y}, M.Hom X Y → Prop) :
    ∀ {X Y : M.Obj}, M.Hom X Y → Prop
  | of_weq {X Y} {f : M.Hom X Y} : M.IsWeq f → TwoOfThreeClosure M S f
  | of_S {X Y} {f : M.Hom X Y} : S f → TwoOfThreeClosure M S f
  | comp {X Y Z} {f : M.Hom X Y} {g : M.Hom Y Z} :
      TwoOfThreeClosure M S f → TwoOfThreeClosure M S g →
      TwoOfThreeClosure M S (M.comp g f)
  | of_comp_left {X Y Z} {f : M.Hom X Y} {g : M.Hom Y Z} :
      TwoOfThreeClosure M S g → TwoOfThreeClosure M S (M.comp g f) →
      TwoOfThreeClosure M S f
  | of_comp_right {X Y Z} {f : M.Hom X Y} {g : M.Hom Y Z} :
      TwoOfThreeClosure M S f → TwoOfThreeClosure M S (M.comp g f) →
      TwoOfThreeClosure M S g

/-- The relative-category localization `(M, TwoOfThreeClosure M S)`. -/
def relLoc (M : RelCat) (S : ∀ {X Y}, M.Hom X Y → Prop) : RelCat where
  Obj := M.Obj
  Hom := M.Hom
  id := M.id
  comp := M.comp
  IsWeq f := TwoOfThreeClosure M S f
  weq_id X := .of_weq (M.weq_id X)
  weq_comp hf hg := .comp hf hg
  weq_of_comp_left hg hgf := .of_comp_left hg hgf
  weq_of_comp_right hf hgf := .of_comp_right hf hgf

/-- Canonical localization functor `q_S : M → relLoc M S`. -/
def relLocFunctor (M : RelCat) (S : ∀ {X Y}, M.Hom X Y → Prop) :
    RelFunctor M (relLoc M S) where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_weq _ h := .of_weq h

/-! ### Posets, Poset Model Structures, and Non-Bousfield Quotient Localization -/

/-- A partially ordered set `(P, ≤)`. -/
structure PosetCat where
  Obj : Type
  le : Obj → Obj → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y

/-- Monotone functor between posets. -/
structure PosetFun (P Q : PosetCat) where
  toFun : P.Obj → Q.Obj
  mono : ∀ {x y}, P.le x y → Q.le (toFun x) (toFun y)

/-- Preorder generated by `P.le` together with formal inverses of arrows in `S`. -/
inductive PreorderClosure (P : PosetCat) (S : P.Obj → P.Obj → Prop) :
    P.Obj → P.Obj → Prop
  | of_le {x y} : P.le x y → PreorderClosure P S x y
  | of_inv {x y} : P.le x y → S x y → PreorderClosure P S y x
  | trans {x y z} : PreorderClosure P S x y → PreorderClosure P S y z →
      PreorderClosure P S x z

/-- Antisymmetrization equivalence relation `x ≈_S y ↔ (x ⪯_S y ∧ y ⪯_S x)`. -/
def PosetLocRel (P : PosetCat) (S : P.Obj → P.Obj → Prop) (x y : P.Obj) : Prop :=
  PreorderClosure P S x y ∧ PreorderClosure P S y x

/-- Non-Bousfield localized poset `P_S := Quot (PosetLocRel P S)`. -/
def PosetLocCarrier (P : PosetCat) (S : P.Obj → P.Obj → Prop) : Type :=
  Quot (PosetLocRel P S)

/-- Induced partial order `≤_S` on `PosetLocCarrier P S`. -/
def posetLocLe (P : PosetCat) (S : P.Obj → P.Obj → Prop) :
    PosetLocCarrier P S → PosetLocCarrier P S → Prop :=
  Quot.lift
    (fun x => Quot.lift (fun y => PreorderClosure P S x y) fun _ _ ⟨h12, h21⟩ =>
      propext ⟨fun h => PreorderClosure.trans h h12, fun h => PreorderClosure.trans h h21⟩)
    fun _ _ ⟨h12, h21⟩ =>
      funext fun q => by
        induction q using Quot.ind with | _ y =>
        exact propext ⟨fun h => PreorderClosure.trans h21 h, fun h => PreorderClosure.trans h12 h⟩

/-- The non-Bousfield localized poset `(P_S, ≤_S)` as a `PosetCat`. -/
def posetLoc (P : PosetCat) (S : P.Obj → P.Obj → Prop) : PosetCat where
  Obj := PosetLocCarrier P S
  le := posetLocLe P S
  le_refl q := by
    induction q using Quot.ind with | _ x =>
    exact PreorderClosure.of_le (P.le_refl x)
  le_trans {a b c} := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact fun hxy hyz => PreorderClosure.trans hxy hyz
  le_antisymm {a b} := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact fun hxy hyx => Quot.sound ⟨hxy, hyx⟩

/-- Canonical non-Bousfield localization functor `q_S : P → posetLoc P S`. -/
def posetLocFun (P : PosetCat) (S : P.Obj → P.Obj → Prop) :
    PosetFun P (posetLoc P S) where
  toFun x := Quot.mk (PosetLocRel P S) x
  mono h := PreorderClosure.of_le h

/-- Poset lifting property `(a ≤ b) ⧄ (e ≤ f)`: whenever `a ≤ e` and `b ≤ f`, we have `b ≤ e`. -/
def PosetLLP (P : PosetCat) (a b e f : P.Obj) : Prop :=
  P.le a e → P.le b f → P.le b e

/-- Right lifting class `F_S = RLP(C ∩ W_S)` on a poset with `C = all` cofibrations and
weak equivalences `W`. -/
def PosetRLP (P : PosetCat) (W : P.Obj → P.Obj → Prop) (e f : P.Obj) : Prop :=
  P.le e f ∧ ∀ a b, P.le a b → W a b → PosetLLP P a b e f

/-- Existence of a `(C ∩ W, RLP(C ∩ W))`-factorization for every arrow `x ≤ y` in a poset
(necessary condition for a left Bousfield model structure keeping `C = all` cofibrations). -/
def HasPosetTrivCofibFibFact (P : PosetCat) (W : P.Obj → P.Obj → Prop) : Prop :=
  ∀ x y, P.le x y →
    ∃ z, P.le x z ∧ P.le z y ∧ W x z ∧ PosetRLP P W z y

/-- 2-out-of-3 closure of `Eq ∪ S` on a poset `(P, ≤)`. -/
def PosetIs2of3 (P : PosetCat) (W : P.Obj → P.Obj → Prop) : Prop :=
  (∀ x, W x x) ∧
  (∀ x y z, P.le x y → P.le y z → W x y → W y z → W x z) ∧
  (∀ x y z, P.le x y → P.le y z → W y z → W x z → W x y) ∧
  (∀ x y z, P.le x y → P.le y z → W x y → W x z → W y z)

/-! ### Concrete 3-Element Poset Witnesses (`Fin 3 = {0 < 1 < 2}`) -/

/-- The 3-element linear poset `0 < 1 < 2`. -/
def fin3Poset : PosetCat where
  Obj := Fin 3
  le x y := x.val ≤ y.val
  le_refl x := Nat.le_refl x.val
  le_trans h1 h2 := Nat.le_trans h1 h2
  le_antisymm h1 h2 := Fin.ext (Nat.le_antisymm h1 h2)

/-- Non-convex localization set `S_bad = {(0 ≤ 2)}` on `Fin 3`. -/
def sBad (x y : Fin 3) : Prop := x.val = 0 ∧ y.val = 2

/-- Minimal 2-out-of-3 class `W_bad = Eq ∪ {(0 ≤ 2)}` on `Fin 3`. -/
def wBad (x y : Fin 3) : Prop := x = y ∨ sBad x y

/-- Convex localization set `S_good = {(0 ≤ 1)}` on `Fin 3`. -/
def sGood (x y : Fin 3) : Prop := x.val = 0 ∧ y.val = 1

/-- Minimal 2-out-of-3 class `W_good = Eq ∪ {(0 ≤ 1)}` on `Fin 3`. -/
def wGood (x y : Fin 3) : Prop := x = y ∨ sGood x y

/--
Main theorem answering MathOverflow 63155 (*"non-Bousfield" localisations of model
categories*):
1. **Universal Relative-Category Localization**: For any `RelCat M`, morphism class `S`,
   and `RelFunctor q : M → N` sending `S` into `N.IsWeq`, `q` factors uniquely through
   `relLocFunctor M S : M → relLoc M S` (and `relLocFunctor M S` sends `S` to weak
   equivalences).
2. **Universal Non-Bousfield Poset Localization**: For any poset `P` and arrow class `S`:
   - `posetLocFun P S : P → posetLoc P S` sends every `(x ≤ y) ∈ S` to an equality;
   - Every monotone `q : P → Q` into a poset `Q` sending every `(x ≤ y) ∈ S` to an equality
     factors **uniquely** through `posetLocFun P S`.
3. **Negative Bousfield Witness on `Fin 3` (`S_bad = {(0 ≤ 2)}`)**:
   - `wBad` is a valid 2-out-of-3 class containing `sBad`;
   - Left Bousfield localization on the same poset `Fin 3` fails: `¬ HasPosetTrivCofibFibFact fin3Poset wBad`
     (specifically, `1 ≤ 2` has no `(C ∩ W_bad, RLP(C ∩ W_bad))`-factorization);
   - Yet the non-Bousfield quotient `posetLoc fin3Poset sBad` exists and collapses all of
     `Fin 3` to a single point (`∀ a b, a = b`).
4. **Positive Bousfield & Non-Degenerate Quotient Witness on `Fin 3` (`S_good = {(0 ≤ 1)}`)**:
   - `wGood` is a valid 2-out-of-3 class containing `sGood`;
   - Left Bousfield factorization succeeds on `Fin 3`: `HasPosetTrivCofibFibFact fin3Poset wGood`;
   - The non-Bousfield quotient `posetLoc fin3Poset sGood` identifies `0` and `1` while
     keeping `2` strictly distinct (`q(0) = q(1)` and `q(0) ≠ q(2)`).
-/
theorem main :
    (∀ (M : RelCat) (S : ∀ {X Y}, M.Hom X Y → Prop),
       (∀ {X Y} (s : M.Hom X Y), S s → (relLoc M S).IsWeq ((relLocFunctor M S).map s)) ∧
       (∀ (N : RelCat) (q : RelFunctor M N),
         (∀ {X Y} (s : M.Hom X Y), S s → N.IsWeq (q.map s)) →
         ∃ qbar : RelFunctor (relLoc M S) N,
           RelFunctor.comp qbar (relLocFunctor M S) = q ∧
           ∀ qbar' : RelFunctor (relLoc M S) N,
             RelFunctor.comp qbar' (relLocFunctor M S) = q → qbar' = qbar)) ∧
    (∀ (P : PosetCat) (S : P.Obj → P.Obj → Prop),
       (∀ x y, P.le x y → S x y → (posetLocFun P S).toFun x = (posetLocFun P S).toFun y) ∧
       (∀ (Q : PosetCat) (q : PosetFun P Q),
         (∀ x y, P.le x y → S x y → q.toFun x = q.toFun y) →
         ∃ qbar : PosetFun (posetLoc P S) Q,
           (∀ x, qbar.toFun ((posetLocFun P S).toFun x) = q.toFun x) ∧
           (∀ qbar' : PosetFun (posetLoc P S) Q,
             (∀ x, qbar'.toFun ((posetLocFun P S).toFun x) = q.toFun x) →
             ∀ a, qbar'.toFun a = qbar.toFun a))) ∧
    (PosetIs2of3 fin3Poset wBad ∧
     ¬ HasPosetTrivCofibFibFact fin3Poset wBad ∧
     ∀ a b : (posetLoc fin3Poset sBad).Obj, a = b) ∧
    (PosetIs2of3 fin3Poset wGood ∧
     HasPosetTrivCofibFibFact fin3Poset wGood ∧
     (posetLocFun fin3Poset sGood).toFun ⟨0, by decide⟩ =
       (posetLocFun fin3Poset sGood).toFun ⟨1, by decide⟩ ∧
     (posetLocFun fin3Poset sGood).toFun ⟨0, by decide⟩ ≠
       (posetLocFun fin3Poset sGood).toFun ⟨2, by decide⟩) := by
  sorry

end OMA.S_mo_63155
