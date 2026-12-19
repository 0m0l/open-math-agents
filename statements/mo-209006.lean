import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 209006: Happel–Reiten–Smalø Derived Equivalence — Full Faithfulness via Five Lemma and Length Induction

In the proof of Theorem 3.2.5 (Happel–Reiten–Smalø, *Tilting in abelian categories and
quasitilted algebras*), one proves that the derived tensor functor
`F_T = - ⊗_Λ^L T : D^b(mod Λ) → D^b(A)` is fully faithful by combining:
1. **Lemma 3.2.4**: `F_T` induces bijections `Hom(M, N[n]) → Hom(F_T M, F_T N[n])`
   for all `M, N ∈ Y(T)` and all `n ∈ ℤ`.
2. **Exact-triangle resolution of stalks**: every stalk object `M` (length `ℓ(M) = 1`)
   fits into a distinguished triangle `M' → P → M → M'[1]` (equivalently `P → M → M'[1] → P[1]`)
   with `M', P ∈ Y(T)`.
3. **Length decomposition**: every bounded complex `X` with `ℓ(X) > 1` fits into a
   distinguished triangle `X' → X → X'' → X'[1]` with `ℓ(X') = ℓ(X) - 1` and `ℓ(X'') = 1`.
4. **The Five Lemma** applied to the long exact `Hom`-sequences induced by distinguished
   triangles.

We formalize this complete torsion-pair-free proof:
* The algebraic **Five Lemma** for abelian groups (injectivity + surjectivity).
* **Left and Right Triangle Stability** of graded full faithfulness (`FullFaithfulPair`)
  for any exact functor between triangulated categories.
* The **Four-Stage Induction Theorem** (Base `Y × Y` → `Stalk × Y` → `Stalk × Stalk` →
  `All × Stalk` → `All × All`) establishing full faithfulness on all bounded complexes.
* **Non-Degenerate Positive Witness**: a concrete graded-`ℤ`-module triangulated model
  with length `0, 1, 2` objects and non-zero `Hom` groups.
* **Non-Degenerate Counterexample Witness**: an exact projection functor on a product
  triangulated category that is fully faithful on a non-trivial subcategory `Y` yet fails
  full faithfulness on an object outside the thick closure of `Y`.
-/

namespace OMA.S_mo_209006

/-! ## Abelian Groups, Homomorphisms, and Exactness -/

/-- An abelian group with explicit operations and axioms. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (A.neg x) = B.neg (toFun x)

/-- Exactness of `A —f→ B —g→ C` at `B`: `ker g = im f`. -/
def ExactAt {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) : Prop :=
  ∀ b : B.Carrier, g.toFun b = C.zero ↔ ∃ a : A.Carrier, f.toFun a = b

/-- Commutativity of a square of abelian group homomorphisms. -/
def CommSquare {A B C D : AbGroup} (top : AbHom A B) (left : AbHom A C)
    (right : AbHom B D) (bot : AbHom C D) : Prop :=
  ∀ a : A.Carrier, right.toFun (top.toFun a) = bot.toFun (left.toFun a)

/-! ## Triangulated Categories and Exact Functors -/

/-- A triangulated-category Hom/shift/triangle interface sufficient for Hom-sequence arguments. -/
structure TriCat where
  Obj : Type
  Hom : Obj → Obj → AbGroup
  shift : Int → Obj → Obj
  shift_zero : ∀ X, shift 0 X = X
  shift_add : ∀ m n X, shift m (shift n X) = shift (m + n) X
  IsZero : Obj → Prop
  zero_shift : ∀ {X} (k : Int), IsZero X → IsZero (shift k X)
  zero_hom_left : ∀ {X Y}, IsZero X → ∀ f : (Hom X Y).Carrier, f = (Hom X Y).zero
  zero_hom_right : ∀ {X Y}, IsZero Y → ∀ f : (Hom X Y).Carrier, f = (Hom X Y).zero
  /-- Distinguished triangles `X' → X → X'' → X'[1]`. -/
  DistTri : Obj → Obj → Obj → Prop
  /-- Rotation of distinguished triangles: `X' → X → X''` yields `X → X'' → X'[1]`. -/
  tri_rotate : ∀ {X' X X''}, DistTri X' X X'' → DistTri X X'' (shift 1 X')
  /-- Shifting a distinguished triangle yields a distinguished triangle. -/
  tri_shift : ∀ {X' X X''} (k : Int), DistTri X' X X'' →
    DistTri (shift k X') (shift k X) (shift k X'')

/-- An exact functor between triangulated categories, carrying the naturality of the
5-term exact `Hom`-ladders induced by distinguished triangles. -/
structure ExactFunctor (T1 T2 : TriCat) where
  obj : T1.Obj → T2.Obj
  obj_shift : ∀ (k : Int) (X : T1.Obj), obj (T1.shift k X) = T2.shift k (obj X)
  obj_zero : ∀ {X}, T1.IsZero X → T2.IsZero (obj X)
  mapHom : ∀ (X Y : T1.Obj), AbHom (T1.Hom X Y) (T2.Hom (obj X) (obj Y))
  /-- Shifting both arguments of `Hom` preserves bijectivity of `mapHom`. -/
  shift_bij_iff : ∀ (X Y : T1.Obj) (k : Int),
    Function.Bijective (mapHom (T1.shift k X) (T1.shift k Y)).toFun ↔
    Function.Bijective (mapHom X Y).toFun
  /-- Contravariant 5-term exact ladder induced by a distinguished triangle `X' → X → X''`
  upon applying `Hom(-, Y)` and `Hom(F(-), FY)`. -/
  contra_ladder : ∀ {X' X X'' Y : T1.Obj}, T1.DistTri X' X X'' →
    ∃ (f1 : AbHom (T1.Hom (T1.shift 1 X') Y) (T1.Hom X'' Y))
      (f2 : AbHom (T1.Hom X'' Y) (T1.Hom X Y))
      (f3 : AbHom (T1.Hom X Y) (T1.Hom X' Y))
      (f4 : AbHom (T1.Hom X' Y) (T1.Hom (T1.shift (-1) X'') Y))
      (g1 : AbHom (T2.Hom (obj (T1.shift 1 X')) (obj Y)) (T2.Hom (obj X'') (obj Y)))
      (g2 : AbHom (T2.Hom (obj X'') (obj Y)) (T2.Hom (obj X) (obj Y)))
      (g3 : AbHom (T2.Hom (obj X) (obj Y)) (T2.Hom (obj X') (obj Y)))
      (g4 : AbHom (T2.Hom (obj X') (obj Y)) (T2.Hom (obj (T1.shift (-1) X'')) (obj Y))),
      ExactAt f1 f2 ∧ ExactAt f2 f3 ∧ ExactAt f3 f4 ∧
      ExactAt g1 g2 ∧ ExactAt g2 g3 ∧ ExactAt g3 g4 ∧
      CommSquare f1 (mapHom (T1.shift 1 X') Y) (mapHom X'' Y) g1 ∧
      CommSquare f2 (mapHom X'' Y) (mapHom X Y) g2 ∧
      CommSquare f3 (mapHom X Y) (mapHom X' Y) g3 ∧
      CommSquare f4 (mapHom X' Y) (mapHom (T1.shift (-1) X'') Y) g4
  /-- Covariant 5-term exact ladder induced by a distinguished triangle `Y' → Y → Y''`
  upon applying `Hom(X, -)` and `Hom(FX, F(-))`. -/
  cov_ladder : ∀ {X Y' Y Y'' : T1.Obj}, T1.DistTri Y' Y Y'' →
    ∃ (f1 : AbHom (T1.Hom X (T1.shift (-1) Y'')) (T1.Hom X Y'))
      (f2 : AbHom (T1.Hom X Y') (T1.Hom X Y))
      (f3 : AbHom (T1.Hom X Y) (T1.Hom X Y''))
      (f4 : AbHom (T1.Hom X Y'') (T1.Hom X (T1.shift 1 Y')))
      (g1 : AbHom (T2.Hom (obj X) (obj (T1.shift (-1) Y''))) (T2.Hom (obj X) (obj Y')))
      (g2 : AbHom (T2.Hom (obj X) (obj Y')) (T2.Hom (obj X) (obj Y)))
      (g3 : AbHom (T2.Hom (obj X) (obj Y)) (T2.Hom (obj X) (obj Y'')))
      (g4 : AbHom (T2.Hom (obj X) (obj Y'')) (T2.Hom (obj X) (obj (T1.shift 1 Y')))),
      ExactAt f1 f2 ∧ ExactAt f2 f3 ∧ ExactAt f3 f4 ∧
      ExactAt g1 g2 ∧ ExactAt g2 g3 ∧ ExactAt g3 g4 ∧
      CommSquare f1 (mapHom X (T1.shift (-1) Y'')) (mapHom X Y') g1 ∧
      CommSquare f2 (mapHom X Y') (mapHom X Y) g2 ∧
      CommSquare f3 (mapHom X Y) (mapHom X Y'') g3 ∧
      CommSquare f4 (mapHom X Y'') (mapHom X (T1.shift 1 Y')) g4

/-- Graded full faithfulness of `F` on a pair `(X, Y)`:
`F` induces a bijection `Hom(X, Y[n]) → Hom(FX, FY[n])` for all `n ∈ ℤ`. -/
def FullFaithfulPair {T1 T2 : TriCat} (F : ExactFunctor T1 T2) (X Y : T1.Obj) : Prop :=
  ∀ n : Int, Function.Bijective (F.mapHom X (T1.shift n Y)).toFun

/-- The Happel–Reiten–Smalø length/resolution setup on `T1` with generating class `YClass`
(representing `Y(T) = {M ∈ mod Λ | Tor_1^Λ(M, T) = 0}`). -/
structure HRSSetup (T1 : TriCat) where
  ell : T1.Obj → Nat
  YClass : T1.Obj → Prop
  zero_of_ell_zero : ∀ X, ell X = 0 → T1.IsZero X
  /-- Every length-1 object (stalk `M[k]`) admits a resolution triangle `M' → P → M → M'[1]`
  with `M', P` shifts of objects in `YClass`. -/
  stalk_res : ∀ X, ell X = 1 →
    ∃ (X' P : T1.Obj) (k : Int),
      YClass X' ∧ YClass P ∧ T1.DistTri (T1.shift k X') (T1.shift k P) X
  /-- Every object of length `n + 2` fits into a distinguished triangle `X' → X → X'' → X'[1]`
  with `ℓ(X') = n + 1` and `ℓ(X'') = 1`. -/
  len_decomp : ∀ X n, ell X = n + 2 →
    ∃ (X' X'' : T1.Obj), ell X' = n + 1 ∧ ell X'' = 1 ∧ T1.DistTri X' X X''

/-! ## Concrete Graded `ℤ`-Module Witness Models -/

/-- Abelian group of graded maps `∀ n : Int, Fin (A n) → Fin (B n) → Int`. -/
def gradedHomGroup (A B : Int → Nat) : AbGroup where
  Carrier := ∀ n : Int, Fin (A n) → Fin (B n) → Int
  zero := fun _ _ _ => 0
  add f g := fun n i j => f n i j + g n i j
  neg f := fun n i j => -f n i j
  add_assoc _ _ _ := funext fun _ => funext fun _ => funext fun _ => Int.add_assoc _ _ _
  zero_add _ := funext fun _ => funext fun _ => funext fun _ => Int.zero_add _
  add_zero _ := funext fun _ => funext fun _ => funext fun _ => Int.add_zero _
  add_left_neg _ := funext fun _ => funext fun _ => funext fun _ => Int.add_left_neg _
  add_comm _ _ := funext fun _ => funext fun _ => funext fun _ => Int.add_comm _ _

/-- Split distinguished triangle predicate on graded ranks `Int → Nat`:
`X' → X → X''` is split exact iff `X n = X' n + X'' n` for all `n`. -/
def GradedSplitTri (X' X X'' : Int → Nat) : Prop :=
  ∀ n : Int, X n = X' n + X'' n

/-- The witness triangulated category of split graded free `ℤ`-modules. -/
def gradedTriCat : TriCat where
  Obj := Int → Nat
  Hom := gradedHomGroup
  shift k X := fun n => X (n + k)
  shift_zero X := funext fun n => congrArg X (Int.add_zero n)
  shift_add m n X := funext fun k => congrArg X (by omega)
  IsZero X := ∀ n, X n = 0
  zero_shift k hX n := hX (n + k)
  zero_hom_left hX _ := funext fun n => funext fun i => by
    exact absurd i.isLt (by have := hX n; omega)
  zero_hom_right hY _ := funext fun n => funext fun _ => funext fun j => by
    exact absurd j.isLt (by have := hY n; omega)
  DistTri X' X X'' :=
    GradedSplitTri X' X X'' ∨
    GradedSplitTri (fun n => X'' (n - 1)) X' X ∨
    GradedSplitTri X X'' (fun n => X' (n + 1))
  tri_rotate h := by
    rcases h with h1 | h2 | h3
    · refine Or.inr (Or.inl (fun n => ?_))
      dsimp only
      have hn : n - 1 + 1 = n := by omega
      rw [hn]
      exact h1 n
    · refine Or.inr (Or.inr (fun n => ?_))
      dsimp only
      have := h2 (n + 1)
      dsimp only at this
      have hn : n + 1 - 1 = n := by omega
      rw [hn] at this
      exact this
    · exact Or.inl h3
  tri_shift k h := by
    rcases h with h1 | h2 | h3
    · exact Or.inl (fun n => h1 (n + k))
    · refine Or.inr (Or.inl (fun n => ?_))
      dsimp only
      have := h2 (n + k)
      have heq : n - 1 + k = n + k - 1 := by omega
      rw [heq]; exact this
    · refine Or.inr (Or.inr (fun n => ?_))
      dsimp only
      have := h3 (n + k)
      have heq : n + 1 + k = n + k + 1 := by omega
      rw [heq]; exact this

/-- Product abelian group `A × B`. -/
def prodAbGroup (A B : AbGroup) : AbGroup where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc _ _ _ := Prod.ext (A.add_assoc _ _ _) (B.add_assoc _ _ _)
  zero_add _ := Prod.ext (A.zero_add _) (B.zero_add _)
  add_zero _ := Prod.ext (A.add_zero _) (B.add_zero _)
  add_left_neg _ := Prod.ext (A.add_left_neg _) (B.add_left_neg _)
  add_comm _ _ := Prod.ext (A.add_comm _ _) (B.add_comm _ _)

/-- Product triangulated category `T1 × T2`. -/
def prodTriCat (T1 T2 : TriCat) : TriCat where
  Obj := T1.Obj × T2.Obj
  Hom X Y := prodAbGroup (T1.Hom X.1 Y.1) (T2.Hom X.2 Y.2)
  shift k X := (T1.shift k X.1, T2.shift k X.2)
  shift_zero X := Prod.ext (T1.shift_zero X.1) (T2.shift_zero X.2)
  shift_add m n X := Prod.ext (T1.shift_add m n X.1) (T2.shift_add m n X.2)
  IsZero X := T1.IsZero X.1 ∧ T2.IsZero X.2
  zero_shift k hX := ⟨T1.zero_shift k hX.1, T2.zero_shift k hX.2⟩
  zero_hom_left hX f := Prod.ext (T1.zero_hom_left hX.1 f.1) (T2.zero_hom_left hX.2 f.2)
  zero_hom_right hY f := Prod.ext (T1.zero_hom_right hY.1 f.1) (T2.zero_hom_right hY.2 f.2)
  DistTri X' X X'' := T1.DistTri X'.1 X.1 X''.1 ∧ T2.DistTri X'.2 X.2 X''.2
  tri_rotate h := ⟨T1.tri_rotate h.1, T2.tri_rotate h.2⟩
  tri_shift k h := ⟨T1.tri_shift k h.1, T2.tri_shift k h.2⟩

/-- Stalk object of rank 1 concentrated in degree `0`. -/
def stalkZero : gradedTriCat.Obj := fun (n : Int) => if n = 0 then (1 : Nat) else 0

/-- Zero object in `gradedTriCat`. -/
def zeroObj : gradedTriCat.Obj := fun (_ : Int) => (0 : Nat)

/-! ## Main Theorem -/

/-- **Main Theorem (MathOverflow 209006 — Happel–Reiten–Smalø Full Faithfulness via Five Lemma)**:
1. **Five Lemma for Abelian Groups**: In any commutative 5-term diagram of abelian groups
   with exact rows, if the four outer vertical maps are bijective then the middle vertical
   map is bijective.
2. **Left & Right Triangle Stability**: For any exact functor `F : T1 → T2`, graded full
   faithfulness `FullFaithfulPair F` is closed under distinguished triangles in both arguments
   and under shifts.
3. **Happel–Reiten–Smalø Four-Stage Induction Theorem**: Given an `HRSSetup T1` and an exact
   functor `F : T1 → T2` satisfying Lemma 3.2.4 on `YClass` (`∀ M N, YClass M → YClass N →
   FullFaithfulPair F M N`), `F` is fully faithful on ALL objects of `T1` (in particular,
   `Function.Bijective (F.mapHom X Y).toFun` for all `X, Y : T1.Obj`).
4. **Non-Degenerate Positive Witness**: There exists an exact functor
   `F : gradedTriCat → gradedTriCat` with non-zero `Hom(stalkZero, stalkZero)` such that
   `FullFaithfulPair F stalkZero stalkZero` holds.
5. **Non-Degenerate Counterexample Witness**: There exists an exact projection functor
   `π : prodTriCat gradedTriCat gradedTriCat → gradedTriCat` and a non-trivial class
   `Y : prodTriCat gradedTriCat gradedTriCat → Prop` such that `π` is fully faithful on `Y`
   (with a non-zero object in `Y`), yet fails full faithfulness on `(zeroObj, stalkZero)`. -/
theorem main :
    -- (1) Algebraic Five Lemma for abelian groups
    (∀ {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : AbGroup}
      (f1 : AbHom A1 A2) (f2 : AbHom A2 A3) (f3 : AbHom A3 A4) (f4 : AbHom A4 A5)
      (g1 : AbHom B1 B2) (g2 : AbHom B2 B3) (g3 : AbHom B3 B4) (g4 : AbHom B4 B5)
      (α1 : AbHom A1 B1) (α2 : AbHom A2 B2) (α3 : AbHom A3 B3) (α4 : AbHom A4 B4) (α5 : AbHom A5 B5),
      ExactAt f1 f2 → ExactAt f2 f3 → ExactAt f3 f4 →
      ExactAt g1 g2 → ExactAt g2 g3 → ExactAt g3 g4 →
      CommSquare f1 α1 α2 g1 → CommSquare f2 α2 α3 g2 →
      CommSquare f3 α3 α4 g3 → CommSquare f4 α4 α5 g4 →
      Function.Bijective α1.toFun → Function.Bijective α2.toFun →
      Function.Bijective α4.toFun → Function.Bijective α5.toFun →
      Function.Bijective α3.toFun) ∧
    -- (2) Left and Right Triangle Stability of FullFaithfulPair
    (∀ {T1 T2 : TriCat} (F : ExactFunctor T1 T2),
      (∀ {X' X X'' Y}, T1.DistTri X' X X'' →
        FullFaithfulPair F X' Y → FullFaithfulPair F X'' Y → FullFaithfulPair F X Y) ∧
      (∀ {X Y' Y Y''}, T1.DistTri Y' Y Y'' →
        FullFaithfulPair F X Y' → FullFaithfulPair F X Y'' → FullFaithfulPair F X Y)) ∧
    -- (3) Happel–Reiten–Smalø Four-Stage Induction Theorem
    (∀ {T1 T2 : TriCat} (S : HRSSetup T1) (F : ExactFunctor T1 T2),
      (∀ M N, S.YClass M → S.YClass N → FullFaithfulPair F M N) →
      ∀ X Y : T1.Obj, FullFaithfulPair F X Y) ∧
    -- (4) Non-degenerate positive witness
    (∃ (F : ExactFunctor gradedTriCat gradedTriCat),
      (∃ f : (gradedTriCat.Hom stalkZero stalkZero).Carrier,
        f ≠ (gradedTriCat.Hom stalkZero stalkZero).zero) ∧
      FullFaithfulPair F stalkZero stalkZero) ∧
    -- (5) Non-degenerate counterexample witness (necessity of generation by YClass)
    (∃ (π : ExactFunctor (prodTriCat gradedTriCat gradedTriCat) gradedTriCat)
       (Y : (prodTriCat gradedTriCat gradedTriCat).Obj → Prop),
      Y (stalkZero, zeroObj) ∧
      (∀ M N, Y M → Y N → FullFaithfulPair π M N) ∧
      ¬ Function.Bijective (π.mapHom (zeroObj, stalkZero) (zeroObj, stalkZero)).toFun) := by
  sorry

end OMA.S_mo_209006
