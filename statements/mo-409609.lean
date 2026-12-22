import Mathlib.Logic.Equiv.Defs

/-
MathOverflow 409609:
"When semi-simple subcategories 'extend' to hearts of t-structures?"
https://mathoverflow.net/questions/409609

Formalization of the extension theory of subcategories to hearts of t-structures
in a triangulated category (BBD / Keller–Nicolás / Koenig–Yang):
1. **Necessity (Heart properties & negative-Ext vanishing)**: For any t-structure
   `(U, V)` on a triangulated category `C`, the aisle `U`, co-aisle `V`, and heart
   `H = U ∩ V` are closed under extensions and retracts, `H` satisfies negative-Ext
   vanishing (`Hom(X, Y[-n]) = 0` for all `n > 0`), and any subcategory `A ⊆ H`
   satisfies negative-Ext vanishing with `A_≤0 ⊆ U` and `A_≥0 ⊆ V`.
2. **Constructive aisle/co-aisle generation**: For any subcategory `A ⊆ C` satisfying
   negative-Ext vanishing, its generated aisle `A_≤0 = ExtRetractClosure (⋃_{k≥0} A[k])`
   and co-aisle `A_≥0 = ExtRetractClosure (⋃_{k≥0} A[-k])` are shift-stable, mutually
   orthogonal (`Hom(A_≤0, A_≥0[-1]) = 0`), and contain `A` in `A_≤0 ∩ A_≥0`.
3. **Existence & uniqueness of the extending t-structure**: If `A` satisfies negative-Ext
   vanishing and every object admits a truncation triangle with respect to `(A_≤0, A_≥0)`,
   then `(A_≤0, A_≥0)` is a t-structure whose heart contains `A`, and it is the **unique**
   t-structure on `C` whose heart contains `A`.
4. **Non-degenerate positive witness (`BoundedGradedF2`)**: In the triangulated category
   of bounded `ℤ`-graded `𝔽₂`-modules, the semisimple degree-`0` subcategory `deg0Subcat`
   satisfies negative-Ext vanishing and extends to a unique t-structure whose heart is
   exactly `deg0Subcat`.
5. **Non-degenerate counterexamples**:
   - Failure of negative-Ext vanishing: `{S, S[1]}` in `BoundedGradedF2` violates
     negative-Ext vanishing (`Hom(S, (S[1])[-1]) ≠ 0`), so **no** t-structure can
     contain `{S, S[1]}` in its heart.
   - Failure of generation: the trivial subcategory `{0}` satisfies negative-Ext vanishing
     yet fails to admit truncation triangles for the nonzero object `S`.
-/

namespace OMA.S_mo_409609

/-- A triangulated category with zero morphisms, mutually inverse shift autoequivalences
`shift` (`[1]`) and `invShift` (`[-1]`), and distinguished triangles satisfying exactness
of `Hom(-, W)` and `Hom(W, -)` and shift stability. -/
structure TriangulatedCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  zeroHom : ∀ X Y, Hom X Y
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f
  comp_zero : ∀ {X Y Z} (g : Hom Y Z), comp g (zeroHom X Y) = zeroHom X Z
  zero_comp : ∀ {X Y Z} (f : Hom X Y), comp (zeroHom Y Z) f = zeroHom X Z
  shift : Obj → Obj
  invShift : Obj → Obj
  shift_invShift : ∀ X, shift (invShift X) = X
  invShift_shift : ∀ X, invShift (shift X) = X
  shiftMap : ∀ {X Y}, Hom X Y → Hom (shift X) (shift Y)
  invShiftMap : ∀ {X Y}, Hom X Y → Hom (invShift X) (invShift Y)
  shiftMap_id : ∀ X, shiftMap (id X) = id (shift X)
  invShiftMap_id : ∀ X, invShiftMap (id X) = id (invShift X)
  shiftMap_zero : ∀ X Y, shiftMap (zeroHom X Y) = zeroHom (shift X) (shift Y)
  invShiftMap_zero : ∀ X Y, invShiftMap (zeroHom X Y) = zeroHom (invShift X) (invShift Y)
  shiftMap_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    shiftMap (comp g f) = comp (shiftMap g) (shiftMap f)
  invShiftMap_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    invShiftMap (comp g f) = comp (invShiftMap g) (invShiftMap f)
  shiftMap_inj_zero : ∀ {X Y} (f : Hom X Y),
    shiftMap f = zeroHom (shift X) (shift Y) → f = zeroHom X Y
  invShiftMap_inj_zero : ∀ {X Y} (f : Hom X Y),
    invShiftMap f = zeroHom (invShift X) (invShift Y) → f = zeroHom X Y
  IsDistTriangle : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom Z (shift X) → Prop
  hom_exact_left : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)},
    IsDistTriangle f g h → ∀ (W : Obj) (k : Hom Y W),
      comp k f = zeroHom X W → ∃ k' : Hom Z W, comp k' g = k
  hom_exact_right : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)},
    IsDistTriangle f g h → ∀ (W : Obj) (k : Hom W Y),
      comp g k = zeroHom W Z → ∃ k' : Hom W X, comp f k' = k
  dist_triangle_shift : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)},
    IsDistTriangle f g h → ∃ h' : Hom (shift Z) (shift (shift X)),
      IsDistTriangle (shiftMap f) (shiftMap g) h'
  dist_triangle_invShift : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)},
    IsDistTriangle f g h → ∃ h' : Hom (invShift Z) (shift (invShift X)),
      IsDistTriangle (invShiftMap f) (invShiftMap g) h'

/-- All morphisms from `X` to `Y` are zero (`Hom_C(X, Y) = 0`). -/
def HomZero (C : TriangulatedCat) (X Y : C.Obj) : Prop :=
  ∀ f : C.Hom X Y, f = C.zeroHom X Y

/-- Iterated positive shift `X[k]`. -/
def shiftNat (C : TriangulatedCat) : Nat → C.Obj → C.Obj
  | 0, X => X
  | k + 1, X => C.shift (shiftNat C k X)

/-- Iterated negative shift `X[-k]`. -/
def invShiftNat (C : TriangulatedCat) : Nat → C.Obj → C.Obj
  | 0, X => X
  | k + 1, X => C.invShift (invShiftNat C k X)

/-- `X` is a retract (direct summand) of `A`. -/
def IsRetract (C : TriangulatedCat) (X A : C.Obj) : Prop :=
  ∃ (f : C.Hom A X) (s : C.Hom X A), C.comp f s = C.id X

/-- Negative-Ext vanishing for a subcategory `A ⊆ C`:
`Hom_C(X, Y[-n]) = 0` for all `X, Y ∈ A` and all `n > 0`. -/
def HasNegExtVanishing (C : TriangulatedCat) (A : C.Obj → Prop) : Prop :=
  ∀ X Y, A X → A Y → ∀ n : Nat, n > 0 → HomZero C X (invShiftNat C n Y)

/-- A subcategory `P` is closed under extensions (middle terms of distinguished triangles). -/
def IsExtClosed (C : TriangulatedCat) (P : C.Obj → Prop) : Prop :=
  ∀ {X Y Z} {f : C.Hom X Y} {g : C.Hom Y Z} {h : C.Hom Z (C.shift X)},
    C.IsDistTriangle f g h → P X → P Z → P Y

/-- A subcategory `P` is closed under retracts (direct summands). -/
def IsRetractClosed (C : TriangulatedCat) (P : C.Obj → Prop) : Prop :=
  ∀ {X A}, P A → IsRetract C X A → P X

/-- Smallest extension- and retract-closed subcategory containing `P`. -/
inductive ExtRetractClosure (C : TriangulatedCat) (P : C.Obj → Prop) : C.Obj → Prop where
  | base : ∀ {X}, P X → ExtRetractClosure C P X
  | ext : ∀ {X Y Z} {f : C.Hom X Y} {g : C.Hom Y Z} {h : C.Hom Z (C.shift X)},
      C.IsDistTriangle f g h →
      ExtRetractClosure C P X → ExtRetractClosure C P Z →
      ExtRetractClosure C P Y
  | retract : ∀ {X A}, ExtRetractClosure C P A → IsRetract C X A →
      ExtRetractClosure C P X

/-- Non-positive aisle `A_≤0` generated by `{A[k] | k ≥ 0}` under extensions and retracts. -/
def GenAisle (C : TriangulatedCat) (A : C.Obj → Prop) : C.Obj → Prop :=
  ExtRetractClosure C (fun X => ∃ k : Nat, ∃ Y, A Y ∧ X = shiftNat C k Y)

/-- Non-negative co-aisle `A_≥0` generated by `{A[-k] | k ≥ 0}` under extensions and retracts. -/
def GenCoAisle (C : TriangulatedCat) (A : C.Obj → Prop) : C.Obj → Prop :=
  ExtRetractClosure C (fun X => ∃ k : Nat, ∃ Y, A Y ∧ X = invShiftNat C k Y)

/-- Truncation property for a pair `(U, V)`: every object `X` fits into a distinguished
triangle `A → X → B[-1] → A[1]` with `A ∈ U` and `B ∈ V`. -/
def HasTruncations (C : TriangulatedCat) (U V : C.Obj → Prop) : Prop :=
  ∀ X : C.Obj, ∃ (A B : C.Obj) (f : C.Hom A X) (g : C.Hom X (C.invShift B))
    (h : C.Hom (C.invShift B) (C.shift A)),
    U A ∧ V B ∧ C.IsDistTriangle f g h

/-- A t-structure `(le0, ge0)` on a triangulated category `C` (BBD axioms, with retract
closure of aisle and co-aisle). -/
structure TStructure (C : TriangulatedCat) where
  le0 : C.Obj → Prop
  ge0 : C.Obj → Prop
  shift_le0 : ∀ X, le0 X → le0 (C.shift X)
  invShift_ge0 : ∀ X, ge0 X → ge0 (C.invShift X)
  orthog : ∀ X Y, le0 X → ge0 Y → HomZero C X (C.invShift Y)
  trunc : HasTruncations C le0 ge0
  retract_le0 : IsRetractClosed C le0
  retract_ge0 : IsRetractClosed C ge0

/-- Heart `H = C^≤0 ∩ C^≥0` of a t-structure. -/
def Heart {C : TriangulatedCat} (T : TStructure C) (X : C.Obj) : Prop :=
  T.le0 X ∧ T.ge0 X

/-! ### Concrete Triangulated Model: Bounded `ℤ`-graded `𝔽₂`-modules -/

/-- Bounded-support `ℤ`-graded `𝔽₂`-object (at most 1 copy of `𝔽₂` per degree). -/
structure BoundedGradedObj where
  supp : Int → Bool
  lo : Int
  hi : Int
  bounded : ∀ n : Int, supp n = true → lo ≤ n ∧ n ≤ hi

/-- Degreewise `𝔽₂`-linear morphism between bounded graded objects. -/
structure BoundedGradedHom (X Y : BoundedGradedObj) where
  fn : Int → Bool
  valid : ∀ n : Int, fn n = true → X.supp n = true ∧ Y.supp n = true

/-- Shift `[1]` on `BoundedGradedObj`: `(X[1])_n = X_{n+1}`. -/
def bgShift (X : BoundedGradedObj) : BoundedGradedObj where
  supp n := X.supp (n + 1)
  lo := X.lo - 1
  hi := X.hi - 1
  bounded n hn := by
    have h := X.bounded (n + 1) hn
    exact ⟨by simpa [Int.add_sub_cancel] using Int.sub_le_sub_right h.1 1,
           by simpa [Int.add_sub_cancel] using Int.sub_le_sub_right h.2 1⟩

/-- Inverse shift `[-1]` on `BoundedGradedObj`: `(X[-1])_n = X_{n-1}`. -/
def bgInvShift (X : BoundedGradedObj) : BoundedGradedObj where
  supp n := X.supp (n - 1)
  lo := X.lo + 1
  hi := X.hi + 1
  bounded n hn := by
    have h := X.bounded (n - 1) hn
    exact ⟨by simpa [Int.sub_add_cancel] using Int.add_le_add_right h.1 1,
           by simpa [Int.sub_add_cancel] using Int.add_le_add_right h.2 1⟩

/-- Triangulated category of bounded `ℤ`-graded `𝔽₂`-objects with degreewise split
exact triangles. -/
def BoundedGradedF2 : TriangulatedCat where
  Obj := BoundedGradedObj
  Hom := BoundedGradedHom
  id X := ⟨X.supp, fun _ h => ⟨h, h⟩⟩
  comp g f :=
    ⟨fun n => f.fn n && g.fn n, fun n hn => by
      have hf : f.fn n = true := by
        cases h1 : f.fn n <;> simp [h1] at hn ⊢
      have hg : g.fn n = true := by
        cases h2 : g.fn n <;> simp [h2] at hn ⊢
      exact ⟨(f.valid n hf).1, (g.valid n hg).2⟩⟩
  zeroHom _ _ := ⟨fun _ => false, fun _ h => by cases h⟩
  comp_id f := by
    cases f with
    | mk fn valid =>
      congr 1
      funext n
      dsimp only
      cases h : fn n with
      | false => simp
      | true => simp [(valid n h).1]
  id_comp f := by
    cases f with
    | mk fn valid =>
      congr 1
      funext n
      dsimp only
      cases h : fn n with
      | false => simp
      | true => simp [(valid n h).2]
  comp_assoc h g f := by
    congr 1
    funext n
    dsimp only
    cases f.fn n <;> cases g.fn n <;> cases h.fn n <;> rfl
  comp_zero _ := by
    congr 1
  zero_comp f := by
    congr 1
    funext n
    cases f.fn n <;> rfl
  shift := bgShift
  invShift := bgInvShift
  shift_invShift X := by
    cases X with
    | mk supp lo hi bounded =>
      simp only [bgShift, bgInvShift]
      have hs : (fun n : Int => supp (n + 1 - 1)) = supp := by
        funext n; simp
      have hlo : lo + 1 - 1 = lo := Int.add_sub_cancel lo 1
      have hhi : hi + 1 - 1 = hi := Int.add_sub_cancel hi 1
      congr 1
  invShift_shift X := by
    cases X with
    | mk supp lo hi bounded =>
      simp only [bgShift, bgInvShift]
      have hs : (fun n : Int => supp (n - 1 + 1)) = supp := by
        funext n; simp
      have hlo : lo - 1 + 1 = lo := Int.sub_add_cancel lo 1
      have hhi : hi - 1 + 1 = hi := Int.sub_add_cancel hi 1
      congr 1
  shiftMap f :=
    ⟨fun n => f.fn (n + 1), fun n hn => f.valid (n + 1) hn⟩
  invShiftMap f :=
    ⟨fun n => f.fn (n - 1), fun n hn => f.valid (n - 1) hn⟩
  shiftMap_id _ := rfl
  invShiftMap_id _ := rfl
  shiftMap_zero _ _ := rfl
  invShiftMap_zero _ _ := rfl
  shiftMap_comp _ _ := rfl
  invShiftMap_comp _ _ := rfl
  shiftMap_inj_zero f hf := by
    cases f with
    | mk fn valid =>
      congr 1
      funext n
      have h := congrFun (congrArg BoundedGradedHom.fn hf) (n - 1)
      simpa using h
  invShiftMap_inj_zero f hf := by
    cases f with
    | mk fn valid =>
      congr 1
      funext n
      have h := congrFun (congrArg BoundedGradedHom.fn hf) (n + 1)
      simpa using h
  IsDistTriangle {X Y Z} f g h :=
    ∀ n : Int,
      ((f.fn n && g.fn n) = false) ∧
      (Y.supp n = true → f.fn n = false → g.fn n = true) ∧
      (Y.supp n = true → g.fn n = false → f.fn n = true) ∧
      ((g.fn n && h.fn n) = false)
  hom_exact_left {X Y Z} {f g h} hdt W k hkf := by
    refine ⟨⟨k.fn, fun n hn => ?_⟩, ?_⟩
    · have hk := k.valid n hn
      have hfn : f.fn n = false := by
        have h0 := congrFun (congrArg BoundedGradedHom.fn hkf) n
        change (f.fn n && k.fn n) = false at h0
        rw [hn] at h0
        simpa using h0
      have hgn : g.fn n = true := (hdt n).2.1 hk.1 hfn
      exact ⟨(g.valid n hgn).2, hk.2⟩
    · congr 1
      funext n
      cases hk : k.fn n with
      | false => cases g.fn n <;> rfl
      | true =>
        have hkv := k.valid n hk
        have hfn : f.fn n = false := by
          have h0 := congrFun (congrArg BoundedGradedHom.fn hkf) n
          change (f.fn n && k.fn n) = false at h0
          rw [hk] at h0
          simpa using h0
        have hgn : g.fn n = true := (hdt n).2.1 hkv.1 hfn
        simp [hgn]
  hom_exact_right {X Y Z} {f g h} hdt W k hgk := by
    refine ⟨⟨k.fn, fun n hn => ?_⟩, ?_⟩
    · have hk := k.valid n hn
      have hgn : g.fn n = false := by
        have h0 := congrFun (congrArg BoundedGradedHom.fn hgk) n
        change (k.fn n && g.fn n) = false at h0
        rw [hn] at h0
        simpa using h0
      have hfn : f.fn n = true := (hdt n).2.2.1 hk.2 hgn
      exact ⟨hk.1, (f.valid n hfn).1⟩
    · congr 1
      funext n
      cases hk : k.fn n with
      | false => rfl
      | true =>
        have hkv := k.valid n hk
        have hgn : g.fn n = false := by
          have h0 := congrFun (congrArg BoundedGradedHom.fn hgk) n
          change (k.fn n && g.fn n) = false at h0
          rw [hk] at h0
          simpa using h0
        have hfn : f.fn n = true := (hdt n).2.2.1 hkv.2 hgn
        simp [hfn]
  dist_triangle_shift {X Y Z} {f g h} hdt :=
    ⟨⟨fun n => h.fn (n + 1), fun n hn => h.valid (n + 1) hn⟩,
     fun n => hdt (n + 1)⟩
  dist_triangle_invShift {X Y Z} {f g h} hdt :=
    ⟨⟨fun n => h.fn (n - 1), fun n hn => by
        have hv := h.valid (n - 1) hn
        refine ⟨hv.1, ?_⟩
        change X.supp (n + 1 - 1) = true
        simpa [bgShift] using hv.2⟩,
     fun n => hdt (n - 1)⟩

/-- The simple object `S` concentrated in degree `0` in `BoundedGradedF2`. -/
def simpleDeg0 : BoundedGradedObj where
  supp n := decide (n = 0)
  lo := 0
  hi := 0
  bounded n hn := by
    have h : n = 0 := of_decide_eq_true hn
    rw [h]
    exact ⟨Int.le_refl 0, Int.le_refl 0⟩

/-- The zero object `0` in `BoundedGradedF2`. -/
def zeroObj : BoundedGradedObj where
  supp _ := false
  lo := 0
  hi := 0
  bounded _ h := by cases h

/-- The semisimple subcategory of `BoundedGradedF2` consisting of objects concentrated in
degree `0`. -/
def deg0Subcat (X : BoundedGradedObj) : Prop :=
  ∀ n : Int, X.supp n = true → n = 0

/-- A subcategory `{S, S[1]}` violating negative-Ext vanishing (`Hom(S, (S[1])[-1]) ≠ 0`). -/
def badTwoDegSubcat (X : BoundedGradedObj) : Prop :=
  X = simpleDeg0 ∨ X = BoundedGradedF2.shift simpleDeg0

/-- The trivial subcategory `{0}` satisfying negative-Ext vanishing but failing generation. -/
def zeroSubcat (X : BoundedGradedObj) : Prop :=
  ∀ n : Int, X.supp n = false

/--
Main theorem answering MathOverflow 409609:
1. **Necessity (Heart closure & negative-Ext vanishing)**: For any t-structure `T` on a
   triangulated category `C`:
   - `T.le0`, `T.ge0`, and `Heart T` are extension-closed;
   - `Heart T` satisfies `HasNegExtVanishing C (Heart T)`;
   - if `A ⊆ Heart T`, then `HasNegExtVanishing C A`, `GenAisle C A ⊆ T.le0`, and
     `GenCoAisle C A ⊆ T.ge0`.
2. **Sufficiency & uniqueness of extending t-structures**: For any subcategory `A ⊆ C`
   with `HasNegExtVanishing C A`:
   - `GenAisle C A` is `[1]`-stable, `GenCoAisle C A` is `[-1]`-stable,
     `∀ X ∈ GenAisle C A, ∀ Y ∈ GenCoAisle C A, HomZero C X (C.invShift Y)`, and
     `A ⊆ GenAisle C A ∩ GenCoAisle C A`;
   - if `HasTruncations C (GenAisle C A) (GenCoAisle C A)`, then there exists a
     t-structure `T` with `T.le0 = GenAisle C A`, `T.ge0 = GenCoAisle C A`, and
     `A ⊆ Heart T`;
   - moreover, any t-structure `T'` with `A ⊆ Heart T'` satisfies
     `(∀ X, T'.le0 X ↔ GenAisle C A X) ∧ (∀ Y, T'.ge0 Y ↔ GenCoAisle C A Y)`.
3. **Non-degenerate positive witness (`BoundedGradedF2`)**: `deg0Subcat` satisfies
   `HasNegExtVanishing` and `HasTruncations` for `(GenAisle, GenCoAisle)`, extending to
   a unique t-structure whose heart is exactly `deg0Subcat`.
4. **Non-degenerate counterexamples**:
   - `badTwoDegSubcat` violates `HasNegExtVanishing`, so **no** t-structure `T` on
     `BoundedGradedF2` satisfies `∀ X, badTwoDegSubcat X → Heart T X`.
   - `zeroSubcat` satisfies `HasNegExtVanishing`, yet fails
     `HasTruncations BoundedGradedF2 (GenAisle BoundedGradedF2 zeroSubcat) (GenCoAisle BoundedGradedF2 zeroSubcat)`.
-/
theorem main :
    (∀ (C : TriangulatedCat) (T : TStructure C) (A : C.Obj → Prop),
       IsExtClosed C T.le0 ∧
       IsExtClosed C T.ge0 ∧
       IsExtClosed C (Heart T) ∧
       HasNegExtVanishing C (Heart T) ∧
       ((∀ X, A X → Heart T X) →
         HasNegExtVanishing C A ∧
         (∀ X, GenAisle C A X → T.le0 X) ∧
         (∀ Y, GenCoAisle C A Y → T.ge0 Y))) ∧
    (∀ (C : TriangulatedCat) (A : C.Obj → Prop),
       HasNegExtVanishing C A →
       (∀ X, GenAisle C A X → GenAisle C A (C.shift X)) ∧
       (∀ Y, GenCoAisle C A Y → GenCoAisle C A (C.invShift Y)) ∧
       (∀ X Y, GenAisle C A X → GenCoAisle C A Y → HomZero C X (C.invShift Y)) ∧
       (∀ X, A X → GenAisle C A X ∧ GenCoAisle C A X) ∧
       (HasTruncations C (GenAisle C A) (GenCoAisle C A) →
         (∃ T : TStructure C,
           (∀ X, T.le0 X ↔ GenAisle C A X) ∧
           (∀ Y, T.ge0 Y ↔ GenCoAisle C A Y) ∧
           (∀ X, A X → Heart T X)) ∧
         (∀ T' : TStructure C, (∀ X, A X → Heart T' X) →
           (∀ X, T'.le0 X ↔ GenAisle C A X) ∧
           (∀ Y, T'.ge0 Y ↔ GenCoAisle C A Y)))) ∧
    (HasNegExtVanishing BoundedGradedF2 deg0Subcat ∧
     HasTruncations BoundedGradedF2
       (GenAisle BoundedGradedF2 deg0Subcat)
       (GenCoAisle BoundedGradedF2 deg0Subcat) ∧
     (∀ X, (GenAisle BoundedGradedF2 deg0Subcat X ∧
            GenCoAisle BoundedGradedF2 deg0Subcat X) ↔ deg0Subcat X)) ∧
    ((¬ HasNegExtVanishing BoundedGradedF2 badTwoDegSubcat) ∧
     (∀ T : TStructure BoundedGradedF2, ¬ (∀ X, badTwoDegSubcat X → Heart T X)) ∧
     HasNegExtVanishing BoundedGradedF2 zeroSubcat ∧
     ¬ HasTruncations BoundedGradedF2
       (GenAisle BoundedGradedF2 zeroSubcat)
       (GenCoAisle BoundedGradedF2 zeroSubcat)) := by
  sorry

end OMA.S_mo_409609
