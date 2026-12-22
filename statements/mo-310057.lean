import Mathlib.Logic.Equiv.Defs

/-!
# Formalization of MO-310057: Highest Weight Categories and Weight Structures

We formalize Bondarko's weight structures (Pauksztello's co-t-structures), their duality
with t-structures, and their connection to highest weight categories (via tilting objects):

1. **Heart Ext-Vanishing Duality**:
   - The heart `H_w = C^{w ≤ 0} ∩ C^{w ≥ 0}` of any weight structure satisfies **positive-Ext
     vanishing**: `Hom(X, Y[n+1]) = 0` for all `X, Y ∈ H_w` and all `n : Nat`.
   - The heart `H_t = C^{t ≤ 0} ∩ C^{t ≥ 0}` of any t-structure satisfies **negative-Ext
     vanishing**: `Hom(X, Y[-(n+1)]) = 0` for all `X, Y ∈ H_t` and all `n : Nat`.
2. **Bondarko's Orthogonality Characterization (Prop. 1.3.3)**:
   For any weight structure `(C^{w ≤ 0}, C^{w ≥ 1})` (closed under retracts),
   `C^{w ≤ 0} = ⊥(C^{w ≥ 1})` and `C^{w ≥ 1} = (C^{w ≤ 0})⊥` (and symmetrically for t-structures).
3. **Opposite-Category Self-Duality of Weight Structures**:
   For any weight structure `(W.le0, W.ge1)` on `C`, the swapped pair `(W.ge1, W.le0)` is a
   weight structure on the opposite pre-triangulated category `C.op`.
4. **Highest Weight Categories and Tilting Subcategories**:
   In any pre-triangulated category equipped with standard (`Std`) and costandard (`Costd`)
   generators satisfying `Hom(Std, Costd[n+1]) = 0` for all `n : Nat`, every `Std`-filtered
   object `M` and `Costd`-filtered object `N` satisfy `Hom(M, N[n+1]) = 0` for all `n : Nat`.
   In particular, the tilting subcategory `Tilt(Std, Costd) = F(Std) ∩ F(Costd)` is
   positive-Ext-orthogonal (the exact Bondarko condition for `Tilt(A)` to serve as the heart
   of a weight structure on `D^b(A)`).
5. **Non-degenerate Positive & Negative Witnesses**:
   On the concrete `Int`-graded `F₂`-vector-space pre-triangulated category `grBoolCat`,
   `grWeightStruct` is a non-trivial weight structure and `grTStruct` is a non-trivial
   t-structure sharing a non-zero heart object `grS0` (`id ≠ 0`), yet neither satisfies the
   other's shift axiom (explicitly separating weight structures from t-structures). Moreover,
   `grBoolCat` carries a non-trivial highest-weight tilting witness.
-/

namespace OMA.S_mo_310057

/-- A pre-triangulated category: pointed category with zero morphisms, a shift autoequivalence
    `[1] / [-1]`, and a class of exact distinguished triangles `X —u→ Y —v→ Z (→ X[1])`
    stable under shift and unshift. -/
structure PreTriangCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  zeroObj : Obj
  zero : ∀ X Y, Hom X Y
  zero_comp : ∀ {X Y Z} (g : Hom Y Z), comp (zero X Y) g = zero X Z
  comp_zero : ∀ {X Y Z} (f : Hom X Y), comp f (zero Y Z) = zero X Z
  zeroObj_from : ∀ X (f : Hom zeroObj X), f = zero zeroObj X
  zeroObj_to : ∀ X (f : Hom X zeroObj), f = zero X zeroObj
  shift : Obj → Obj
  unshift : Obj → Obj
  shift_unshift : ∀ X, shift (unshift X) = X
  unshift_shift : ∀ X, unshift (shift X) = X
  shiftHom : ∀ {X Y}, Equiv (Hom X Y) (Hom (shift X) (shift Y))
  shiftHom_id : ∀ X, shiftHom (id X) = id (shift X)
  shiftHom_comp : ∀ {X Y Z} (f : Hom X Y) (g : Hom Y Z),
    shiftHom (comp f g) = comp (shiftHom f) (shiftHom g)
  shiftHom_zero : ∀ X Y, shiftHom (zero X Y) = zero (shift X) (shift Y)
  unshiftHom : ∀ {X Y}, Equiv (Hom X Y) (Hom (unshift X) (unshift Y))
  unshiftHom_id : ∀ X, unshiftHom (id X) = id (unshift X)
  unshiftHom_comp : ∀ {X Y Z} (f : Hom X Y) (g : Hom Y Z),
    unshiftHom (comp f g) = comp (unshiftHom f) (unshiftHom g)
  unshiftHom_zero : ∀ X Y, unshiftHom (zero X Y) = zero (unshift X) (unshift Y)
  DistTriangle : ∀ {X Y Z}, Hom X Y → Hom Y Z → Prop
  tri_comp_zero : ∀ {X Y Z} {u : Hom X Y} {v : Hom Y Z},
    DistTriangle u v → comp u v = zero X Z
  tri_exact_left : ∀ {X Y Z A} {u : Hom X Y} {v : Hom Y Z},
    DistTriangle u v → ∀ (f : Hom A Y), comp f v = zero A Z → ∃ g : Hom A X, comp g u = f
  tri_exact_right : ∀ {X Y Z B} {u : Hom X Y} {v : Hom Y Z},
    DistTriangle u v → ∀ (g : Hom Y B), comp u g = zero X B → ∃ h : Hom Z B, comp v h = g
  tri_shift : ∀ {X Y Z} {u : Hom X Y} {v : Hom Y Z},
    DistTriangle u v → DistTriangle (shiftHom u) (shiftHom v)
  tri_unshift : ∀ {X Y Z} {u : Hom X Y} {v : Hom Y Z},
    DistTriangle u v → DistTriangle (unshiftHom u) (unshiftHom v)

namespace PreTriangCat

variable (C : PreTriangCat)

/-- Iterated positive shift `X[n]`. -/
def shiftN : Nat → C.Obj → C.Obj
  | 0, X => X
  | n + 1, X => C.shift (shiftN n X)

/-- Iterated negative shift `X[-n]`. -/
def unshiftN : Nat → C.Obj → C.Obj
  | 0, X => X
  | n + 1, X => C.unshift (unshiftN n X)

/-- `X` is a retract (direct summand) of `Y` in `C`. -/
def IsRetract (X Y : C.Obj) : Prop :=
  ∃ (s : C.Hom X Y) (r : C.Hom Y X), C.comp s r = C.id X

/-- All morphisms `X → Y` vanish (`Hom(X, Y) = 0`). -/
def HomZero (X Y : C.Obj) : Prop :=
  ∀ f : C.Hom X Y, f = C.zero X Y

/-- The opposite pre-triangulated category `C^op` with `shift_op = unshift` and
    `unshift_op = shift`. -/
def op : PreTriangCat where
  Obj := C.Obj
  Hom := fun X Y => C.Hom Y X
  id := C.id
  comp := fun f g => C.comp g f
  id_comp := C.comp_id
  comp_id := C.id_comp
  comp_assoc := fun f g h => (C.comp_assoc h g f).symm
  zeroObj := C.zeroObj
  zero := fun X Y => C.zero Y X
  zero_comp := fun g => C.comp_zero g
  comp_zero := fun f => C.zero_comp f
  zeroObj_from := C.zeroObj_to
  zeroObj_to := C.zeroObj_from
  shift := C.unshift
  unshift := C.shift
  shift_unshift := C.unshift_shift
  unshift_shift := C.shift_unshift
  shiftHom := C.unshiftHom
  shiftHom_id := C.unshiftHom_id
  shiftHom_comp := fun f g => C.unshiftHom_comp g f
  shiftHom_zero := fun X Y => C.unshiftHom_zero Y X
  unshiftHom := C.shiftHom
  unshiftHom_id := C.shiftHom_id
  unshiftHom_comp := fun f g => C.shiftHom_comp g f
  unshiftHom_zero := fun X Y => C.shiftHom_zero Y X
  DistTriangle := fun u v => C.DistTriangle v u
  tri_comp_zero := C.tri_comp_zero
  tri_exact_left := C.tri_exact_right
  tri_exact_right := C.tri_exact_left
  tri_shift := C.tri_unshift
  tri_unshift := C.tri_shift

end PreTriangCat

/-- A Bondarko **weight structure** (Pauksztello co-t-structure) `(C^{w ≤ 0}, C^{w ≥ 1})`
    on a pre-triangulated category `C`. Note the shift directions: `C^{w ≤ 0}[-1] ⊆ C^{w ≤ 0}`
    and `C^{w ≥ 1}[1] ⊆ C^{w ≥ 1}`. -/
structure WeightStructure (C : PreTriangCat) where
  le0 : C.Obj → Prop
  ge1 : C.Obj → Prop
  le0_retract : ∀ {X Y}, C.IsRetract X Y → le0 Y → le0 X
  ge1_retract : ∀ {X Y}, C.IsRetract X Y → ge1 Y → ge1 X
  le0_unshift : ∀ {X}, le0 X → le0 (C.unshift X)
  ge1_shift : ∀ {Y}, ge1 Y → ge1 (C.shift Y)
  ortho : ∀ {X Y}, le0 X → ge1 Y → C.HomZero X Y
  trunc : ∀ X, ∃ (A B : C.Obj) (u : C.Hom A X) (v : C.Hom X B),
    le0 A ∧ ge1 B ∧ C.DistTriangle u v

/-- The heart `H_w = C^{w ≤ 0} ∩ C^{w ≥ 0}` of a weight structure, where
    `Y ∈ C^{w ≥ 0} ↔ Y[1] ∈ C^{w ≥ 1}`. -/
def WeightStructure.heart {C : PreTriangCat} (W : WeightStructure C) (X : C.Obj) : Prop :=
  W.le0 X ∧ W.ge1 (C.shift X)

/-- A **t-structure** `(C^{t ≤ 0}, C^{t ≥ 1})` on a pre-triangulated category `C`.
    Note the opposite shift directions: `C^{t ≤ 0}[1] ⊆ C^{t ≤ 0}` and
    `C^{t ≥ 1}[-1] ⊆ C^{t ≥ 1}`. -/
structure TStructure (C : PreTriangCat) where
  le0 : C.Obj → Prop
  ge1 : C.Obj → Prop
  le0_retract : ∀ {X Y}, C.IsRetract X Y → le0 Y → le0 X
  ge1_retract : ∀ {X Y}, C.IsRetract X Y → ge1 Y → ge1 X
  le0_shift : ∀ {X}, le0 X → le0 (C.shift X)
  ge1_unshift : ∀ {Y}, ge1 Y → ge1 (C.unshift Y)
  ortho : ∀ {X Y}, le0 X → ge1 Y → C.HomZero X Y
  trunc : ∀ X, ∃ (A B : C.Obj) (u : C.Hom A X) (v : C.Hom X B),
    le0 A ∧ ge1 B ∧ C.DistTriangle u v

/-- The heart `H_t = C^{t ≤ 0} ∩ C^{t ≥ 0}` of a t-structure, where
    `Y ∈ C^{t ≥ 0} ↔ Y[-1] ∈ C^{t ≥ 1}`. -/
def TStructure.heart {C : PreTriangCat} (T : TStructure C) (X : C.Obj) : Prop :=
  T.le0 X ∧ T.ge1 (C.unshift X)

/-- Objects admitting a finite filtration by a class of generators `Gen` via distinguished
    triangles (modeling `F(Δ)` and `F(∇)` in a highest weight category). -/
inductive HasFiltration (C : PreTriangCat) (Gen : C.Obj → Prop) : C.Obj → Prop where
  | of_zero : HasFiltration C Gen C.zeroObj
  | of_gen {X : C.Obj} : Gen X → HasFiltration C Gen X
  | of_ext {A B Z : C.Obj} {u : C.Hom A B} {v : C.Hom B Z} :
      C.DistTriangle u v → HasFiltration C Gen A → HasFiltration C Gen Z →
      HasFiltration C Gen B

/-- Highest-weight positive-Ext orthogonality between standard generators `Std` and
    costandard generators `Costd`: `Hom(Std, Costd[n+1]) = 0` for all `n : Nat`. -/
def HighestWeightOrthogonal (C : PreTriangCat) (Std Costd : C.Obj → Prop) : Prop :=
  ∀ X Y, Std X → Costd Y → ∀ n : Nat, C.HomZero X (C.shiftN (n + 1) Y)

/-- Tilting objects `Tilt(Std, Costd) = F(Std) ∩ F(Costd)`: objects admitting both a
    `Std`-filtration and a `Costd`-filtration. -/
def IsTilting (C : PreTriangCat) (Std Costd : C.Obj → Prop) (X : C.Obj) : Prop :=
  HasFiltration C Std X ∧ HasFiltration C Costd X

/-! ### Concrete Witness: `Int`-Graded `F₂`-Vector-Space Pre-Triangulated Category -/

/-- Morphisms in `grBoolCat`: degreewise `F₂`-scalars supported on `V ∩ W`. -/
def GrBoolHom (V W : Int → Bool) : Type :=
  { f : Int → Bool // ∀ n, f n = true → V n = true ∧ W n = true }

/-- Concrete pre-triangulated category `grBoolCat` of `Int`-graded `≤ 1`-dimensional
    `F₂`-vector spaces with cohomological shift `(V[1])(n) = V(n + 1)`. -/
def grBoolCat : PreTriangCat where
  Obj := Int → Bool
  Hom := GrBoolHom
  id := fun V => ⟨V, fun _ h => ⟨h, h⟩⟩
  comp := fun {X Y Z} f g =>
    ⟨fun n => f.1 n && g.1 n, fun n h => by
      cases hf : f.1 n with
      | false => simp [hf] at h
      | true =>
        cases hg : g.1 n with
        | false => simp [hf, hg] at h
        | true => exact ⟨(f.2 n hf).1, (g.2 n hg).2⟩⟩
  id_comp := fun {X Y} f => by
    apply Subtype.ext
    funext n
    dsimp only
    cases hf : f.1 n with
    | false => exact Bool.and_false (X n)
    | true => rw [(f.2 n hf).1]; rfl
  comp_id := fun {X Y} f => by
    apply Subtype.ext
    funext n
    dsimp only
    cases hf : f.1 n with
    | false => rfl
    | true => rw [(f.2 n hf).2]; rfl
  comp_assoc := fun f g h => by
    apply Subtype.ext
    funext n
    exact Bool.and_assoc (f.1 n) (g.1 n) (h.1 n)
  zeroObj := fun _ => false
  zero := fun _ _ => ⟨fun _ => false, fun _ h => by cases h⟩
  zero_comp := fun _ => by
    apply Subtype.ext
    funext n
    rfl
  comp_zero := fun f => by
    apply Subtype.ext
    funext n
    exact Bool.and_false (f.1 n)
  zeroObj_from := fun _ f => by
    apply Subtype.ext
    funext n
    cases hf : f.1 n with
    | false => rfl
    | true => cases (f.2 n hf).1
  zeroObj_to := fun _ f => by
    apply Subtype.ext
    funext n
    cases hf : f.1 n with
    | false => rfl
    | true => cases (f.2 n hf).2
  shift := fun V n => V (n + 1)
  unshift := fun V n => V (n - 1)
  shift_unshift := fun V => by
    funext n
    change V (n + 1 - 1) = V n
    rw [Int.add_sub_cancel]
  unshift_shift := fun V => by
    funext n
    change V (n - 1 + 1) = V n
    rw [Int.sub_add_cancel]
  shiftHom := fun {X Y} =>
    { toFun := fun f => ⟨fun n => f.1 (n + 1), fun n h => f.2 (n + 1) h⟩
      invFun := fun g =>
        ⟨fun n => g.1 (n - 1), fun n h => by
          have hg := g.2 (n - 1) h
          dsimp only at hg
          rw [Int.sub_add_cancel] at hg
          exact hg⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext n
        dsimp only
        rw [Int.sub_add_cancel]
      right_inv := fun g => by
        apply Subtype.ext
        funext n
        dsimp only
        rw [Int.add_sub_cancel] }
  shiftHom_id := fun _ => rfl
  shiftHom_comp := fun _ _ => rfl
  shiftHom_zero := fun _ _ => rfl
  unshiftHom := fun {X Y} =>
    { toFun := fun f => ⟨fun n => f.1 (n - 1), fun n h => f.2 (n - 1) h⟩
      invFun := fun g =>
        ⟨fun n => g.1 (n + 1), fun n h => by
          have hg := g.2 (n + 1) h
          dsimp only at hg
          rw [Int.add_sub_cancel] at hg
          exact hg⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext n
        dsimp only
        rw [Int.add_sub_cancel]
      right_inv := fun g => by
        apply Subtype.ext
        funext n
        dsimp only
        rw [Int.sub_add_cancel] }
  unshiftHom_id := fun _ => rfl
  unshiftHom_comp := fun _ _ => rfl
  unshiftHom_zero := fun _ _ => rfl
  DistTriangle := fun {X Y Z} u v =>
    (∀ n, (u.1 n && v.1 n) = false) ∧
    (∀ (A : Int → Bool) (f : GrBoolHom A Y),
      (∀ n, (f.1 n && v.1 n) = false) →
      ∃ g : GrBoolHom A X, ∀ n, (g.1 n && u.1 n) = f.1 n) ∧
    (∀ (B : Int → Bool) (g : GrBoolHom Y B),
      (∀ n, (u.1 n && g.1 n) = false) →
      ∃ h : GrBoolHom Z B, ∀ n, (v.1 n && h.1 n) = g.1 n)
  tri_comp_zero := fun h => by
    apply Subtype.ext
    funext n
    exact h.1 n
  tri_exact_left := fun h f hfv => by
    rcases h.2.1 _ f (fun n => congrFun (congrArg Subtype.val hfv) n) with ⟨g, hg⟩
    exact ⟨g, Subtype.ext (funext hg)⟩
  tri_exact_right := fun h g hug => by
    rcases h.2.2 _ g (fun n => congrFun (congrArg Subtype.val hug) n) with ⟨h', hh'⟩
    exact ⟨h', Subtype.ext (funext hh')⟩
  tri_shift := fun {X Y Z} {u v} h => by
    refine ⟨fun n => h.1 (n + 1), fun A f hfv => ?_, fun B g hug => ?_⟩
    · let f' : GrBoolHom (fun m => A (m - 1)) Y :=
        ⟨fun m => f.1 (m - 1), fun m hm => by
          have hf := f.2 (m - 1) hm
          dsimp only at hf
          rw [Int.sub_add_cancel] at hf
          exact hf⟩
      have hfv' : ∀ m, (f'.1 m && v.1 m) = false := fun m => by
        have h0 : (f.1 (m - 1) && v.1 (m - 1 + 1)) = false := hfv (m - 1)
        rw [Int.sub_add_cancel] at h0
        exact h0
      rcases h.2.1 _ f' hfv' with ⟨g', hg'⟩
      refine ⟨⟨fun n => g'.1 (n + 1), fun n hn => by
        have hg := g'.2 (n + 1) hn
        dsimp only at hg
        rw [Int.add_sub_cancel] at hg
        exact hg⟩, fun n => ?_⟩
      have h0 := hg' (n + 1)
      dsimp only [f'] at h0
      rw [Int.add_sub_cancel] at h0
      exact h0
    · let g' : GrBoolHom Y (fun m => B (m - 1)) :=
        ⟨fun m => g.1 (m - 1), fun m hm => by
          have hg := g.2 (m - 1) hm
          dsimp only at hg
          rw [Int.sub_add_cancel] at hg
          exact hg⟩
      have hug' : ∀ m, (u.1 m && g'.1 m) = false := fun m => by
        have h0 : (u.1 (m - 1 + 1) && g.1 (m - 1)) = false := hug (m - 1)
        rw [Int.sub_add_cancel] at h0
        exact h0
      rcases h.2.2 _ g' hug' with ⟨h', hh'⟩
      refine ⟨⟨fun n => h'.1 (n + 1), fun n hn => by
        have hh := h'.2 (n + 1) hn
        dsimp only at hh
        rw [Int.add_sub_cancel] at hh
        exact hh⟩, fun n => ?_⟩
      have h0 := hh' (n + 1)
      dsimp only [g'] at h0
      rw [Int.add_sub_cancel] at h0
      exact h0
  tri_unshift := fun {X Y Z} {u v} h => by
    refine ⟨fun n => h.1 (n - 1), fun A f hfv => ?_, fun B g hug => ?_⟩
    · let f' : GrBoolHom (fun m => A (m + 1)) Y :=
        ⟨fun m => f.1 (m + 1), fun m hm => by
          have hf := f.2 (m + 1) hm
          dsimp only at hf
          rw [Int.add_sub_cancel] at hf
          exact hf⟩
      have hfv' : ∀ m, (f'.1 m && v.1 m) = false := fun m => by
        have h0 : (f.1 (m + 1) && v.1 (m + 1 - 1)) = false := hfv (m + 1)
        rw [Int.add_sub_cancel] at h0
        exact h0
      rcases h.2.1 _ f' hfv' with ⟨g', hg'⟩
      refine ⟨⟨fun n => g'.1 (n - 1), fun n hn => by
        have hg := g'.2 (n - 1) hn
        dsimp only at hg
        rw [Int.sub_add_cancel] at hg
        exact hg⟩, fun n => ?_⟩
      have h0 := hg' (n - 1)
      dsimp only [f'] at h0
      rw [Int.sub_add_cancel] at h0
      exact h0
    · let g' : GrBoolHom Y (fun m => B (m + 1)) :=
        ⟨fun m => g.1 (m + 1), fun m hm => by
          have hg := g.2 (m + 1) hm
          dsimp only at hg
          rw [Int.add_sub_cancel] at hg
          exact hg⟩
      have hug' : ∀ m, (u.1 m && g'.1 m) = false := fun m => by
        have h0 : (u.1 (m + 1 - 1) && g.1 (m + 1)) = false := hug (m + 1)
        rw [Int.add_sub_cancel] at h0
        exact h0
      rcases h.2.2 _ g' hug' with ⟨h', hh'⟩
      refine ⟨⟨fun n => h'.1 (n - 1), fun n hn => by
        have hh := h'.2 (n - 1) hn
        dsimp only at hh
        rw [Int.sub_add_cancel] at hh
        exact hh⟩, fun n => ?_⟩
      have h0 := hh' (n - 1)
      dsimp only [g'] at h0
      rw [Int.sub_add_cancel] at h0
      exact h0

/-- The non-zero degree-0 object `S_0` in `grBoolCat`. -/
def grS0 : grBoolCat.Obj := fun n => decide (n = 0)

/-! ### Main Theorem -/

/-- Complete formalization of MO-310057: weight structures vs. t-structures, Bondarko's
    orthogonality characterization, opposite-category self-duality, highest-weight tilting
    positive-Ext vanishing, and non-degenerate positive/negative separation witnesses. -/
theorem main :
    -- (1) Heart Ext-vanishing duality: positive Ext for weight structures, negative Ext for t-structures
    (∀ (C : PreTriangCat) (W : WeightStructure C) (X Y : C.Obj),
      W.heart X → W.heart Y → ∀ n : Nat, C.HomZero X (C.shiftN (n + 1) Y))
    ∧
    (∀ (C : PreTriangCat) (T : TStructure C) (X Y : C.Obj),
      T.heart X → T.heart Y → ∀ n : Nat, C.HomZero X (C.unshiftN (n + 1) Y))
    ∧
    -- (2) Bondarko's exact orthogonality characterization (Prop. 1.3.3) for weight & t-structures
    (∀ (C : PreTriangCat) (W : WeightStructure C) (X : C.Obj),
      (W.le0 X ↔ ∀ Y, W.ge1 Y → C.HomZero X Y) ∧
      (W.ge1 X ↔ ∀ Y, W.le0 Y → C.HomZero Y X))
    ∧
    (∀ (C : PreTriangCat) (T : TStructure C) (X : C.Obj),
      (T.le0 X ↔ ∀ Y, T.ge1 Y → C.HomZero X Y) ∧
      (T.ge1 X ↔ ∀ Y, T.le0 Y → C.HomZero Y X))
    ∧
    -- (3) Opposite-category self-duality: a weight structure on C induces a weight structure on C^op
    (∀ (C : PreTriangCat) (W : WeightStructure C),
      ∃ Wop : WeightStructure C.op,
        Wop.le0 = W.ge1 ∧ Wop.ge1 = W.le0)
    ∧
    -- (4) Highest weight categories: Std/Costd positive-Ext orthogonality propagates to all
    --     Std-filtered and Costd-filtered objects, so Tilt(Std, Costd) satisfies positive-Ext vanishing
    (∀ (C : PreTriangCat) (Std Costd : C.Obj → Prop),
      HighestWeightOrthogonal C Std Costd →
      (∀ M N, HasFiltration C Std M → HasFiltration C Costd N →
        ∀ n : Nat, C.HomZero M (C.shiftN (n + 1) N)) ∧
      (∀ T₁ T₂, IsTilting C Std Costd T₁ → IsTilting C Std Costd T₂ →
        ∀ n : Nat, C.HomZero T₁ (C.shiftN (n + 1) T₂)))
    ∧
    -- (5) Non-degenerate positive & negative witnesses on grBoolCat:
    --     weight structure and t-structure share non-zero heart object grS0 (id ≠ 0),
    --     yet neither satisfies the other's shift axiom, plus a non-trivial tilting witness
    (∃ W : WeightStructure grBoolCat,
      ∃ T : TStructure grBoolCat,
        W.heart grS0 ∧ T.heart grS0 ∧
        grBoolCat.id grS0 ≠ grBoolCat.zero grS0 grS0 ∧
        (∃ X, W.le0 X ∧ ¬ W.le0 (grBoolCat.shift X)) ∧
        (∃ Y, T.le0 Y ∧ ¬ T.le0 (grBoolCat.unshift Y)))
    ∧
    (∃ Std Costd : grBoolCat.Obj → Prop,
      HighestWeightOrthogonal grBoolCat Std Costd ∧
      IsTilting grBoolCat Std Costd grS0 ∧
      grBoolCat.id grS0 ≠ grBoolCat.zero grS0 grS0) := by
  sorry

end OMA.S_mo_310057
