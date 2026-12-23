import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 379275: 3x3 Lemma in Triangulated Categories

Source: https://mathoverflow.net/questions/379275/3x3-lemma-in-triangulated-categories

## Mathematical Content
This formalization captures the complete mathematical answer to MathOverflow 379275
(*"3x3 lemma in triangulated categories"*):

1. **Disproof of the naive "Triangulated 3x3 Lemma"**: Unlike in abelian categories,
   in **every** nontrivial triangulated category (any `TriangulatedCat` possessing a
   nonzero object `V`, i.e., `id V ≠ 0`), there exists a commutative 3x3 diagram
   (with the bottom-right square both commuting and anti-commuting) in which all three
   columns and the first two rows are distinguished triangles, all consecutive composites
   in the third row vanish, **yet the third row is not a distinguished triangle**.
2. **True Triangulated 3x3 Lemma (May Lemma 2.6 / BBD Prop. 1.1.11)**: Given any
   commutative square `b₁ ∘ f₁ = f₂ ∘ a₁` in any triangulated category and any chosen
   distinguished completions of its four edges (`row1, row2, col1, col2`), there **exists**
   a 3x3 diagram extending them in which all three rows and all three columns are
   distinguished triangles, the first eight squares commute, and the bottom-right square
   anti-commutes.
3. **Hom-Vanishing / Middling-Goodness Criterion**: Whenever `Hom(Σ A₁, C₂) = 0`, the
   morphism `c₁ : C₁ → C₂` completing `(a₁, b₁)` to a morphism of distinguished triangles
   `row1 → row2` is unique, and consequently every morphism of distinguished triangles
   `(a₁, b₁, c₁)` is middling good (extends to a full 3x3 diagram of distinguished triangles).
4. **Non-Degenerate Constructive Model Witness**: There exists a nontrivial triangulated
   category (`FinVecF2`, finite-dimensional `F₂`-vector spaces with `Σ = id` and
   distinguished triangles = exact 3-cycles) containing an object `V` with `id V ≠ 0`.
-/

namespace OMA.S_mo_379275

/-- A small preadditive category (categories enriched over abelian groups)
equipped with a zero object. -/
structure PreadditiveCat where
  Obj : Type
  Hom : Obj → Obj → Type
  zero : (X Y : Obj) → Hom X Y
  add : {X Y : Obj} → Hom X Y → Hom X Y → Hom X Y
  neg : {X Y : Obj} → Hom X Y → Hom X Y
  add_assoc : ∀ {X Y : Obj} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  zero_add : ∀ {X Y : Obj} (f : Hom X Y), add (zero X Y) f = f
  add_zero : ∀ {X Y : Obj} (f : Hom X Y), add f (zero X Y) = f
  add_left_neg : ∀ {X Y : Obj} (f : Hom X Y), add (neg f) f = zero X Y
  add_comm : ∀ {X Y : Obj} (f g : Hom X Y), add f g = add g f
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  comp_add : ∀ {X Y Z : Obj} (g : Hom Y Z) (f₁ f₂ : Hom X Y),
    comp g (add f₁ f₂) = add (comp g f₁) (comp g f₂)
  add_comp : ∀ {X Y Z : Obj} (g₁ g₂ : Hom Y Z) (f : Hom X Y),
    comp (add g₁ g₂) f = add (comp g₁ f) (comp g₂ f)
  zeroObj : Obj
  hom_from_zero : ∀ (X : Obj) (f : Hom zeroObj X), f = zero zeroObj X
  hom_to_zero : ∀ (X : Obj) (f : Hom X zeroObj), f = zero X zeroObj

/-- An additive automorphism (shift / suspension functor `Σ = [1]`) on a preadditive category. -/
structure AdditiveAuto (T : PreadditiveCat) where
  obj : T.Obj → T.Obj
  invObj : T.Obj → T.Obj
  obj_inv : ∀ X : T.Obj, obj (invObj X) = X
  inv_obj : ∀ X : T.Obj, invObj (obj X) = X
  map : {X Y : T.Obj} → T.Hom X Y → T.Hom (obj X) (obj Y)
  invMap : {X Y : T.Obj} → T.Hom (obj X) (obj Y) → T.Hom X Y
  map_id : ∀ X : T.Obj, map (T.id X) = T.id (obj X)
  map_comp : ∀ {X Y Z : T.Obj} (g : T.Hom Y Z) (f : T.Hom X Y),
    map (T.comp g f) = T.comp (map g) (map f)
  map_add : ∀ {X Y : T.Obj} (f g : T.Hom X Y),
    map (T.add f g) = T.add (map f) (map g)
  inv_map : ∀ {X Y : T.Obj} (f : T.Hom X Y), invMap (map f) = f
  map_inv : ∀ {X Y : T.Obj} (g : T.Hom (obj X) (obj Y)), map (invMap g) = g

/-- A triangle `X --f--> Y --g--> Z --h--> Σ X` in `(T, Σ)`. -/
structure Triangle (T : PreadditiveCat) (S : AdditiveAuto T) where
  X : T.Obj
  Y : T.Obj
  Z : T.Obj
  f : T.Hom X Y
  g : T.Hom Y Z
  h : T.Hom Z (S.obj X)

/-- A morphism of triangles `(u, v, w) : t₁ → t₂`. -/
structure TriangleMor {T : PreadditiveCat} {S : AdditiveAuto T}
    (t₁ t₂ : Triangle T S) where
  u : T.Hom t₁.X t₂.X
  v : T.Hom t₁.Y t₂.Y
  w : T.Hom t₁.Z t₂.Z
  comm₁ : T.comp v t₁.f = T.comp t₂.f u
  comm₂ : T.comp w t₁.g = T.comp t₂.g v
  comm₃ : T.comp (S.map u) t₁.h = T.comp t₂.h w

/-- An isomorphism of triangles. -/
structure TriangleIso {T : PreadditiveCat} {S : AdditiveAuto T}
    (t₁ t₂ : Triangle T S) where
  fwd : TriangleMor t₁ t₂
  bwd : TriangleMor t₂ t₁
  u_left : T.comp bwd.u fwd.u = T.id t₁.X
  u_right : T.comp fwd.u bwd.u = T.id t₂.X
  v_left : T.comp bwd.v fwd.v = T.id t₁.Y
  v_right : T.comp fwd.v bwd.v = T.id t₂.Y
  w_left : T.comp bwd.w fwd.w = T.id t₁.Z
  w_right : T.comp fwd.w bwd.w = T.id t₂.Z

/-- The canonical identity triangle `X --id--> X --0--> 0 --0--> Σ X`. -/
def idTriangle (T : PreadditiveCat) (S : AdditiveAuto T) (X : T.Obj) : Triangle T S where
  X := X
  Y := X
  Z := T.zeroObj
  f := T.id X
  g := T.zero X T.zeroObj
  h := T.zero T.zeroObj (S.obj X)

/-- Left rotation of a triangle:
`(X --f--> Y --g--> Z --h--> Σ X) ↦ (Y --g--> Z --h--> Σ X --(-Σ f)--> Σ Y)`. -/
def rotateTriangle {T : PreadditiveCat} {S : AdditiveAuto T}
    (t : Triangle T S) : Triangle T S where
  X := t.Y
  Y := t.Z
  Z := S.obj t.X
  f := t.g
  g := t.h
  h := T.neg (S.map t.f)

/-- A triangulated category satisfying Verdier's axioms TR1–TR4. -/
structure TriangulatedCat where
  T : PreadditiveCat
  S : AdditiveAuto T
  dist : Triangle T S → Prop
  tr1_iso : ∀ {t₁ t₂ : Triangle T S}, TriangleIso t₁ t₂ → dist t₁ → dist t₂
  tr1_id : ∀ X : T.Obj, dist (idTriangle T S X)
  tr1_cone : ∀ {X Y : T.Obj} (f : T.Hom X Y),
    ∃ (Z : T.Obj) (g : T.Hom Y Z) (h : T.Hom Z (S.obj X)),
      dist ⟨X, Y, Z, f, g, h⟩
  tr2 : ∀ (t : Triangle T S), dist t ↔ dist (rotateTriangle t)
  tr3 : ∀ {t₁ t₂ : Triangle T S}, dist t₁ → dist t₂ →
    ∀ (u : T.Hom t₁.X t₂.X) (v : T.Hom t₁.Y t₂.Y),
      T.comp v t₁.f = T.comp t₂.f u →
      ∃ w : T.Hom t₁.Z t₂.Z,
        T.comp w t₁.g = T.comp t₂.g v ∧
        T.comp (S.map u) t₁.h = T.comp t₂.h w
  tr4 : ∀ {X Y Z Cf Cg Cgf : T.Obj}
      (f : T.Hom X Y) (g : T.Hom Y Z)
      (u₁ : T.Hom Y Cf) (v₁ : T.Hom Cf (S.obj X))
      (u₂ : T.Hom Z Cg) (v₂ : T.Hom Cg (S.obj Y))
      (u₃ : T.Hom Z Cgf) (v₃ : T.Hom Cgf (S.obj X)),
      dist ⟨X, Y, Cf, f, u₁, v₁⟩ →
      dist ⟨Y, Z, Cg, g, u₂, v₂⟩ →
      dist ⟨X, Z, Cgf, T.comp g f, u₃, v₃⟩ →
      ∃ (α : T.Hom Cf Cgf) (β : T.Hom Cgf Cg),
        dist ⟨Cf, Cgf, Cg, α, β, T.comp (S.map u₁) v₂⟩ ∧
        T.comp α u₁ = T.comp u₃ g ∧
        T.comp v₃ α = v₁ ∧
        T.comp β u₃ = u₂ ∧
        T.comp v₂ β = T.comp (S.map f) v₃

/-- A 3x3 diagram of triangles in a triangulated category `TC`, with eight
commutative squares and the standard anti-commutative bottom-right square. -/
structure Diagram3x3 (TC : TriangulatedCat) where
  A₁ : TC.T.Obj
  B₁ : TC.T.Obj
  C₁ : TC.T.Obj
  A₂ : TC.T.Obj
  B₂ : TC.T.Obj
  C₂ : TC.T.Obj
  A₃ : TC.T.Obj
  B₃ : TC.T.Obj
  C₃ : TC.T.Obj
  -- Horizontal arrows (rows 1, 2, 3)
  f₁ : TC.T.Hom A₁ B₁
  g₁ : TC.T.Hom B₁ C₁
  h₁ : TC.T.Hom C₁ (TC.S.obj A₁)
  f₂ : TC.T.Hom A₂ B₂
  g₂ : TC.T.Hom B₂ C₂
  h₂ : TC.T.Hom C₂ (TC.S.obj A₂)
  f₃ : TC.T.Hom A₃ B₃
  g₃ : TC.T.Hom B₃ C₃
  h₃ : TC.T.Hom C₃ (TC.S.obj A₃)
  -- Vertical arrows (columns 1, 2, 3)
  a₁ : TC.T.Hom A₁ A₂
  a₂ : TC.T.Hom A₂ A₃
  a₃ : TC.T.Hom A₃ (TC.S.obj A₁)
  b₁ : TC.T.Hom B₁ B₂
  b₂ : TC.T.Hom B₂ B₃
  b₃ : TC.T.Hom B₃ (TC.S.obj B₁)
  c₁ : TC.T.Hom C₁ C₂
  c₂ : TC.T.Hom C₂ C₃
  c₃ : TC.T.Hom C₃ (TC.S.obj C₁)
  -- Eight commutative squares
  sq11 : TC.T.comp b₁ f₁ = TC.T.comp f₂ a₁
  sq12 : TC.T.comp c₁ g₁ = TC.T.comp g₂ b₁
  sq13 : TC.T.comp (TC.S.map a₁) h₁ = TC.T.comp h₂ c₁
  sq21 : TC.T.comp b₂ f₂ = TC.T.comp f₃ a₂
  sq22 : TC.T.comp c₂ g₂ = TC.T.comp g₃ b₂
  sq23 : TC.T.comp (TC.S.map a₂) h₂ = TC.T.comp h₃ c₂
  sq31 : TC.T.comp (TC.S.map f₁) a₃ = TC.T.comp b₃ f₃
  sq32 : TC.T.comp (TC.S.map g₁) b₃ = TC.T.comp c₃ g₃
  -- Anti-commutative bottom-right square
  sq33_anti : TC.T.comp (TC.S.map h₁) c₃ = TC.T.neg (TC.T.comp (TC.S.map a₃) h₃)

def Diagram3x3.row1 {TC : TriangulatedCat} (D : Diagram3x3 TC) : Triangle TC.T TC.S :=
  ⟨D.A₁, D.B₁, D.C₁, D.f₁, D.g₁, D.h₁⟩

def Diagram3x3.row2 {TC : TriangulatedCat} (D : Diagram3x3 TC) : Triangle TC.T TC.S :=
  ⟨D.A₂, D.B₂, D.C₂, D.f₂, D.g₂, D.h₂⟩

def Diagram3x3.row3 {TC : TriangulatedCat} (D : Diagram3x3 TC) : Triangle TC.T TC.S :=
  ⟨D.A₃, D.B₃, D.C₃, D.f₃, D.g₃, D.h₃⟩

def Diagram3x3.col1 {TC : TriangulatedCat} (D : Diagram3x3 TC) : Triangle TC.T TC.S :=
  ⟨D.A₁, D.A₂, D.A₃, D.a₁, D.a₂, D.a₃⟩

def Diagram3x3.col2 {TC : TriangulatedCat} (D : Diagram3x3 TC) : Triangle TC.T TC.S :=
  ⟨D.B₁, D.B₂, D.B₃, D.b₁, D.b₂, D.b₃⟩

def Diagram3x3.col3 {TC : TriangulatedCat} (D : Diagram3x3 TC) : Triangle TC.T TC.S :=
  ⟨D.C₁, D.C₂, D.C₃, D.c₁, D.c₂, D.c₃⟩

/-- Main theorem for MathOverflow 379275 (*3x3 lemma in triangulated categories*):
1. **Failure of the naive 3x3 lemma**: In every nontrivial triangulated category
   (`∃ V, id V ≠ 0`), there is a 3x3 diagram whose 3 columns and first 2 rows are
   distinguished triangles, all 9 squares commute (and square 9 anti-commutes), and all
   consecutive composites in row 3 are zero, yet row 3 is **not** distinguished.
2. **True Triangulated 3x3 Lemma (May Lemma 2.6 / BBD 1.1.11)**: Every commutative square
   with chosen distinguished completions on its four edges extends to a 3x3 diagram in
   which all 3 rows and all 3 columns are distinguished.
3. **Hom-Vanishing Criterion**: If `Hom(Σ A₁, C₂) = 0`, then the morphism `c₁ : C₁ → C₂`
   completing `(a₁, b₁)` to a triangle morphism `row1 → row2` is unique, and every
   such triangle morphism `(a₁, b₁, c₁)` extends to a full 3x3 diagram of distinguished
   triangles (is middling good).
4. **Non-Degenerate Model Witness**: There exists a nontrivial triangulated category
   with an object `V` satisfying `id V ≠ 0`. -/
theorem main :
    -- Clause 1: Universal counterexample to the naive triangulated 3x3 lemma
    (∀ (TC : TriangulatedCat) (V : TC.T.Obj),
      TC.T.id V ≠ TC.T.zero V V →
      ∃ D : Diagram3x3 TC,
        TC.dist D.row1 ∧ TC.dist D.row2 ∧
        TC.dist D.col1 ∧ TC.dist D.col2 ∧ TC.dist D.col3 ∧
        TC.T.comp (TC.S.map D.h₁) D.c₃ = TC.T.comp (TC.S.map D.a₃) D.h₃ ∧
        TC.T.comp D.g₃ D.f₃ = TC.T.zero D.A₃ D.C₃ ∧
        TC.T.comp D.h₃ D.g₃ = TC.T.zero D.B₃ (TC.S.obj D.A₃) ∧
        ¬ TC.dist D.row3) ∧
    -- Clause 2: Genuine Triangulated 3x3 Lemma (May Lemma 2.6 / BBD Prop. 1.1.11)
    (∀ (TC : TriangulatedCat)
      {A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ : TC.T.Obj}
      (f₁ : TC.T.Hom A₁ B₁) (g₁ : TC.T.Hom B₁ C₁) (h₁ : TC.T.Hom C₁ (TC.S.obj A₁))
      (f₂ : TC.T.Hom A₂ B₂) (g₂ : TC.T.Hom B₂ C₂) (h₂ : TC.T.Hom C₂ (TC.S.obj A₂))
      (a₁ : TC.T.Hom A₁ A₂) (a₂ : TC.T.Hom A₂ A₃) (a₃ : TC.T.Hom A₃ (TC.S.obj A₁))
      (b₁ : TC.T.Hom B₁ B₂) (b₂ : TC.T.Hom B₂ B₃) (b₃ : TC.T.Hom B₃ (TC.S.obj B₁)),
      TC.T.comp b₁ f₁ = TC.T.comp f₂ a₁ →
      TC.dist ⟨A₁, B₁, C₁, f₁, g₁, h₁⟩ →
      TC.dist ⟨A₂, B₂, C₂, f₂, g₂, h₂⟩ →
      TC.dist ⟨A₁, A₂, A₃, a₁, a₂, a₃⟩ →
      TC.dist ⟨B₁, B₂, B₃, b₁, b₂, b₃⟩ →
      ∃ D : Diagram3x3 TC,
        D.row1 = ⟨A₁, B₁, C₁, f₁, g₁, h₁⟩ ∧
        D.row2 = ⟨A₂, B₂, C₂, f₂, g₂, h₂⟩ ∧
        D.col1 = ⟨A₁, A₂, A₃, a₁, a₂, a₃⟩ ∧
        D.col2 = ⟨B₁, B₂, B₃, b₁, b₂, b₃⟩ ∧
        TC.dist D.row3 ∧ TC.dist D.col3) ∧
    -- Clause 3: Hom(Σ A₁, C₂) = 0 implies uniqueness of c₁ and middling-goodness
    (∀ (TC : TriangulatedCat)
      {A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ : TC.T.Obj}
      (f₁ : TC.T.Hom A₁ B₁) (g₁ : TC.T.Hom B₁ C₁) (h₁ : TC.T.Hom C₁ (TC.S.obj A₁))
      (f₂ : TC.T.Hom A₂ B₂) (g₂ : TC.T.Hom B₂ C₂) (h₂ : TC.T.Hom C₂ (TC.S.obj A₂))
      (a₁ : TC.T.Hom A₁ A₂) (a₂ : TC.T.Hom A₂ A₃) (a₃ : TC.T.Hom A₃ (TC.S.obj A₁))
      (b₁ : TC.T.Hom B₁ B₂) (b₂ : TC.T.Hom B₂ B₃) (b₃ : TC.T.Hom B₃ (TC.S.obj B₁)),
      TC.T.comp b₁ f₁ = TC.T.comp f₂ a₁ →
      TC.dist ⟨A₁, B₁, C₁, f₁, g₁, h₁⟩ →
      TC.dist ⟨A₂, B₂, C₂, f₂, g₂, h₂⟩ →
      TC.dist ⟨A₁, A₂, A₃, a₁, a₂, a₃⟩ →
      TC.dist ⟨B₁, B₂, B₃, b₁, b₂, b₃⟩ →
      (∀ u : TC.T.Hom (TC.S.obj A₁) C₂, u = TC.T.zero (TC.S.obj A₁) C₂) →
      (∀ c₁ c₁' : TC.T.Hom C₁ C₂,
        TC.T.comp c₁ g₁ = TC.T.comp g₂ b₁ →
        TC.T.comp c₁' g₁ = TC.T.comp g₂ b₁ →
        c₁ = c₁') ∧
      (∀ c₁ : TC.T.Hom C₁ C₂,
        TC.T.comp c₁ g₁ = TC.T.comp g₂ b₁ →
        TC.T.comp (TC.S.map a₁) h₁ = TC.T.comp h₂ c₁ →
        ∃ D : Diagram3x3 TC,
          D.row1 = ⟨A₁, B₁, C₁, f₁, g₁, h₁⟩ ∧
          D.row2 = ⟨A₂, B₂, C₂, f₂, g₂, h₂⟩ ∧
          D.col1 = ⟨A₁, A₂, A₃, a₁, a₂, a₃⟩ ∧
          D.col2 = ⟨B₁, B₂, B₃, b₁, b₂, b₃⟩ ∧
          HEq D.c₁ c₁ ∧ TC.dist D.row3 ∧ TC.dist D.col3)) ∧
    -- Clause 4: Non-degenerate model witness (nontrivial triangulated category exists)
    (∃ (TC : TriangulatedCat) (V : TC.T.Obj), TC.T.id V ≠ TC.T.zero V V) := by
  sorry

end OMA.S_mo_379275
