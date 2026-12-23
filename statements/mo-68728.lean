import Mathlib.Logic.Equiv.Defs

/-!
# The lax slice of a 2-category

Source: https://mathoverflow.net/questions/68728
Credit: @pankajarm

The question. Fix a 2-category `C` and an object `c`. Objects are pairs `(d, f)` with `f : d ⟶ c`;
a morphism `(d, f) ⟶ (e, g)` is a pair `(h, α)` of a 1-cell `h : d ⟶ e` and a 2-cell
`α : f ⇒ g ∘ h`. Is there a standard name for this construction?

The accepted answer calls it the lax slice of `C` over `c`, and contrasts it with the strict slice
(commuting triangles), the pseudo slice (invertible 2-cells) and the oplax variant (2-cells pointing
the other way). We state what makes that name correct, for a strict 2-category `C`:

1. The data of the question, with 2-cells `θ : h ⇒ h'` subject to `(g ◁ θ) • α = α'`, form a strict
   2-category whose identity and composite 1-cells are exactly the expected ones (`laxIdm`, `laxCmp`)
   and whose 2-cell operations are those of `C`.
2. It is isomorphic, as a strict 2-category, to the lax comma 2-category of the identity of `C`
   over the constant 2-functor at `c` (comma objects, morphisms and 2-cells are defined below for
   arbitrary 2-functors `F`, `G`, and a 2-category structure on the comma is part of the claim).
3. Universal property: for every strict 2-category `X`, 2-functors `X ⟶ C // c` correspond
   bijectively to pairs of a 2-functor `F : X ⟶ C` and a lax cone from `F` to `c`.
4. If `C` is locally discrete (an ordinary category), the lax slice is locally discrete and its
   1-cells are the commuting triangles of the ordinary slice, with the same underlying 1-cell.
5. The three notions differ: in some strict 2-category there are objects `X`, `Y` of the slice with a
   lax morphism `X ⟶ Y` but no strict and no oplax one, and an oplax morphism `Y ⟶ X` but no lax one.

Reading choices: we work with strict 2-categories and strict 2-functors (the question does not
specify, and the answer notes that the lax slice makes sense already there). Equalities between
2-cells whose 1-cell boundaries agree only propositionally are stated through `recast`, a transport
along both boundary equalities. All universes are equal, to keep the bookkeeping small.
-/

namespace OMA.S_mo_68728

universe u

/-- Transport of an element of a two-index family along equalities of both indices. -/
def recast {α : Type u} {P : α → α → Type u} {x x' y y' : α}
    (hx : x = x') (hy : y = y') (val : P x y) : P x' y' :=
  hx ▸ hy ▸ val

/-- The operations and laws of a strict 2-category on objects `Ob`, 1-cells `Mor`, 2-cells
`Cell`: `cmp` composes 1-cells, `vert` and `horiz` are the vertical and horizontal composites
of 2-cells. -/
structure TwoCatOps (Ob : Type u) (Mor : Ob → Ob → Type u)
    (Cell : {a b : Ob} → Mor a b → Mor a b → Type u) where
  idm : (a : Ob) → Mor a a
  cmp : {a b c : Ob} → Mor b c → Mor a b → Mor a c
  idm_cmp : ∀ {a b : Ob} (f : Mor a b), cmp (idm b) f = f
  cmp_idm : ∀ {a b : Ob} (f : Mor a b), cmp f (idm a) = f
  cmp_assoc : ∀ {a b c d : Ob} (h : Mor c d) (g : Mor b c) (f : Mor a b),
    cmp (cmp h g) f = cmp h (cmp g f)
  idc : {a b : Ob} → (f : Mor a b) → Cell f f
  vert : {a b : Ob} → {f g h : Mor a b} → Cell g h → Cell f g → Cell f h
  idc_vert : ∀ {a b : Ob} {f g : Mor a b} (α : Cell f g), vert (idc g) α = α
  vert_idc : ∀ {a b : Ob} {f g : Mor a b} (α : Cell f g), vert α (idc f) = α
  vert_assoc : ∀ {a b : Ob} {f g h k : Mor a b}
    (γ : Cell h k) (β : Cell g h) (α : Cell f g),
    vert (vert γ β) α = vert γ (vert β α)
  horiz : {a b c : Ob} → {g g' : Mor b c} → {f f' : Mor a b} →
    Cell g g' → Cell f f' → Cell (cmp g f) (cmp g' f')
  horiz_idc : ∀ {a b c : Ob} (g : Mor b c) (f : Mor a b),
    horiz (idc g) (idc f) = idc (cmp g f)
  exchange : ∀ {a b c : Ob} {g₀ g₁ g₂ : Mor b c} {f₀ f₁ f₂ : Mor a b}
    (β₂ : Cell g₁ g₂) (β₁ : Cell g₀ g₁) (α₂ : Cell f₁ f₂) (α₁ : Cell f₀ f₁),
    horiz (vert β₂ β₁) (vert α₂ α₁) = vert (horiz β₂ α₂) (horiz β₁ α₁)
  horiz_idm_left : ∀ {a b : Ob} {f g : Mor a b} (α : Cell f g),
    recast (idm_cmp f) (idm_cmp g) (horiz (idc (idm b)) α) = α
  horiz_idm_right : ∀ {a b : Ob} {f g : Mor a b} (α : Cell f g),
    recast (cmp_idm f) (cmp_idm g) (horiz α (idc (idm a))) = α
  horiz_assoc : ∀ {a b c d : Ob} {h h' : Mor c d} {g g' : Mor b c} {f f' : Mor a b}
    (γ : Cell h h') (β : Cell g g') (α : Cell f f'),
    recast (cmp_assoc h g f) (cmp_assoc h' g' f') (horiz (horiz γ β) α) =
      horiz γ (horiz β α)

/-- A strict 2-category: objects, 1-cells, 2-cells and the operations above. -/
structure TwoCat where
  Ob : Type u
  Mor : Ob → Ob → Type u
  Cell : {a b : Ob} → Mor a b → Mor a b → Type u
  ops : TwoCatOps Ob Mor Cell

/-- A strict 2-functor: it preserves identities and composites on the nose, for 1-cells and for
both compositions of 2-cells. -/
structure TwoFun (A B : TwoCat.{u}) where
  onOb : A.Ob → B.Ob
  onMor : {a b : A.Ob} → A.Mor a b → B.Mor (onOb a) (onOb b)
  onMor_idm : ∀ (a : A.Ob), onMor (A.ops.idm a) = B.ops.idm (onOb a)
  onMor_cmp : ∀ {a b c : A.Ob} (g : A.Mor b c) (f : A.Mor a b),
    onMor (A.ops.cmp g f) = B.ops.cmp (onMor g) (onMor f)
  onCell : {a b : A.Ob} → {f g : A.Mor a b} →
    A.Cell f g → B.Cell (onMor f) (onMor g)
  onCell_idc : ∀ {a b : A.Ob} (f : A.Mor a b), onCell (A.ops.idc f) = B.ops.idc (onMor f)
  onCell_vert : ∀ {a b : A.Ob} {f g h : A.Mor a b}
    (β : A.Cell g h) (α : A.Cell f g),
    onCell (A.ops.vert β α) = B.ops.vert (onCell β) (onCell α)
  onCell_horiz : ∀ {a b c : A.Ob} {g g' : A.Mor b c} {f f' : A.Mor a b}
    (β : A.Cell g g') (α : A.Cell f f'),
    recast (onMor_cmp g f) (onMor_cmp g' f') (onCell (A.ops.horiz β α)) =
      B.ops.horiz (onCell β) (onCell α)

/-- The identity 2-functor. -/
def idFun (C : TwoCat.{u}) : TwoFun C C where
  onOb x := x
  onMor f := f
  onMor_idm _ := rfl
  onMor_cmp _ _ := rfl
  onCell α := α
  onCell_idc _ := rfl
  onCell_vert _ _ := rfl
  onCell_horiz _ _ := rfl

/-- Composite of two 2-functors (first `F`, then `G`). -/
def compFun {A B C : TwoCat.{u}}
    (G : TwoFun B C) (F : TwoFun A B) : TwoFun A C where
  onOb x := G.onOb (F.onOb x)
  onMor f := G.onMor (F.onMor f)
  onMor_idm a := (congrArg G.onMor (F.onMor_idm a)).trans (G.onMor_idm (F.onOb a))
  onMor_cmp g f :=
    (congrArg G.onMor (F.onMor_cmp g f)).trans (G.onMor_cmp (F.onMor g) (F.onMor f))
  onCell α := G.onCell (F.onCell α)
  onCell_idc f := (congrArg G.onCell (F.onCell_idc f)).trans (G.onCell_idc (F.onMor f))
  onCell_vert β α :=
    (congrArg G.onCell (F.onCell_vert β α)).trans (G.onCell_vert (F.onCell β) (F.onCell α))
  onCell_horiz {a₀ _ c₀ g g' f f'} β α := by
    have trans2 : ∀ {u v u' v' u'' v'' : C.Mor (G.onOb (F.onOb a₀)) (G.onOb (F.onOb c₀))}
        (hx : u = u') (hx' : u' = u'') (hy : v = v') (hy' : v' = v'') (val : C.Cell u v),
        recast (P := C.Cell) (hx.trans hx') (hy.trans hy') val =
          recast hx' hy' (recast hx hy val) := by
      intro _ _ _ _ _ _ hx hx' hy hy' _; subst hx hx' hy hy'; rfl
    have along : ∀ {u v u' v' : B.Mor (F.onOb a₀) (F.onOb c₀)} (hx : u = u') (hy : v = v')
        (val : B.Cell u v),
        recast (P := C.Cell) (congrArg G.onMor hx) (congrArg G.onMor hy) (G.onCell val) =
          G.onCell (recast hx hy val) := by
      intro _ _ _ _ hx hy _; subst hx hy; rfl
    rw [trans2 (congrArg G.onMor (F.onMor_cmp g f)) _ (congrArg G.onMor (F.onMor_cmp g' f')) _,
      along (F.onMor_cmp g f) (F.onMor_cmp g' f'), F.onCell_horiz β α]
    exact G.onCell_horiz (F.onCell β) (F.onCell α)

/-- An isomorphism of strict 2-categories: two 2-functors inverse to each other. -/
structure TwoCatIso (A B : TwoCat.{u}) where
  fwd : TwoFun A B
  bwd : TwoFun B A
  bwd_fwd : compFun bwd fwd = idFun A
  fwd_bwd : compFun fwd bwd = idFun B

/-- The 2-category with one object, one 1-cell and one 2-cell. -/
def pointCat : TwoCat.{u} where
  Ob := PUnit
  Mor _ _ := PUnit
  Cell _ _ := PUnit
  ops :=
    { idm := fun _ => PUnit.unit
      cmp := fun _ _ => PUnit.unit
      idm_cmp := fun _ => rfl
      cmp_idm := fun _ => rfl
      cmp_assoc := fun _ _ _ => rfl
      idc := fun _ => PUnit.unit
      vert := fun _ _ => PUnit.unit
      idc_vert := fun _ => rfl
      vert_idc := fun _ => rfl
      vert_assoc := fun _ _ _ => rfl
      horiz := fun _ _ => PUnit.unit
      horiz_idc := fun _ _ => rfl
      exchange := fun _ _ _ _ => rfl
      horiz_idm_left := fun _ => rfl
      horiz_idm_right := fun _ => rfl
      horiz_assoc := fun _ _ _ => rfl }

/-- The 2-functor from `A` to `C` that is constant at the object `c`. -/
def constFun (A C : TwoCat.{u}) (c : C.Ob) : TwoFun A C where
  onOb _ := c
  onMor _ := C.ops.idm c
  onMor_idm _ := rfl
  onMor_cmp _ _ := (C.ops.idm_cmp (C.ops.idm c)).symm
  onCell _ := C.ops.idc (C.ops.idm c)
  onCell_idc _ := rfl
  onCell_vert _ _ := (C.ops.idc_vert (C.ops.idc (C.ops.idm c))).symm
  onCell_horiz _ _ := by
    have hcast : ∀ {f g : C.Mor c c} (e : f = g),
        recast e e (C.ops.idc f) = C.ops.idc g := by
      intro f g e; cases e; rfl
    exact Eq.trans
      (hcast (C.ops.idm_cmp (C.ops.idm c)).symm)
      (C.ops.horiz_idc (C.ops.idm c) (C.ops.idm c)).symm


/-! ## The construction of the question -/

/-- An object `(d, f)`: an object `d` with a 1-cell `f : d ⟶ c`. -/
structure LaxOb (C : TwoCat.{u}) (c : C.Ob) where
  src : C.Ob
  toBase : C.Mor src c

/-- A morphism `(h, α) : (d, f) ⟶ (e, g)`, with `h : d ⟶ e` and `α : f ⇒ g ∘ h`. -/
structure LaxMor (C : TwoCat.{u}) (c : C.Ob) (X Y : LaxOb C c) where
  base : C.Mor X.src Y.src
  fill : C.Cell X.toBase (C.ops.cmp Y.toBase base)

/-- A 2-cell `(h, α) ⇒ (h', α')`: a 2-cell `θ : h ⇒ h'` with `(g ◁ θ) • α = α'`. -/
structure LaxCell (C : TwoCat.{u}) (c : C.Ob) {X Y : LaxOb C c} (u v : LaxMor C c X Y) where
  core : C.Cell u.base v.base
  compat : C.ops.vert (C.ops.horiz (C.ops.idc Y.toBase) core) u.fill = v.fill

/-- The identity morphism `(1_d, 1_f)`. -/
def laxIdm (C : TwoCat.{u}) (c : C.Ob) (X : LaxOb C c) : LaxMor C c X X where
  base := C.ops.idm X.src
  fill := recast rfl (C.ops.cmp_idm X.toBase).symm (C.ops.idc X.toBase)

/-- Composite of `(h, α) : (d, f) ⟶ (e, g)` and `(k, β) : (e, g) ⟶ (e', g')`:
the 1-cell `k ∘ h` with the 2-cell `(β ▷ h) • α`. -/
def laxCmp (C : TwoCat.{u}) (c : C.Ob) {X Y Z : LaxOb C c}
    (v : LaxMor C c Y Z) (u : LaxMor C c X Y) : LaxMor C c X Z where
  base := C.ops.cmp v.base u.base
  fill := C.ops.vert
    (recast rfl (C.ops.cmp_assoc Z.toBase v.base u.base) (C.ops.horiz v.fill (C.ops.idc u.base)))
    u.fill

/-- The 2-category on the data of the question for a chosen structure `S`. -/
abbrev laxSlice (C : TwoCat.{u}) (c : C.Ob)
    (S : TwoCatOps (LaxOb C c) (LaxMor C c) (LaxCell C c)) : TwoCat.{u} :=
  ⟨LaxOb C c, LaxMor C c, LaxCell C c, S⟩

/-- `S` has the expected identities and composites: those of the question on 1-cells, and on
2-cells those of `C` applied to the underlying 2-cells. -/
def IsExpected (C : TwoCat.{u}) (c : C.Ob)
    (S : TwoCatOps (LaxOb C c) (LaxMor C c) (LaxCell C c)) : Prop :=
  S.idm = laxIdm C c ∧
  (∀ {X Y Z : LaxOb C c} (v : LaxMor C c Y Z) (u : LaxMor C c X Y), S.cmp v u = laxCmp C c v u) ∧
  (∀ {X Y : LaxOb C c} (u : LaxMor C c X Y), (S.idc u).core = C.ops.idc u.base) ∧
  (∀ {X Y : LaxOb C c} {u v w : LaxMor C c X Y} (β : LaxCell C c v w) (α : LaxCell C c u v),
    (S.vert β α).core = C.ops.vert β.core α.core) ∧
  (∀ {X Y Z : LaxOb C c} {v v' : LaxMor C c Y Z} {u u' : LaxMor C c X Y}
    (β : LaxCell C c v v') (α : LaxCell C c u u'),
    HEq (S.horiz β α).core (C.ops.horiz β.core α.core))

/-! ## Lax comma 2-categories -/

/-- An object of the lax comma `F ↓ G`: objects `a`, `b` and a 1-cell `F a ⟶ G b`. -/
structure CommaOb {A B C : TwoCat.{u}} (F : TwoFun A C) (G : TwoFun B C) where
  lft : A.Ob
  rgt : B.Ob
  arr : C.Mor (F.onOb lft) (G.onOb rgt)

/-- A morphism of the lax comma: 1-cells on both sides and a 2-cell filling the square. -/
structure CommaMor {A B C : TwoCat.{u}} (F : TwoFun A C) (G : TwoFun B C)
    (X Y : CommaOb F G) where
  mapL : A.Mor X.lft Y.lft
  mapR : B.Mor X.rgt Y.rgt
  fill : C.Cell (C.ops.cmp (G.onMor mapR) X.arr) (C.ops.cmp Y.arr (F.onMor mapL))

/-- A 2-cell of the lax comma: 2-cells on both sides, compatible with the filling 2-cells. -/
structure CommaCell {A B C : TwoCat.{u}} (F : TwoFun A C) (G : TwoFun B C)
    {X Y : CommaOb F G} (u v : CommaMor F G X Y) where
  coreL : A.Cell u.mapL v.mapL
  coreR : B.Cell u.mapR v.mapR
  compat : C.ops.vert (C.ops.horiz (C.ops.idc Y.arr) (F.onCell coreL)) u.fill =
    C.ops.vert v.fill (C.ops.horiz (G.onCell coreR) (C.ops.idc X.arr))

/-- The lax comma of the identity of `C` over the constant 2-functor at `c`, for a chosen
2-category structure `K` on its data. -/
abbrev idOverConst (C : TwoCat.{u}) (c : C.Ob)
    (K : TwoCatOps (CommaOb (idFun C) (constFun pointCat C c))
      (CommaMor (idFun C) (constFun pointCat C c))
      (CommaCell (idFun C) (constFun pointCat C c))) : TwoCat.{u} :=
  ⟨CommaOb (idFun C) (constFun pointCat C c), CommaMor (idFun C) (constFun pointCat C c),
    CommaCell (idFun C) (constFun pointCat C c), K⟩

/-! ## Lax cones, discreteness and the other slices -/

/-- A lax cone from a 2-functor `F : X ⟶ C` to the object `c`: a side `F x ⟶ c` for each `x`, and
for each `h : x ⟶ y` a 2-cell from the side at `x` to the side at `y` composed with `F h`,
compatible with identities, composites and 2-cells of `X`. -/
structure LaxConeTo (X C : TwoCat.{u}) (c : C.Ob) (F : TwoFun X C) where
  side : (x : X.Ob) → C.Mor (F.onOb x) c
  fill : {x y : X.Ob} → (h : X.Mor x y) → C.Cell (side x) (C.ops.cmp (side y) (F.onMor h))
  fill_idm : ∀ (x : X.Ob),
    recast rfl ((congrArg (C.ops.cmp (side x)) (F.onMor_idm x)).trans (C.ops.cmp_idm (side x)))
      (fill (X.ops.idm x)) = C.ops.idc (side x)
  fill_cmp : ∀ {x y z : X.Ob} (k : X.Mor y z) (h : X.Mor x y),
    recast rfl (congrArg (C.ops.cmp (side z)) (F.onMor_cmp k h)) (fill (X.ops.cmp k h)) =
      C.ops.vert
        (recast rfl (C.ops.cmp_assoc (side z) (F.onMor k) (F.onMor h))
          (C.ops.horiz (fill k) (C.ops.idc (F.onMor h))))
        (fill h)
  fill_cell : ∀ {x y : X.Ob} {h h' : X.Mor x y} (θ : X.Cell h h'),
    C.ops.vert (C.ops.horiz (C.ops.idc (side y)) (F.onCell θ)) (fill h) = fill h'

/-- Locally discrete: a 2-cell exists only between equal 1-cells, and then it is unique. -/
def LocDiscrete (C : TwoCat.{u}) : Prop :=
  (∀ {a b : C.Ob} {f g : C.Mor a b}, C.Cell f g → f = g) ∧
  (∀ {a b : C.Ob} {f g : C.Mor a b} (α β : C.Cell f g), α = β)

/-- A morphism of the strict slice: `h : d ⟶ e` with `g ∘ h = f`. -/
structure CommTri (C : TwoCat.{u}) (c : C.Ob) (X Y : LaxOb C c) where
  base : C.Mor X.src Y.src
  tri : C.ops.cmp Y.toBase base = X.toBase

/-- A morphism of the oplax slice: `h : d ⟶ e` with a 2-cell `g ∘ h ⇒ f`. -/
structure OplaxMor (C : TwoCat.{u}) (c : C.Ob) (X Y : LaxOb C c) where
  base : C.Mor X.src Y.src
  fill : C.Cell (C.ops.cmp Y.toBase base) X.toBase

/-- The lax slice: the data of the question carry a strict 2-category structure with the expected
operations; it is isomorphic to the lax comma of the identity over the constant at `c`; it
classifies lax cones to `c`; it reduces to the ordinary slice when `C` is locally discrete; and it
differs from both the strict and the oplax slices. -/
theorem main :
    (∀ (C : TwoCat.{u}) (c : C.Ob),
      ∃ S : TwoCatOps (LaxOb C c) (LaxMor C c) (LaxCell C c),
        IsExpected C c S ∧
        (∃ K, Nonempty (TwoCatIso (laxSlice C c S) (idOverConst C c K))) ∧
        (∀ X : TwoCat.{u},
          Nonempty (TwoFun X (laxSlice C c S) ≃ Σ F : TwoFun X C, LaxConeTo X C c F)) ∧
        (LocDiscrete C →
          LocDiscrete (laxSlice C c S) ∧
          ∀ X Y : LaxOb C c,
            ∃ e : LaxMor C c X Y ≃ CommTri C c X Y, ∀ u, (e u).base = u.base)) ∧
    ∃ (C : TwoCat.{0}) (c : C.Ob) (X Y : LaxOb C c),
      Nonempty (LaxMor C c X Y) ∧ IsEmpty (CommTri C c X Y) ∧ IsEmpty (OplaxMor C c X Y) ∧
      Nonempty (OplaxMor C c Y X) ∧ IsEmpty (LaxMor C c Y X) := by
  sorry

end OMA.S_mo_68728
