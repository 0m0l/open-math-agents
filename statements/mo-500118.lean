import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_500118

/-!
Formalization of MathOverflow 500118:
"Beck-Chevalley Cell for framed bicategories"

We formalize:
1. Double categories and framed bicategories (via companions, conjoints, and cartesian
   2-cells closed under horizontal composition, following Shulman's framework).
2. The canonical Beck-Chevalley 2-cell (BCC) `q^* ⊙ p_! ⇒ g_! ⊙ f^*` arising from a
   commuting vertical square `f ∘ p = g ∘ q` in a framed bicategory, together with its
   exact universal characterization via the cartesian cell `ε_g ⊙ ε^*_f`.
3. Question 1: Given a strict double functor `F : E → B`, the pushed-forward
   factorization diagram in `B_1` (whose vertical source and target projections recover
   the commuting square in `B_0`), unique recovery of the BCC in `E_1` when `F` is
   locally faithful on globular 2-cells, strict preservation when `B` is framed and `F`
   preserves companions/conjoints, and a concrete counterexample showing non-uniqueness
   without local faithfulness.
4. Question 2: Given a double fibration `F : E → B` between framed bicategories,
   lifting a Beck-Chevalley cell from `B_1` to `E_1` via an `F_1`-cartesian lift, the
   unique vertical fiber comparison cell `κ` relating `BC_E` to the cartesian lift, and
   the characterization that `BC_E` is itself `F_1`-cartesian iff `κ` is a globular
   isomorphism (in particular, whenever `BC_E` is invertible).
5. Non-degenerate concrete witnesses (`Z2SquareDC` and `BoolCellDC → TermDC`).
-/

universe u

/-- A double category with vertical category `Obj, VHom`, horizontal arrows `HHom`,
and 2-cells `Cell M N` with vertical source/target projections `srcV, tgtV`. -/
structure DoubleCat where
  Obj : Type u
  VHom : Obj → Obj → Type u
  vid : ∀ A : Obj, VHom A A
  vcomp : ∀ {A B C : Obj}, VHom B C → VHom A B → VHom A C
  vid_vcomp : ∀ {A B : Obj} (f : VHom A B), vcomp (vid B) f = f
  vcomp_vid : ∀ {A B : Obj} (f : VHom A B), vcomp f (vid A) = f
  vcomp_assoc : ∀ {A B C D : Obj} (h : VHom C D) (g : VHom B C) (f : VHom A B),
    vcomp (vcomp h g) f = vcomp h (vcomp g f)
  HHom : Obj → Obj → Type u
  hunit : ∀ A : Obj, HHom A A
  hcomp : ∀ {A B C : Obj}, HHom A B → HHom B C → HHom A C
  Cell : ∀ {A B A' B' : Obj}, HHom A B → HHom A' B' → Type u
  srcV : ∀ {A B A' B' : Obj} {M : HHom A B} {N : HHom A' B'}, Cell M N → VHom A A'
  tgtV : ∀ {A B A' B' : Obj} {M : HHom A B} {N : HHom A' B'}, Cell M N → VHom B B'
  cid : ∀ {A B : Obj} (M : HHom A B), Cell M M
  srcV_cid : ∀ {A B : Obj} (M : HHom A B), srcV (cid M) = vid A
  tgtV_cid : ∀ {A B : Obj} (M : HHom A B), tgtV (cid M) = vid B
  vcompCell : ∀ {A B A' B' A'' B'' : Obj}
    {M : HHom A B} {M' : HHom A' B'} {M'' : HHom A'' B''},
    Cell M' M'' → Cell M M' → Cell M M''
  srcV_vcompCell : ∀ {A B A' B' A'' B'' : Obj}
    {M : HHom A B} {M' : HHom A' B'} {M'' : HHom A'' B''}
    (β : Cell M' M'') (α : Cell M M'),
    srcV (vcompCell β α) = vcomp (srcV β) (srcV α)
  tgtV_vcompCell : ∀ {A B A' B' A'' B'' : Obj}
    {M : HHom A B} {M' : HHom A' B'} {M'' : HHom A'' B''}
    (β : Cell M' M'') (α : Cell M M'),
    tgtV (vcompCell β α) = vcomp (tgtV β) (tgtV α)
  cid_vcompCell : ∀ {A B A' B' : Obj} {M : HHom A B} {N : HHom A' B'} (α : Cell M N),
    vcompCell (cid N) α = α
  vcompCell_cid : ∀ {A B A' B' : Obj} {M : HHom A B} {N : HHom A' B'} (α : Cell M N),
    vcompCell α (cid M) = α
  vcompCell_assoc : ∀ {A₀ B₀ A₁ B₁ A₂ B₂ A₃ B₃ : Obj}
    {M₀ : HHom A₀ B₀} {M₁ : HHom A₁ B₁} {M₂ : HHom A₂ B₂} {M₃ : HHom A₃ B₃}
    (γ : Cell M₂ M₃) (β : Cell M₁ M₂) (α : Cell M₀ M₁),
    vcompCell (vcompCell γ β) α = vcompCell γ (vcompCell β α)
  hunitCell : ∀ {A A' : Obj} (f : VHom A A'), Cell (hunit A) (hunit A')
  srcV_hunitCell : ∀ {A A' : Obj} (f : VHom A A'), srcV (hunitCell f) = f
  tgtV_hunitCell : ∀ {A A' : Obj} (f : VHom A A'), tgtV (hunitCell f) = f
  hunitCell_vid : ∀ (A : Obj), hunitCell (vid A) = cid (hunit A)
  hunitCell_vcomp : ∀ {A B C : Obj} (g : VHom B C) (f : VHom A B),
    hunitCell (vcomp g f) = vcompCell (hunitCell g) (hunitCell f)
  hcompCell : ∀ {A B C A' B' C' : Obj}
    {M : HHom A B} {M' : HHom A' B'} {N : HHom B C} {N' : HHom B' C'}
    (α : Cell M M') (β : Cell N N'),
    tgtV α = srcV β → Cell (hcomp M N) (hcomp M' N')
  srcV_hcompCell : ∀ {A B C A' B' C' : Obj}
    {M : HHom A B} {M' : HHom A' B'} {N : HHom B C} {N' : HHom B' C'}
    (α : Cell M M') (β : Cell N N') (h : tgtV α = srcV β),
    srcV (hcompCell α β h) = srcV α
  tgtV_hcompCell : ∀ {A B C A' B' C' : Obj}
    {M : HHom A B} {M' : HHom A' B'} {N : HHom B C} {N' : HHom B' C'}
    (α : Cell M M') (β : Cell N N') (h : tgtV α = srcV β),
    tgtV (hcompCell α β h) = tgtV β
  hcompCell_cid : ∀ {A B C : Obj} (M : HHom A B) (N : HHom B C)
    (h : tgtV (cid M) = srcV (cid N)),
    hcompCell (cid M) (cid N) h = cid (hcomp M N)
  interchange : ∀ {A B C A' B' C' A'' B'' C'' : Obj}
    {M : HHom A B} {M' : HHom A' B'} {M'' : HHom A'' B''}
    {N : HHom B C} {N' : HHom B' C'} {N'' : HHom B'' C''}
    (α₂ : Cell M' M'') (α₁ : Cell M M')
    (β₂ : Cell N' N'') (β₁ : Cell N N')
    (h₂ : tgtV α₂ = srcV β₂) (h₁ : tgtV α₁ = srcV β₁)
    (h₁₂ : tgtV (vcompCell α₂ α₁) = srcV (vcompCell β₂ β₁)),
    vcompCell (hcompCell α₂ β₂ h₂) (hcompCell α₁ β₁ h₁) =
      hcompCell (vcompCell α₂ α₁) (vcompCell β₂ β₁) h₁₂

/-- Transport a 2-cell along equalities of horizontal arrows. -/
def castCell (D : DoubleCat.{u}) {A B A' B' : D.Obj}
    {M₁ M₂ : D.HHom A B} {N₁ N₂ : D.HHom A' B'}
    (hM : M₁ = M₂) (hN : N₁ = N₂) (α : D.Cell M₁ N₁) : D.Cell M₂ N₂ :=
  hM ▸ hN ▸ α

/-- A 2-cell is globular if its vertical source and target boundaries are identities. -/
def IsGlobular {D : DoubleCat.{u}} {A B : D.Obj} {M N : D.HHom A B}
    (α : D.Cell M N) : Prop :=
  D.srcV α = D.vid A ∧ D.tgtV α = D.vid B

/-- A globular 2-cell is a globular isomorphism if it has a globular two-sided vertical inverse. -/
def IsGlobularIso {D : DoubleCat.{u}} {A B : D.Obj} {M N : D.HHom A B}
    (α : D.Cell M N) : Prop :=
  IsGlobular α ∧
    ∃ (β : D.Cell N M),
      IsGlobular β ∧ D.vcompCell β α = D.cid M ∧ D.vcompCell α β = D.cid N

/-- A 2-cell `α : M ⇒ N` is cartesian for `(srcV, tgtV) : D₁ → D₀ × D₀`. -/
def IsCartesianCell (D : DoubleCat.{u}) {A B A' B' : D.Obj}
    {M : D.HHom A B} {N : D.HHom A' B'} (α : D.Cell M N) : Prop :=
  ∀ {X Y : D.Obj} {K : D.HHom X Y} (γ : D.Cell K N)
    (u : D.VHom X A) (v : D.VHom Y B),
    D.srcV γ = D.vcomp (D.srcV α) u →
    D.tgtV γ = D.vcomp (D.tgtV α) v →
    ∃! (δ : D.Cell K M),
      D.srcV δ = u ∧ D.tgtV δ = v ∧ D.vcompCell α δ = γ

/-- Companion `f_!` of a vertical arrow `f : A → B` in a double category. -/
structure Companion (D : DoubleCat.{u}) {A B : D.Obj} (f : D.VHom A B) where
  obj : D.HHom A B
  eta : D.Cell (D.hunit A) obj
  eps : D.Cell obj (D.hunit B)
  srcV_eta : D.srcV eta = D.vid A
  tgtV_eta : D.tgtV eta = f
  srcV_eps : D.srcV eps = f
  tgtV_eps : D.tgtV eps = D.vid B
  vcomp_eps_eta : D.vcompCell eps eta = D.hunitCell f
  eps_cartesian : IsCartesianCell D eps

/-- Conjoint `f^*` of a vertical arrow `f : A → B` in a double category. -/
structure Conjoint (D : DoubleCat.{u}) {A B : D.Obj} (f : D.VHom A B) where
  obj : D.HHom B A
  eta : D.Cell (D.hunit A) obj
  eps : D.Cell obj (D.hunit B)
  srcV_eta : D.srcV eta = f
  tgtV_eta : D.tgtV eta = D.vid A
  srcV_eps : D.srcV eps = D.vid B
  tgtV_eps : D.tgtV eps = f
  vcomp_eps_eta : D.vcompCell eps eta = D.hunitCell f
  eps_cartesian : IsCartesianCell D eps

/-- A framed bicategory (Shulman): a double category in which every vertical morphism has a
companion and a conjoint, and cartesian 2-cells are closed under horizontal composition. -/
structure FramedBicategory extends DoubleCat.{u} where
  companion : ∀ {A B : Obj} (f : VHom A B), Companion toDoubleCat f
  conjoint : ∀ {A B : Obj} (f : VHom A B), Conjoint toDoubleCat f
  hcomp_cartesian : ∀ {A B C A' B' C' : Obj}
    {M : HHom A B} {M' : HHom A' B'} {N : HHom B C} {N' : HHom B' C'}
    (α : Cell M M') (β : Cell N N') (h : tgtV α = srcV β),
    IsCartesianCell toDoubleCat α →
    IsCartesianCell toDoubleCat β →
    IsCartesianCell toDoubleCat (hcompCell α β h)

/-- A commuting square of vertical morphisms `f ∘ p = g ∘ q` in a double category. -/
structure VerticalSquare (D : DoubleCat.{u}) where
  P : D.Obj
  A : D.Obj
  B : D.Obj
  C : D.Obj
  p : D.VHom P A
  q : D.VHom P B
  f : D.VHom A C
  g : D.VHom B C
  comm : D.vcomp f p = D.vcomp g q

/-- The vertical pullback universal property for a commuting vertical square. -/
def IsPullbackSquare (D : DoubleCat.{u}) (sq : VerticalSquare D) : Prop :=
  ∀ {X : D.Obj} (a : D.VHom X sq.A) (b : D.VHom X sq.B),
    D.vcomp sq.f a = D.vcomp sq.g b →
    ∃! (u : D.VHom X sq.P), D.vcomp sq.p u = a ∧ D.vcomp sq.q u = b

/-- The canonical Beck-Chevalley 2-cell (BCC) `q^* ⊙ p_! ⇒ g_! ⊙ f^*` associated to a
commuting vertical square `f ∘ p = g ∘ q` in a framed bicategory. -/
def beckChevalleyCell (E : FramedBicategory.{u}) (sq : VerticalSquare E.toDoubleCat) :
    E.Cell (E.hcomp (E.conjoint sq.q).obj (E.companion sq.p).obj)
           (E.hcomp (E.companion sq.g).obj (E.conjoint sq.f).obj) :=
  let leftCell := E.vcompCell (E.companion sq.g).eta (E.conjoint sq.q).eps
  let rightCell := E.vcompCell (E.conjoint sq.f).eta (E.companion sq.p).eps
  have hmid : E.tgtV leftCell = E.srcV rightCell := by
    rw [E.tgtV_vcompCell, (E.companion sq.g).tgtV_eta, (E.conjoint sq.q).tgtV_eps,
        E.srcV_vcompCell, (E.conjoint sq.f).srcV_eta, (E.companion sq.p).srcV_eps,
        sq.comm]
  E.hcompCell leftCell rightCell hmid

/-- The cartesian counit 2-cell `ε_g ⊙ ε^*_f : g_! ⊙ f^* ⇒ U_C ⊙ U_C`. -/
def bcCounitCell (E : FramedBicategory.{u}) (sq : VerticalSquare E.toDoubleCat) :
    E.Cell (E.hcomp (E.companion sq.g).obj (E.conjoint sq.f).obj)
           (E.hcomp (E.hunit sq.C) (E.hunit sq.C)) :=
  have hmid : E.tgtV (E.companion sq.g).eps = E.srcV (E.conjoint sq.f).eps := by
    rw [(E.companion sq.g).tgtV_eps, (E.conjoint sq.f).srcV_eps]
  E.hcompCell (E.companion sq.g).eps (E.conjoint sq.f).eps hmid

/-- The composite boundary 2-cell `(U_g ∘_v ε^*_q) ⊙ (U_f ∘_v ε_p) : q^* ⊙ p_! ⇒ U_C ⊙ U_C`. -/
def bcBoundaryCell (E : FramedBicategory.{u}) (sq : VerticalSquare E.toDoubleCat) :
    E.Cell (E.hcomp (E.conjoint sq.q).obj (E.companion sq.p).obj)
           (E.hcomp (E.hunit sq.C) (E.hunit sq.C)) :=
  let l := E.vcompCell (E.hunitCell sq.g) (E.conjoint sq.q).eps
  let r := E.vcompCell (E.hunitCell sq.f) (E.companion sq.p).eps
  have hmid : E.tgtV l = E.srcV r := by
    rw [E.tgtV_vcompCell, E.tgtV_hunitCell, (E.conjoint sq.q).tgtV_eps,
        E.srcV_vcompCell, E.srcV_hunitCell, (E.companion sq.p).srcV_eps,
        sq.comm]
  E.hcompCell l r hmid

/-- A strict double functor `F : E → B` between double categories. -/
structure StrictDoubleFunctor (E B : DoubleCat.{u}) where
  obj : E.Obj → B.Obj
  vmap : ∀ {A A' : E.Obj}, E.VHom A A' → B.VHom (obj A) (obj A')
  vmap_vid : ∀ A : E.Obj, vmap (E.vid A) = B.vid (obj A)
  vmap_vcomp : ∀ {A A' A'' : E.Obj} (g : E.VHom A' A'') (f : E.VHom A A'),
    vmap (E.vcomp g f) = B.vcomp (vmap g) (vmap f)
  hmap : ∀ {A A' : E.Obj}, E.HHom A A' → B.HHom (obj A) (obj A')
  hmap_hunit : ∀ A : E.Obj, hmap (E.hunit A) = B.hunit (obj A)
  hmap_hcomp : ∀ {A A' A'' : E.Obj} (M : E.HHom A A') (N : E.HHom A' A''),
    hmap (E.hcomp M N) = B.hcomp (hmap M) (hmap N)
  cmap : ∀ {A B₁ A' B₁' : E.Obj} {M : E.HHom A B₁} {N : E.HHom A' B₁'},
    E.Cell M N → B.Cell (hmap M) (hmap N)
  srcV_cmap : ∀ {A B₁ A' B₁' : E.Obj} {M : E.HHom A B₁} {N : E.HHom A' B₁'}
    (α : E.Cell M N), B.srcV (cmap α) = vmap (E.srcV α)
  tgtV_cmap : ∀ {A B₁ A' B₁' : E.Obj} {M : E.HHom A B₁} {N : E.HHom A' B₁'}
    (α : E.Cell M N), B.tgtV (cmap α) = vmap (E.tgtV α)
  cmap_cid : ∀ {A B₁ : E.Obj} (M : E.HHom A B₁), cmap (E.cid M) = B.cid (hmap M)
  cmap_vcompCell : ∀ {A B₁ A' B₁' A'' B₁'' : E.Obj}
    {M : E.HHom A B₁} {M' : E.HHom A' B₁'} {M'' : E.HHom A'' B₁''}
    (β : E.Cell M' M'') (α : E.Cell M M'),
    cmap (E.vcompCell β α) = B.vcompCell (cmap β) (cmap α)
  cmap_hunitCell : ∀ {A A' : E.Obj} (f : E.VHom A A'),
    castCell B (hmap_hunit A) (hmap_hunit A') (cmap (E.hunitCell f)) =
      B.hunitCell (vmap f)
  cmap_hcompCell : ∀ {A B₁ C A' B₁' C' : E.Obj}
    {M : E.HHom A B₁} {M' : E.HHom A' B₁'} {N : E.HHom B₁ C} {N' : E.HHom B₁' C'}
    (α : E.Cell M M') (β : E.Cell N N')
    (h : E.tgtV α = E.srcV β)
    (h' : B.tgtV (cmap α) = B.srcV (cmap β)),
    castCell B (hmap_hcomp M N) (hmap_hcomp M' N') (cmap (E.hcompCell α β h)) =
      B.hcompCell (cmap α) (cmap β) h'

/-- Image of a vertical square under a strict double functor. -/
def mapSquare {E B : DoubleCat.{u}} (F : StrictDoubleFunctor E B)
    (sq : VerticalSquare E) : VerticalSquare B where
  P := F.obj sq.P
  A := F.obj sq.A
  B := F.obj sq.B
  C := F.obj sq.C
  p := F.vmap sq.p
  q := F.vmap sq.q
  f := F.vmap sq.f
  g := F.vmap sq.g
  comm := by
    rw [← F.vmap_vcomp, ← F.vmap_vcomp, sq.comm]

/-- A strict double functor is locally faithful on globular 2-cells if two globular cells
with the same source, target, and image under `F.cmap` are equal. -/
def IsGlobularFaithful {E B : DoubleCat.{u}} (F : StrictDoubleFunctor E B) : Prop :=
  ∀ {A B₁ : E.Obj} {M N : E.HHom A B₁} (α β : E.Cell M N),
    IsGlobular α → IsGlobular β → F.cmap α = F.cmap β → α = β

/-- Strict preservation of the chosen companions and conjoints between framed bicategories. -/
structure PreservesFraming {E B : FramedBicategory.{u}}
    (F : StrictDoubleFunctor E.toDoubleCat B.toDoubleCat) : Prop where
  comp_obj : ∀ {A A' : E.Obj} (f : E.VHom A A'),
    F.hmap (E.companion f).obj = (B.companion (F.vmap f)).obj
  conj_obj : ∀ {A A' : E.Obj} (f : E.VHom A A'),
    F.hmap (E.conjoint f).obj = (B.conjoint (F.vmap f)).obj
  comp_eta : ∀ {A A' : E.Obj} (f : E.VHom A A'),
    castCell B.toDoubleCat (F.hmap_hunit A) (comp_obj f)
      (F.cmap (E.companion f).eta) = (B.companion (F.vmap f)).eta
  comp_eps : ∀ {A A' : E.Obj} (f : E.VHom A A'),
    castCell B.toDoubleCat (comp_obj f) (F.hmap_hunit A')
      (F.cmap (E.companion f).eps) = (B.companion (F.vmap f)).eps
  conj_eta : ∀ {A A' : E.Obj} (f : E.VHom A A'),
    castCell B.toDoubleCat (F.hmap_hunit A) (conj_obj f)
      (F.cmap (E.conjoint f).eta) = (B.conjoint (F.vmap f)).eta
  conj_eps : ∀ {A A' : E.Obj} (f : E.VHom A A'),
    castCell B.toDoubleCat (conj_obj f) (F.hmap_hunit A')
      (F.cmap (E.conjoint f).eps) = (B.conjoint (F.vmap f)).eps

/-- A globular 2-cell `α : M ⇒ N` in `E` is `F_1`-cartesian over its image `F.cmap α`
with respect to globular 2-cells. -/
def IsGlobularFibrationCartesian {E B : DoubleCat.{u}} (F : StrictDoubleFunctor E B)
    {A B₁ : E.Obj} {M N : E.HHom A B₁} (α : E.Cell M N) : Prop :=
  IsGlobular α ∧
    ∀ {K : E.HHom A B₁} (γ : E.Cell K N) (δB : B.Cell (F.hmap K) (F.hmap M)),
      IsGlobular γ →
      IsGlobular δB →
      B.vcompCell (F.cmap α) δB = F.cmap γ →
      ∃! (δ : E.Cell K M),
        IsGlobular δ ∧ F.cmap δ = δB ∧ E.vcompCell α δ = γ

/-- A strict double functor `F : E → B` is a globular cell fibration if every globular
2-cell `β : M_B ⇒ F.hmap N` in `B` admits an `F_1`-cartesian lift in `E`. -/
def IsGlobularCellFibration {E B : DoubleCat.{u}} (F : StrictDoubleFunctor E B) : Prop :=
  ∀ {A B₁ : E.Obj} {M_B : B.HHom (F.obj A) (F.obj B₁)} {N : E.HHom A B₁}
    (β : B.Cell M_B (F.hmap N)),
    IsGlobular β →
    ∃ (M : E.HHom A B₁) (hM : F.hmap M = M_B) (α : E.Cell M N),
      IsGlobularFibrationCartesian F α ∧
      castCell B hM rfl (F.cmap α) = β

/-- Concrete non-degenerate framed bicategory `Z2SquareDC`: one object, vertical and
horizontal arrows `Bool` (group Z/2Z under xor), and 2-cells commuting squares in Z/2Z. -/
def Z2SquareDC : DoubleCat.{0} where
  Obj := PUnit
  VHom _ _ := Bool
  vid _ := false
  vcomp g f := xor g f
  vid_vcomp f := by cases f <;> rfl
  vcomp_vid f := by cases f <;> rfl
  vcomp_assoc h g f := by cases h <;> cases g <;> cases f <;> rfl
  HHom _ _ := Bool
  hunit _ := false
  hcomp m n := xor m n
  Cell m n := { p : Bool × Bool // xor p.2 m = xor n p.1 }
  srcV c := c.1.1
  tgtV c := c.1.2
  cid m := ⟨(false, false), by cases m <;> rfl⟩
  srcV_cid _ := rfl
  tgtV_cid _ := rfl
  vcompCell {A B A' B' A'' B'' M M' M''} β α := ⟨(xor β.1.1 α.1.1, xor β.1.2 α.1.2), by
    rcases α with ⟨⟨a1, a2⟩, ha⟩
    rcases β with ⟨⟨b1, b2⟩, hb⟩
    cases M <;> cases M' <;> cases M'' <;>
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
      first | rfl | contradiction⟩
  srcV_vcompCell _ _ := rfl
  tgtV_vcompCell _ _ := rfl
  cid_vcompCell α := by
    rcases α with ⟨⟨a1, a2⟩, ha⟩
    apply Subtype.ext
    cases a1 <;> cases a2 <;> rfl
  vcompCell_cid α := by
    rcases α with ⟨⟨a1, a2⟩, ha⟩
    apply Subtype.ext
    cases a1 <;> cases a2 <;> rfl
  vcompCell_assoc γ β α := by
    rcases α with ⟨⟨a1, a2⟩, ha⟩
    rcases β with ⟨⟨b1, b2⟩, hb⟩
    rcases γ with ⟨⟨c1, c2⟩, hc⟩
    apply Subtype.ext
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  hunitCell f := ⟨(f, f), by cases f <;> rfl⟩
  srcV_hunitCell _ := rfl
  tgtV_hunitCell _ := rfl
  hunitCell_vid _ := rfl
  hunitCell_vcomp g f := by
    apply Subtype.ext
    cases g <;> cases f <;> rfl
  hcompCell {A B C A' B' C' M M' N N'} α β h := ⟨(α.1.1, β.1.2), by
    rcases α with ⟨⟨a1, a2⟩, ha⟩
    rcases β with ⟨⟨b1, b2⟩, hb⟩
    dsimp at h
    subst h
    cases M <;> cases M' <;> cases N <;> cases N' <;>
      cases a1 <;> cases a2 <;> cases b2 <;>
      first | rfl | contradiction⟩
  srcV_hcompCell _ _ _ := rfl
  tgtV_hcompCell _ _ _ := rfl
  hcompCell_cid _ _ _ := rfl
  interchange α₂ α₁ β₂ β₁ h₂ h₁ h₁₂ := by
    apply Subtype.ext
    rfl

/-- Concrete framed bicategory `BoolCellDC` (1 object, trivial arrows, 2-cells = `Bool` under xor)
used to witness that non-faithful double functors do not uniquely recover the BCC in `E_1`. -/
def BoolCellDC : DoubleCat.{0} where
  Obj := PUnit
  VHom _ _ := PUnit
  vid _ := PUnit.unit
  vcomp _ _ := PUnit.unit
  vid_vcomp _ := rfl
  vcomp_vid _ := rfl
  vcomp_assoc _ _ _ := rfl
  HHom _ _ := PUnit
  hunit _ := PUnit.unit
  hcomp _ _ := PUnit.unit
  Cell _ _ := Bool
  srcV _ := PUnit.unit
  tgtV _ := PUnit.unit
  cid _ := false
  srcV_cid _ := rfl
  tgtV_cid _ := rfl
  vcompCell b a := xor b a
  srcV_vcompCell _ _ := rfl
  tgtV_vcompCell _ _ := rfl
  cid_vcompCell a := by cases a <;> rfl
  vcompCell_cid a := by cases a <;> rfl
  vcompCell_assoc c b a := by cases c <;> cases b <;> cases a <;> rfl
  hunitCell _ := false
  srcV_hunitCell _ := rfl
  tgtV_hunitCell _ := rfl
  hunitCell_vid _ := rfl
  hunitCell_vcomp _ _ := rfl
  hcompCell a b _ := xor a b
  srcV_hcompCell _ _ _ := rfl
  tgtV_hcompCell _ _ _ := rfl
  hcompCell_cid _ _ _ := rfl
  interchange a₂ a₁ b₂ b₁ _ _ _ := by
    cases a₂ <;> cases a₁ <;> cases b₂ <;> cases b₁ <;> rfl

/-- The terminal double category `TermDC`. -/
def TermDC : DoubleCat.{0} where
  Obj := PUnit
  VHom _ _ := PUnit
  vid _ := PUnit.unit
  vcomp _ _ := PUnit.unit
  vid_vcomp _ := rfl
  vcomp_vid _ := rfl
  vcomp_assoc _ _ _ := rfl
  HHom _ _ := PUnit
  hunit _ := PUnit.unit
  hcomp _ _ := PUnit.unit
  Cell _ _ := PUnit
  srcV _ := PUnit.unit
  tgtV _ := PUnit.unit
  cid _ := PUnit.unit
  srcV_cid _ := rfl
  tgtV_cid _ := rfl
  vcompCell _ _ := PUnit.unit
  srcV_vcompCell _ _ := rfl
  tgtV_vcompCell _ _ := rfl
  cid_vcompCell _ := rfl
  vcompCell_cid _ := rfl
  vcompCell_assoc _ _ _ := rfl
  hunitCell _ := PUnit.unit
  srcV_hunitCell _ := rfl
  tgtV_hunitCell _ := rfl
  hunitCell_vid _ := rfl
  hunitCell_vcomp _ _ := rfl
  hcompCell _ _ _ := PUnit.unit
  srcV_hcompCell _ _ _ := rfl
  tgtV_hcompCell _ _ _ := rfl
  hcompCell_cid _ _ _ := rfl
  interchange _ _ _ _ _ _ _ := rfl

/-- The unique strict double functor `BoolCellDC → TermDC`. -/
def boolCellToTerm : StrictDoubleFunctor BoolCellDC TermDC where
  obj _ := PUnit.unit
  vmap _ := PUnit.unit
  vmap_vid _ := rfl
  vmap_vcomp _ _ := rfl
  hmap _ := PUnit.unit
  hmap_hunit _ := rfl
  hmap_hcomp _ _ := rfl
  cmap _ := PUnit.unit
  srcV_cmap _ := rfl
  tgtV_cmap _ := rfl
  cmap_cid _ := rfl
  cmap_vcompCell _ _ := rfl
  cmap_hunitCell _ := rfl
  cmap_hcompCell _ _ _ _ := rfl

/--
Main theorem for MO-500118 (Beck-Chevalley Cell for framed bicategories):

1. In any framed bicategory `E`, the Beck-Chevalley cell `beckChevalleyCell E sq` of a
   commuting vertical square `sq` is globular and is the unique globular 2-cell
   factoring `bcBoundaryCell E sq` through the cartesian cell `bcCounitCell E sq`.
2. For any strict double functor `F : E → B`, `F.cmap (beckChevalleyCell E sq)` is a
   globular 2-cell in `B` satisfying the pushed-forward factorization equation in `B_1`
   whose vertical boundaries project to `B.vcomp (F.vmap sq.f) (F.vmap sq.p) =
   B.vcomp (F.vmap sq.g) (F.vmap sq.q)`.
3. If `F` is locally faithful on globular 2-cells, then `beckChevalleyCell E sq` is
   uniquely recovered in `E_1` from its image in `B_1`.
4. If `B` is also framed and `F` strictly preserves the framing, then `F.cmap` sends
   `beckChevalleyCell E sq` strictly to `beckChevalleyCell B (mapSquare F sq)`.
5. If `F : E → B` is a globular cell fibration between framed bicategories preserving
   the framing, then for any commuting vertical square `sq` in `E`:
   (a) `beckChevalleyCell B (mapSquare F sq)` admits an `F_1`-cartesian lift `(M, α)`
       in `E`;
   (b) there is a unique vertical globular fiber comparison cell `κ` with
       `E.vcompCell α κ = beckChevalleyCell E sq`;
   (c) `beckChevalleyCell E sq` is itself `F_1`-cartesian iff `κ` is a globular
       isomorphism (in particular, whenever `beckChevalleyCell E sq` is a globular
       isomorphism, it is automatically `F_1`-cartesian).
6. Concrete non-degenerate positive witness: `Z2SquareDC` extends to a framed bicategory
   containing a non-trivial vertical pullback square (`sq.p ≠ sq.q`) whose
   Beck-Chevalley cell is a globular isomorphism.
7. Concrete non-degenerate negative witness: `BoolCellDC` extends to a framed bicategory
   for which `boolCellToTerm : BoolCellDC → TermDC` is a globular cell fibration, yet
   there exists a globular cell distinct from `beckChevalleyCell` with the exact same
   image in `TermDC` (showing local faithfulness is necessary for unique recovery in `E_1`).
-/
theorem main :
    -- (1) Universal characterization of Beck-Chevalley cell in any framed bicategory
    (∀ (E : FramedBicategory.{u}) (sq : VerticalSquare E.toDoubleCat),
      IsGlobular (beckChevalleyCell E sq) ∧
      E.vcompCell (bcCounitCell E sq) (beckChevalleyCell E sq) = bcBoundaryCell E sq ∧
      ∀ (α : E.Cell (E.hcomp (E.conjoint sq.q).obj (E.companion sq.p).obj)
                    (E.hcomp (E.companion sq.g).obj (E.conjoint sq.f).obj)),
        IsGlobular α →
        E.vcompCell (bcCounitCell E sq) α = bcBoundaryCell E sq →
        α = beckChevalleyCell E sq) ∧
    -- (2) Pushed-forward diagram in B_1 via F_1 projecting to F_0 square
    (∀ (E : FramedBicategory.{u}) (B : DoubleCat.{u})
      (F : StrictDoubleFunctor E.toDoubleCat B) (sq : VerticalSquare E.toDoubleCat),
      IsGlobular (F.cmap (beckChevalleyCell E sq)) ∧
      B.vcompCell (F.cmap (bcCounitCell E sq)) (F.cmap (beckChevalleyCell E sq)) =
        F.cmap (bcBoundaryCell E sq) ∧
      B.vcomp (F.vmap sq.f) (F.vmap sq.p) = B.vcomp (F.vmap sq.g) (F.vmap sq.q)) ∧
    -- (3) Unique recovery in E_1 when F is locally faithful on globular 2-cells
    (∀ (E : FramedBicategory.{u}) (B : DoubleCat.{u})
      (F : StrictDoubleFunctor E.toDoubleCat B) (sq : VerticalSquare E.toDoubleCat),
      IsGlobularFaithful F →
      ∀ (α : E.Cell (E.hcomp (E.conjoint sq.q).obj (E.companion sq.p).obj)
                    (E.hcomp (E.companion sq.g).obj (E.conjoint sq.f).obj)),
        IsGlobular α →
        F.cmap α = F.cmap (beckChevalleyCell E sq) →
        α = beckChevalleyCell E sq) ∧
    -- (4) Strict preservation of Beck-Chevalley cell under framing-preserving strict double functor
    (∀ (E B : FramedBicategory.{u})
      (F : StrictDoubleFunctor E.toDoubleCat B.toDoubleCat)
      (hF : PreservesFraming F) (sq : VerticalSquare E.toDoubleCat),
      castCell B.toDoubleCat
        ((F.hmap_hcomp _ _).trans (by rw [hF.conj_obj, hF.comp_obj]; rfl))
        ((F.hmap_hcomp _ _).trans (by rw [hF.comp_obj, hF.conj_obj]; rfl))
        (F.cmap (beckChevalleyCell E sq)) =
        beckChevalleyCell B (mapSquare F sq)) ∧
    -- (5) Lifting a Beck-Chevalley cell along a globular cell fibration F : E → B
    (∀ (E B : FramedBicategory.{u})
      (F : StrictDoubleFunctor E.toDoubleCat B.toDoubleCat)
      (hF : PreservesFraming F) (hFib : IsGlobularCellFibration F)
      (sq : VerticalSquare E.toDoubleCat),
      ∃ (M : E.HHom sq.B sq.A)
        (hM : F.hmap M = B.hcomp (B.conjoint (F.vmap sq.q)).obj (B.companion (F.vmap sq.p)).obj)
        (α : E.Cell M (E.hcomp (E.companion sq.g).obj (E.conjoint sq.f).obj)),
        IsGlobularFibrationCartesian F α ∧
        castCell B.toDoubleCat hM
          ((F.hmap_hcomp _ _).trans (by rw [hF.comp_obj, hF.conj_obj]; rfl))
          (F.cmap α) = beckChevalleyCell B (mapSquare F sq) ∧
        (∃! (κ : E.Cell (E.hcomp (E.conjoint sq.q).obj (E.companion sq.p).obj) M),
          IsGlobular κ ∧
          castCell B.toDoubleCat
            ((F.hmap_hcomp _ _).trans (by rw [hF.conj_obj, hF.comp_obj]))
            hM (F.cmap κ) =
            B.cid (B.hcomp (B.conjoint (F.vmap sq.q)).obj (B.companion (F.vmap sq.p)).obj) ∧
          E.vcompCell α κ = beckChevalleyCell E sq) ∧
        (∀ (κ : E.Cell (E.hcomp (E.conjoint sq.q).obj (E.companion sq.p).obj) M),
          IsGlobular κ →
          castCell B.toDoubleCat
            ((F.hmap_hcomp _ _).trans (by rw [hF.conj_obj, hF.comp_obj]))
            hM (F.cmap κ) =
            B.cid (B.hcomp (B.conjoint (F.vmap sq.q)).obj (B.companion (F.vmap sq.p)).obj) →
          E.vcompCell α κ = beckChevalleyCell E sq →
          (IsGlobularFibrationCartesian F (beckChevalleyCell E sq) ↔ IsGlobularIso κ)) ∧
        (IsGlobularIso (beckChevalleyCell E sq) →
          IsGlobularFibrationCartesian F (beckChevalleyCell E sq))) ∧
    -- (6) Concrete non-degenerate positive witness: Z2SquareDC
    (∃ (hcomp : ∀ {A B : Z2SquareDC.Obj} (f : Z2SquareDC.VHom A B), Companion Z2SquareDC f)
       (hconj : ∀ {A B : Z2SquareDC.Obj} (f : Z2SquareDC.VHom A B), Conjoint Z2SquareDC f)
       (hcart : ∀ {A B C A' B' C' : Z2SquareDC.Obj}
         {M : Z2SquareDC.HHom A B} {M' : Z2SquareDC.HHom A' B'}
         {N : Z2SquareDC.HHom B C} {N' : Z2SquareDC.HHom B' C'}
         (α : Z2SquareDC.Cell M M') (β : Z2SquareDC.Cell N N')
         (h : Z2SquareDC.tgtV α = Z2SquareDC.srcV β),
         IsCartesianCell Z2SquareDC α →
         IsCartesianCell Z2SquareDC β →
         IsCartesianCell Z2SquareDC (Z2SquareDC.hcompCell α β h)),
      let Z2FB : FramedBicategory.{0} := ⟨Z2SquareDC, hcomp, hconj, hcart⟩
      ∃ (sq : VerticalSquare Z2SquareDC),
        IsPullbackSquare Z2SquareDC sq ∧
        sq.p ≠ sq.q ∧
        IsGlobularIso (beckChevalleyCell Z2FB sq)) ∧
    -- (7) Concrete non-degenerate negative witness: BoolCellDC → TermDC
    (∃ (hcomp : ∀ {A B : BoolCellDC.Obj} (f : BoolCellDC.VHom A B), Companion BoolCellDC f)
       (hconj : ∀ {A B : BoolCellDC.Obj} (f : BoolCellDC.VHom A B), Conjoint BoolCellDC f)
       (hcart : ∀ {A B C A' B' C' : BoolCellDC.Obj}
         {M : BoolCellDC.HHom A B} {M' : BoolCellDC.HHom A' B'}
         {N : BoolCellDC.HHom B C} {N' : BoolCellDC.HHom B' C'}
         (α : BoolCellDC.Cell M M') (β : BoolCellDC.Cell N N')
         (h : BoolCellDC.tgtV α = BoolCellDC.srcV β),
         IsCartesianCell BoolCellDC α →
         IsCartesianCell BoolCellDC β →
         IsCartesianCell BoolCellDC (BoolCellDC.hcompCell α β h)),
      let BCFB : FramedBicategory.{0} := ⟨BoolCellDC, hcomp, hconj, hcart⟩
      IsGlobularCellFibration boolCellToTerm ∧
      ∃ (sq : VerticalSquare BoolCellDC)
        (α : BoolCellDC.Cell (BoolCellDC.hcomp (hconj sq.q).obj (hcomp sq.p).obj)
                             (BoolCellDC.hcomp (hcomp sq.g).obj (hconj sq.f).obj)),
        IsGlobular α ∧
        α ≠ beckChevalleyCell BCFB sq ∧
        boolCellToTerm.cmap α = boolCellToTerm.cmap (beckChevalleyCell BCFB sq)) := by
  sorry

end OMA.S_mo_500118
