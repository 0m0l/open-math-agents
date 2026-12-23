import Mathlib.Logic.Equiv.Defs

/-!
# Problem mo-382935: CCCs, computational calculi and point-surjectivity

Formalization of the categorical theory of (weak) point-surjective morphisms
`φ : U → U^U` in a Cartesian Closed Category (CCC), the combinators and fixed-point
properties derivable from point-surjectivity alone, the strengthening to a full
combinatory algebra (`K` and `S`) under a retraction `U^U ◁ U`, and explicit
non-degenerate witnesses separating point-surjectivity from retractions and from
non-existence in `Set`.
-/

namespace OMA.S_mo_382935

/-! ### Section 1: Cartesian Closed Categories -/

/-- A Cartesian Closed Category (CCC) with explicit terminal object, binary products,
and exponential objects. -/
structure CCC where
  Obj : Type 1
  Hom : Obj → Obj → Type 0
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  -- Terminal object
  term : Obj
  toTerm : (X : Obj) → Hom X term
  toTerm_uniq : ∀ {X : Obj} (f : Hom X term), f = toTerm X
  -- Binary products
  prod : Obj → Obj → Obj
  fst : {X Y : Obj} → Hom (prod X Y) X
  snd : {X Y : Obj} → Hom (prod X Y) Y
  pair : {Z X Y : Obj} → Hom Z X → Hom Z Y → Hom Z (prod X Y)
  fst_pair : ∀ {Z X Y : Obj} (f : Hom Z X) (g : Hom Z Y), comp fst (pair f g) = f
  snd_pair : ∀ {Z X Y : Obj} (f : Hom Z X) (g : Hom Z Y), comp snd (pair f g) = g
  pair_eta : ∀ {Z X Y : Obj} (h : Hom Z (prod X Y)), pair (comp fst h) (comp snd h) = h
  -- Exponentials
  exp : Obj → Obj → Obj
  eval : (X Y : Obj) → Hom (prod (exp X Y) X) Y
  curry : {Z X Y : Obj} → Hom (prod Z X) Y → Hom Z (exp X Y)
  eval_curry : ∀ {Z X Y : Obj} (f : Hom (prod Z X) Y),
    comp (eval X Y) (pair (comp (curry f) fst) snd) = f
  curry_uniq : ∀ {Z X Y : Obj} (f : Hom (prod Z X) Y) (g : Hom Z (exp X Y)),
    comp (eval X Y) (pair (comp g fst) snd) = f → g = curry f

/-- Global points `1 → U` of an object `U` in a CCC. -/
abbrev CCC.Pt (C : CCC) (U : C.Obj) : Type 0 := C.Hom C.term U

/-- A morphism `φ : A → B` is (weakly) point-surjective if every global point
`p : 1 → B` factors through `φ` via some global point `u : 1 → A`. -/
def PointSurjective (C : CCC) {A B : C.Obj} (φ : C.Hom A B) : Prop :=
  ∀ p : C.Pt B, ∃ u : C.Pt A, C.comp φ u = p

/-- A morphism `φ : A → B` has a section (exhibiting `B` as a retract of `A`)
if there exists `r : B → A` with `φ ∘ r = id_B`. -/
def HasSection (C : CCC) {A B : C.Obj} (φ : C.Hom A B) : Prop :=
  ∃ r : C.Hom B A, C.comp φ r = C.id B

/-- Standard applicative operation on global points `Pt U` induced by `φ : U → U^U`:
`u · v = eval_{U,U} ∘ ⟨φ ∘ u, v⟩`. -/
def app (C : CCC) {U : C.Obj} (φ : C.Hom U (C.exp U U)) (u v : C.Pt U) : C.Pt U :=
  C.comp (C.eval U U) (C.pair (C.comp φ u) v)

/-- A global point `c : 1 → U` represents an endomorphism `f : U → U` with respect to
`φ : U → U^U` if `c · x = f ∘ x` for every global point `x : 1 → U`. -/
def Represents (C : CCC) {U : C.Obj} (φ : C.Hom U (C.exp U U))
    (c : C.Pt U) (f : C.Hom U U) : Prop :=
  ∀ x : C.Pt U, app C φ c x = C.comp f x

/-- The induced applicative structure `(Pt U, app C φ)` is a combinatory algebra
if it admits both `K` (`K x y = x`) and `S` (`S x y z = (x z)(y z)`). -/
def IsCombinatoryAlgebra (C : CCC) {U : C.Obj} (φ : C.Hom U (C.exp U U)) : Prop :=
  (∃ K : C.Pt U, ∀ x y : C.Pt U, app C φ (app C φ K x) y = x) ∧
  (∃ S : C.Pt U, ∀ x y z : C.Pt U,
    app C φ (app C φ (app C φ S x) y) z = app C φ (app C φ x z) (app C φ y z))

/-! ### Section 2: Concrete CCC 1 — `SetCCC` (types and functions) -/

/-- The Cartesian Closed Category of `Type 0` and ordinary functions. -/
def SetCCC : CCC where
  Obj := Type 0
  Hom X Y := X → Y
  id _ x := x
  comp g f x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  term := PUnit
  toTerm _ _ := PUnit.unit
  toTerm_uniq _ := funext fun _ => rfl
  prod X Y := X × Y
  fst p := p.1
  snd p := p.2
  pair f g z := (f z, g z)
  fst_pair _ _ := rfl
  snd_pair _ _ := rfl
  pair_eta _ := funext fun _ => rfl
  exp X Y := X → Y
  eval _ _ p := p.1 p.2
  curry f z x := f (z, x)
  eval_curry _ := funext fun ⟨_, _⟩ => rfl
  curry_uniq _ _ h := funext fun z => funext fun x => congrFun h (z, x)

/-! ### Section 3: Concrete CCC 2 — `EquivScottCCC` (involution preorders & equivariant Scott-continuous maps) -/

/-- A preorder equipped with an order-preserving involution (`ℤ/2`-action). -/
structure EquivPreord where
  Carrier : Type 0
  le : Carrier → Carrier → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ x y z, le x y → le y z → le x z
  act : Carrier → Carrier
  act_inv : ∀ x, act (act x) = x
  act_mono : ∀ x y, le x y → le (act x) (act y)

/-- Upward-closed subsets of an `EquivPreord`. -/
structure UpSet (X : EquivPreord) where
  mem : X.Carrier → Prop
  up : ∀ x y, X.le x y → mem x → mem y


/-- The `ℤ/2`-action on upward-closed subsets. -/
def actUp (X : EquivPreord) (S : UpSet X) : UpSet X where
  mem x := S.mem (X.act x)
  up x y hxy hx := S.up (X.act x) (X.act y) (X.act_mono x y hxy) hx

/-- Upward closure of a finite list of elements in `X`. -/
def upClose (X : EquivPreord) (l : List X.Carrier) : UpSet X where
  mem x := ∃ a ∈ l, X.le a x
  up x y hxy := fun ⟨a, ha, hax⟩ => ⟨a, ha, X.le_trans a x y hax hxy⟩

/-- Equivariant Scott-continuous maps `UpSet X → UpSet Y`. -/
structure EquivScottHom (X Y : EquivPreord) where
  fn : UpSet X → UpSet Y
  scott : ∀ (S : UpSet X) (y : Y.Carrier),
    (fn S).mem y ↔ ∃ l : List X.Carrier, (∀ x ∈ l, S.mem x) ∧ (fn (upClose X l)).mem y
  equiv : ∀ (S : UpSet X) (y : Y.Carrier),
    (fn (actUp X S)).mem y ↔ (fn S).mem (Y.act y)

/-- Terminal `EquivPreord` (empty carrier). -/
def eqTerm : EquivPreord where
  Carrier := Empty
  le e _ := Empty.elim e
  le_refl e := Empty.elim e
  le_trans e _ _ := Empty.elim e
  act e := Empty.elim e
  act_inv e := Empty.elim e
  act_mono e _ := Empty.elim e

/-- Binary product `EquivPreord` (disjoint union of carriers). -/
def eqProd (X Y : EquivPreord) : EquivPreord where
  Carrier := Sum X.Carrier Y.Carrier
  le a b := match a, b with
    | Sum.inl x₁, Sum.inl x₂ => X.le x₁ x₂
    | Sum.inr y₁, Sum.inr y₂ => Y.le y₁ y₂
    | _, _ => False
  le_refl a := by cases a with | inl x => exact X.le_refl x | inr y => exact Y.le_refl y
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp_all only
    · exact X.le_trans _ _ _ hab hbc
    · exact Y.le_trans _ _ _ hab hbc
  act a := match a with
    | Sum.inl x => Sum.inl (X.act x)
    | Sum.inr y => Sum.inr (Y.act y)
  act_inv a := by cases a <;> simp [X.act_inv, Y.act_inv]
  act_mono a b hab := by
    cases a <;> cases b <;> simp_all only
    · exact X.act_mono _ _ hab
    · exact Y.act_mono _ _ hab

/-- Exponential `EquivPreord` (`List X.Carrier × Y.Carrier` with finite-set inclusion order). -/
def eqExp (X Y : EquivPreord) : EquivPreord where
  Carrier := List X.Carrier × Y.Carrier
  le p q := (∀ a ∈ p.1, ∃ b ∈ q.1, X.le b a) ∧ Y.le p.2 q.2
  le_refl p := ⟨fun a ha => ⟨a, ha, X.le_refl a⟩, Y.le_refl p.2⟩
  le_trans p q r hpq hqr :=
    ⟨fun a ha => by
      rcases hpq.1 a ha with ⟨b, hb, hba⟩
      rcases hqr.1 b hb with ⟨c, hc, hcb⟩
      exact ⟨c, hc, X.le_trans c b a hcb hba⟩,
     Y.le_trans p.2 q.2 r.2 hpq.2 hqr.2⟩
  act p := (p.1.map X.act, Y.act p.2)
  act_inv p := by
    rcases p with ⟨l, y⟩
    simp only [List.map_map, Prod.mk.injEq]
    refine ⟨?_, Y.act_inv y⟩
    have h : X.act ∘ X.act = id := funext X.act_inv
    rw [h, List.map_id]
  act_mono p q hpq := by
    refine ⟨fun a ha => ?_, Y.act_mono p.2 q.2 hpq.2⟩
    rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
    rcases hpq.1 a₀ ha₀ with ⟨b₀, hb₀, hba⟩
    exact ⟨X.act b₀, List.mem_map.mpr ⟨b₀, hb₀, rfl⟩, X.act_mono b₀ a₀ hba⟩

/-- Pairing two `UpSet`s into `UpSet (eqProd X Y)`. -/
def sumUp {X Y : EquivPreord} (Sx : UpSet X) (Sy : UpSet Y) : UpSet (eqProd X Y) where
  mem a := match a with | Sum.inl x => Sx.mem x | Sum.inr y => Sy.mem y
  up a b hab ha := by
    cases a <;> cases b <;> simp_all only [eqProd]
    · exact Sx.up _ _ hab ha
    · exact Sy.up _ _ hab ha

/-- Left projection of `UpSet (eqProd X Y)`. -/
def fstUp {X Y : EquivPreord} (S : UpSet (eqProd X Y)) : UpSet X where
  mem x := S.mem (Sum.inl x)
  up x₁ x₂ hx h := S.up (Sum.inl x₁) (Sum.inl x₂) hx h

/-- Right projection of `UpSet (eqProd X Y)`. -/
def sndUp {X Y : EquivPreord} (S : UpSet (eqProd X Y)) : UpSet Y where
  mem y := S.mem (Sum.inr y)
  up y₁ y₂ hy h := S.up (Sum.inr y₁) (Sum.inr y₂) hy h

private def eqHomId (X : EquivPreord) : EquivScottHom X X where
  fn S := S
  scott S x :=
    ⟨fun hx => ⟨[x], fun a ha => by rcases List.mem_singleton.mp ha with rfl; exact hx,
      ⟨x, List.mem_singleton.mpr rfl, X.le_refl x⟩⟩,
     fun ⟨l, hl, a, ha, hax⟩ => S.up a x hax (hl a ha)⟩
  equiv _ _ := Iff.rfl

private def eqHomComp {X Y Z : EquivPreord}
    (g : EquivScottHom Y Z) (f : EquivScottHom X Y) : EquivScottHom X Z where
  fn S := g.fn (f.fn S)
  scott S z := by
    have mono : ∀ {A B : EquivPreord} (h : EquivScottHom A B) {U V : UpSet A},
        (∀ x, U.mem x → V.mem x) → ∀ y, (h.fn U).mem y → (h.fn V).mem y := by
      intro A B h U V hUV y hy
      rcases (h.scott U y).mp hy with ⟨l, hl, hfl⟩
      exact (h.scott V y).mpr ⟨l, fun x hx => hUV x (hl x hx), hfl⟩
    have collect : ∀ ly : List Y.Carrier, (∀ y ∈ ly, (f.fn S).mem y) →
        ∃ lx : List X.Carrier, (∀ x ∈ lx, S.mem x) ∧
          ∀ y ∈ ly, (f.fn (upClose X lx)).mem y := by
      intro ly
      induction ly with
      | nil =>
        intro _
        exact ⟨[], fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
      | cons y ys ih =>
        intro hall
        rcases (f.scott S y).mp (hall y (List.mem_cons_self ..)) with ⟨lx₁, hlx₁, hfy⟩
        rcases ih (fun y' hy' => hall y' (List.mem_cons_of_mem y hy')) with ⟨lx₂, hlx₂, hfys⟩
        refine ⟨lx₁ ++ lx₂, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hlx₁ x h1
          · exact hlx₂ x h2
        · intro y' hy'
          rcases List.mem_cons.mp hy' with rfl | htail
          · exact mono f (fun x hx => by rcases hx with ⟨a, ha, hax⟩; exact ⟨a, List.mem_append_left lx₂ ha, hax⟩) _ hfy
          · exact mono f (fun x hx => by rcases hx with ⟨a, ha, hax⟩; exact ⟨a, List.mem_append_right lx₁ ha, hax⟩) _ (hfys y' htail)
    constructor
    · intro hz
      rcases (g.scott (f.fn S) z).mp hz with ⟨ly, hly, hgly⟩
      rcases collect ly hly with ⟨lx, hlx, hflx⟩
      exact ⟨lx, hlx, mono g (fun y hy => by rcases hy with ⟨a, ha, hay⟩; exact (f.fn (upClose X lx)).up a y hay (hflx a ha)) _ hgly⟩
    · rintro ⟨lx, hlx, hgz⟩
      exact mono g (fun y hy => mono f (fun x hx => by rcases hx with ⟨a, ha, hax⟩; exact S.up a x hax (hlx a ha)) y hy) _ hgz
  equiv S z := by
    have hact : f.fn (actUp X S) = actUp Y (f.fn S) := by
      cases h1 : f.fn (actUp X S)
      cases h2 : actUp Y (f.fn S)
      congr
      exact funext fun y => propext (by
        have he := f.equiv S y
        rw [h1] at he
        have h2' : (actUp Y (f.fn S)).mem y = _ := congrArg (fun u => u.mem y) h2
        exact he.trans (Eq.to_iff h2'))
    rw [hact]
    exact g.equiv (f.fn S) z

private def eqHomToTerm (X : EquivPreord) : EquivScottHom X eqTerm where
  fn _ := ⟨fun e => Empty.elim e, fun e _ => Empty.elim e⟩
  scott _ e := Empty.elim e
  equiv _ e := Empty.elim e

private def eqHomFst {X Y : EquivPreord} : EquivScottHom (eqProd X Y) X where
  fn S := fstUp S
  scott S x :=
    ⟨fun hx => ⟨[Sum.inl x], fun a ha => by rcases List.mem_singleton.mp ha with rfl; exact hx,
      ⟨Sum.inl x, List.mem_singleton.mpr rfl, X.le_refl x⟩⟩,
     fun ⟨l, hl, a, ha, hax⟩ => by
      cases a with
      | inl x₀ => exact S.up (Sum.inl x₀) (Sum.inl x) hax (hl (Sum.inl x₀) ha)
      | inr _ => exact False.elim hax⟩
  equiv _ _ := Iff.rfl

private def eqHomSnd {X Y : EquivPreord} : EquivScottHom (eqProd X Y) Y where
  fn S := sndUp S
  scott S y :=
    ⟨fun hy => ⟨[Sum.inr y], fun a ha => by rcases List.mem_singleton.mp ha with rfl; exact hy,
      ⟨Sum.inr y, List.mem_singleton.mpr rfl, Y.le_refl y⟩⟩,
     fun ⟨l, hl, a, ha, hay⟩ => by
      cases a with
      | inl _ => exact False.elim hay
      | inr y₀ => exact S.up (Sum.inr y₀) (Sum.inr y) hay (hl (Sum.inr y₀) ha)⟩
  equiv _ _ := Iff.rfl

private def eqHomPair {Z X Y : EquivPreord}
    (f : EquivScottHom Z X) (g : EquivScottHom Z Y) : EquivScottHom Z (eqProd X Y) where
  fn S := sumUp (f.fn S) (g.fn S)
  scott S xy := by
    cases xy with
    | inl x => exact f.scott S x
    | inr y => exact g.scott S y
  equiv S xy := by
    cases xy with
    | inl x => exact f.equiv S x
    | inr y => exact g.equiv S y

private def eqHomEval (X Y : EquivPreord) : EquivScottHom (eqProd (eqExp X Y) X) Y where
  fn S :=
    { mem := fun y => ∃ l : List X.Carrier, (∀ x ∈ l, S.mem (Sum.inr x)) ∧ S.mem (Sum.inl (l, y))
      up := fun y₁ y₂ hy ⟨l, hl, hly⟩ =>
        ⟨l, hl, S.up (Sum.inl (l, y₁)) (Sum.inl (l, y₂)) ⟨fun a ha => ⟨a, ha, X.le_refl a⟩, hy⟩ hly⟩ }
  scott S y :=
    ⟨fun ⟨l, hl, hly⟩ =>
      ⟨Sum.inl (l, y) :: l.map Sum.inr,
       fun a ha => by
         rcases List.mem_cons.mp ha with rfl | htail
         · exact hly
         · rcases List.mem_map.mp htail with ⟨x, hx, rfl⟩; exact hl x hx,
       ⟨l, fun x hx => ⟨Sum.inr x, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, hx, rfl⟩), X.le_refl x⟩,
        ⟨Sum.inl (l, y), List.mem_cons_self .., ⟨fun a ha => ⟨a, ha, X.le_refl a⟩, Y.le_refl y⟩⟩⟩⟩,
     fun ⟨ls, hls, l, hl, hly⟩ =>
      ⟨l, fun x hx => by
            rcases hl x hx with ⟨a, ha, hax⟩
            exact S.up a (Sum.inr x) hax (hls a ha),
       by rcases hly with ⟨a, ha, haly⟩
          exact S.up a (Sum.inl (l, y)) haly (hls a ha)⟩⟩
  equiv S y := by
    constructor
    · rintro ⟨l, hl, hly⟩
      refine ⟨l.map X.act, ?_, hly⟩
      intro x hx
      rcases List.mem_map.mp hx with ⟨x₀, hx₀, rfl⟩
      exact hl x₀ hx₀
    · rintro ⟨l, hl, hly⟩
      refine ⟨l.map X.act, ?_, ?_⟩
      · intro x hx
        rcases List.mem_map.mp hx with ⟨x₀, hx₀, rfl⟩
        show S.mem (Sum.inr (X.act (X.act x₀)))
        rw [X.act_inv]; exact hl x₀ hx₀
      · show S.mem (Sum.inl ((l.map X.act).map X.act, Y.act y))
        have h : (l.map X.act).map X.act = l := by
          rw [List.map_map]; have h' : X.act ∘ X.act = id := funext X.act_inv; rw [h', List.map_id]
        rw [h]; exact hly

private def splitLeft {Z X : EquivPreord} : List (Sum Z.Carrier X.Carrier) → List Z.Carrier
  | [] => []
  | Sum.inl z :: rest => z :: splitLeft rest
  | Sum.inr _ :: rest => splitLeft rest

private def eqHomCurry {Z X Y : EquivPreord}
    (f : EquivScottHom (eqProd Z X) Y) : EquivScottHom Z (eqExp X Y) where
  fn Sz :=
    { mem := fun p => (f.fn (sumUp Sz (upClose X p.1))).mem p.2
      up := fun p q hpq hp => by
        have mono : ∀ {U V : UpSet (eqProd Z X)}, (∀ a, U.mem a → V.mem a) →
            ∀ y, (f.fn U).mem y → (f.fn V).mem y := by
          intro U V hUV y hy
          rcases (f.scott U y).mp hy with ⟨l, hl, hfl⟩
          exact (f.scott V y).mpr ⟨l, fun a ha => hUV a (hl a ha), hfl⟩
        exact (f.fn (sumUp Sz (upClose X q.1))).up p.2 q.2 hpq.2
          (mono (fun a ha => by
            cases a with
            | inl z => exact ha
            | inr x =>
              rcases ha with ⟨a₀, ha₀, hax⟩
              rcases hpq.1 a₀ ha₀ with ⟨b₀, hb₀, hba⟩
              exact ⟨b₀, hb₀, X.le_trans b₀ a₀ x hba hax⟩) _ hp) }
  scott Sz p := by
    have mono : ∀ {U V : UpSet (eqProd Z X)}, (∀ a, U.mem a → V.mem a) →
        ∀ y, (f.fn U).mem y → (f.fn V).mem y := by
      intro U V hUV y hy
      rcases (f.scott U y).mp hy with ⟨l, hl, hfl⟩
      exact (f.scott V y).mpr ⟨l, fun a ha => hUV a (hl a ha), hfl⟩
    have mem_splitLeft : ∀ (l : List (Sum Z.Carrier X.Carrier)) (z : Z.Carrier),
        z ∈ splitLeft l ↔ Sum.inl z ∈ l := by
      intro l z
      induction l with
      | nil => simp [splitLeft]
      | cons a rest ih =>
        cases a with
        | inl z₀ => simp [splitLeft, ih]
        | inr x₀ => simp [splitLeft, ih]
    constructor
    · intro hp
      rcases (f.scott (sumUp Sz (upClose X p.1)) p.2).mp hp with ⟨lzx, hlzx, hf⟩
      refine ⟨splitLeft lzx, fun z hz => hlzx (Sum.inl z) ((mem_splitLeft lzx z).mp hz), ?_⟩
      exact mono (fun a ha => by
        rcases ha with ⟨b, hb, hba⟩
        cases a <;> cases b <;> simp_all only [eqProd]
        · exact ⟨_, (mem_splitLeft lzx _).mpr hb, hba⟩
        · exact (upClose X p.1).up _ _ hba (hlzx (Sum.inr _) hb)) _ hf
    · rintro ⟨lz, hlz, hfp⟩
      exact mono (fun a ha => by
        cases a with
        | inl z => rcases ha with ⟨z₀, hz₀, hzz⟩; exact Sz.up z₀ z hzz (hlz z₀ hz₀)
        | inr x => exact ha) _ hfp
  equiv Sz p := by
    have hact : sumUp (actUp Z Sz) (upClose X p.1) =
        actUp (eqProd Z X) (sumUp Sz (upClose X (p.1.map X.act))) := by
      have upExt : ∀ {U V : UpSet (eqProd Z X)}, (∀ a, U.mem a ↔ V.mem a) → U = V := by
        intro U V h; cases U; cases V; congr; exact funext fun a => propext (h a)
      apply upExt; intro a
      cases a with
      | inl z => exact Iff.rfl
      | inr x =>
        constructor
        · rintro ⟨a₀, ha₀, hax⟩
          exact ⟨X.act a₀, List.mem_map.mpr ⟨a₀, ha₀, rfl⟩, X.act_mono a₀ x hax⟩
        · rintro ⟨b₀, hb₀, hbx⟩
          rcases List.mem_map.mp hb₀ with ⟨a₀, ha₀, rfl⟩
          have h := X.act_mono _ _ hbx
          rw [X.act_inv, X.act_inv] at h
          exact ⟨a₀, ha₀, h⟩
    show (f.fn (sumUp (actUp Z Sz) (upClose X p.1))).mem p.2 ↔
      (f.fn (sumUp Sz (upClose X (p.1.map X.act)))).mem (Y.act p.2)
    rw [hact]
    exact f.equiv (sumUp Sz (upClose X (p.1.map X.act))) p.2

private def splitRight {Z X : EquivPreord} : List (Sum Z.Carrier X.Carrier) → List X.Carrier
  | [] => []
  | Sum.inl _ :: rest => splitRight rest
  | Sum.inr x :: rest => x :: splitRight rest

/-- The Cartesian Closed Category of involution-equipped preorders and equivariant
Scott-continuous maps. -/
def EquivScottCCC : CCC where
  Obj := EquivPreord
  Hom := EquivScottHom
  id := eqHomId
  comp := eqHomComp
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  comp_assoc _ _ _ := rfl
  term := eqTerm
  toTerm := eqHomToTerm
  toTerm_uniq f := by
    cases f with
    | mk fn _ _ =>
      congr
      exact funext fun S => by
        cases h1 : fn S
        cases h2 : (eqHomToTerm _).fn S
        congr
        exact funext fun e => Empty.elim e
  prod := eqProd
  fst := eqHomFst
  snd := eqHomSnd
  pair := eqHomPair
  fst_pair f g := by
    have homExt : ∀ {A B : EquivPreord} {u v : EquivScottHom A B},
        (∀ S y, (u.fn S).mem y ↔ (v.fn S).mem y) → u = v := by
      intro A B u v h; cases u; cases v; congr
      exact funext fun S => by
        have upExt : ∀ {U V : UpSet B}, (∀ y, U.mem y ↔ V.mem y) → U = V := by
          intro U V hu; cases U; cases V; congr; exact funext fun y => propext (hu y)
        exact upExt (h S)
    exact homExt fun _ _ => Iff.rfl
  snd_pair f g := by
    have homExt : ∀ {A B : EquivPreord} {u v : EquivScottHom A B},
        (∀ S y, (u.fn S).mem y ↔ (v.fn S).mem y) → u = v := by
      intro A B u v h; cases u; cases v; congr
      exact funext fun S => by
        have upExt : ∀ {U V : UpSet B}, (∀ y, U.mem y ↔ V.mem y) → U = V := by
          intro U V hu; cases U; cases V; congr; exact funext fun y => propext (hu y)
        exact upExt (h S)
    exact homExt fun _ _ => Iff.rfl
  pair_eta h := by
    have homExt : ∀ {A B : EquivPreord} {u v : EquivScottHom A B},
        (∀ S y, (u.fn S).mem y ↔ (v.fn S).mem y) → u = v := by
      intro A B u v huv; cases u; cases v; congr
      exact funext fun S => by
        have upExt : ∀ {U V : UpSet B}, (∀ y, U.mem y ↔ V.mem y) → U = V := by
          intro U V hu; cases U; cases V; congr; exact funext fun y => propext (hu y)
        exact upExt (huv S)
    exact homExt fun _ a => by cases a <;> exact Iff.rfl
  exp := eqExp
  eval := eqHomEval
  curry := eqHomCurry
  eval_curry f := by
    have homExt : ∀ {A B : EquivPreord} {u v : EquivScottHom A B},
        (∀ S y, (u.fn S).mem y ↔ (v.fn S).mem y) → u = v := by
      intro A B u v h; cases u; cases v; congr
      exact funext fun S => by
        have upExt : ∀ {U V : UpSet B}, (∀ y, U.mem y ↔ V.mem y) → U = V := by
          intro U V hu; cases U; cases V; congr; exact funext fun y => propext (hu y)
        exact upExt (h S)
    refine homExt fun S y => ?_
    have mono : ∀ {U V : UpSet (eqProd _ _)}, (∀ a, U.mem a → V.mem a) →
        ∀ y', (f.fn U).mem y' → (f.fn V).mem y' := by
      intro U V hUV y' hy'
      rcases (f.scott U y').mp hy' with ⟨l, hl, hfl⟩
      exact (f.scott V y').mpr ⟨l, fun a ha => hUV a (hl a ha), hfl⟩
    have mem_splitRight : ∀ {A B : EquivPreord} (l : List (Sum A.Carrier B.Carrier)) (x : B.Carrier),
        x ∈ splitRight l ↔ Sum.inr x ∈ l := by
      intro A B l x
      induction l with
      | nil => simp [splitRight]
      | cons a rest ih =>
        cases a with
        | inl _ => simp [splitRight, ih]
        | inr _ => simp [splitRight, ih]
    constructor
    · rintro ⟨l, hl, hfl⟩
      exact mono (fun a ha => by
        cases a with
        | inl z => exact ha
        | inr x => rcases ha with ⟨a₀, ha₀, hax⟩; exact S.up (Sum.inr a₀) (Sum.inr x) hax (hl a₀ ha₀)) _ hfl
    · intro hy
      rcases (f.scott S y).mp hy with ⟨lzx, hlzx, hf⟩
      refine ⟨splitRight lzx, fun x hx => hlzx (Sum.inr x) ((mem_splitRight lzx x).mp hx), ?_⟩
      exact mono (fun a ha => by
        rcases ha with ⟨b, hb, hba⟩
        cases a <;> cases b <;> simp_all only [eqProd]
        · exact S.up (Sum.inl _) (Sum.inl _) hba (hlzx (Sum.inl _) hb)
        · exact ⟨_, (mem_splitRight lzx _).mpr hb, hba⟩) _ hf
  curry_uniq f g h := by
    have homExt : ∀ {A B : EquivPreord} {u v : EquivScottHom A B},
        (∀ S y, (u.fn S).mem y ↔ (v.fn S).mem y) → u = v := by
      intro A B u v huv; cases u; cases v; congr
      exact funext fun S => by
        have upExt : ∀ {U V : UpSet B}, (∀ y, U.mem y ↔ V.mem y) → U = V := by
          intro U V hu; cases U; cases V; congr; exact funext fun y => propext (hu y)
        exact upExt (huv S)
    refine homExt fun Sz ⟨l, y⟩ => ?_
    have hfg := congrArg (fun k => (k.fn (sumUp Sz (upClose _ l))).mem y) h
    have heq : (f.fn (sumUp Sz (upClose _ l))).mem y ↔
        ∃ l', (∀ x ∈ l', ∃ a ∈ l, _root_.OMA.S_mo_382935.EquivPreord.le _ a x) ∧ (g.fn Sz).mem (l', y) := by
      rw [← hfg]; exact Iff.rfl
    constructor
    · intro hgy
      exact heq.mpr ⟨l, fun x hx => ⟨x, hx, EquivPreord.le_refl _ x⟩, hgy⟩
    · intro hfy
      rcases heq.mp hfy with ⟨l', hl', hgl'⟩
      exact (g.fn Sz).up (l', y) (l, y) ⟨hl', EquivPreord.le_refl _ y⟩ hgl' 

/-- The reflexive object `ℕ` with discrete order and trivial `ℤ/2`-action in `EquivScottCCC`. -/
def uReflObj : EquivScottCCC.Obj where
  Carrier := Nat
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  act n := n
  act_inv _ := rfl
  act_mono _ _ h := h

/-- Free involution on `ℕ` swapping `2k ↔ 2k + 1`. -/
def flip01 (n : Nat) : Nat :=
  if n % 2 = 0 then n + 1 else n - 1

/-- The separation object `(ℕ, =, flip01)` in `EquivScottCCC`. -/
def uSepObj : EquivScottCCC.Obj where
  Carrier := Nat
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  act := flip01
  act_inv n := by unfold flip01; split <;> split <;> omega
  act_mono _ _ h := by rw [h]

/-! ### Section 4: Main Theorem Statement -/

/-- Main theorem for `mo-382935`:
- `(1a)` Universal endomorphism representability under point-surjectivity;
- `(1b)` Derivable combinators (`I`, `M`, `F`, constants, and composition) from point-surjectivity alone;
- `(1c)` Lawvere's Fixed Point Theorem and the First Fixed Point Theorem;
- `(1d)` Retraction `U^U ◁ U` implies point-surjectivity and full combinatory completeness (`K` and `S`);
- `(2a)` Non-trivial positive witness (`uReflObj` in `EquivScottCCC` admits a retraction `U^U ◁ U` with `≥ 2` points);
- `(2b)` Strict separation witness (`uSepObj` in `EquivScottCCC` has `≥ 2` points and a point-surjective `φ : U → U^U` with no section);
- `(2c)` Cantor/Lawvere non-existence witness (no `φ : Bool → Bool^Bool` in `SetCCC` is point-surjective). -/
theorem main :
    -- (1a) Universal representability of endomorphisms
    (∀ (C : CCC) (U : C.Obj) (φ : C.Hom U (C.exp U U)),
      PointSurjective C φ →
      ∀ f : C.Hom U U, ∃ c : C.Pt U, Represents C φ c f) ∧
    -- (1b) Combinators derivable from point-surjectivity alone (I, M, F, constants, composition)
    (∀ (C : CCC) (U : C.Obj) (φ : C.Hom U (C.exp U U)),
      PointSurjective C φ →
      (∃ I : C.Pt U, ∀ x : C.Pt U, app C φ I x = x) ∧
      (∃ M : C.Pt U, ∀ x : C.Pt U, app C φ M x = app C φ x x) ∧
      (∃ F : C.Pt U, ∀ x y : C.Pt U, app C φ (app C φ F x) y = y) ∧
      (∀ a : C.Pt U, ∃ c : C.Pt U, ∀ x : C.Pt U, app C φ c x = a) ∧
      (∀ a b : C.Pt U, ∃ c : C.Pt U, ∀ x : C.Pt U,
        app C φ c x = app C φ a (app C φ b x))) ∧
    -- (1c) Lawvere's Fixed Point Theorem & First Fixed Point Theorem
    (∀ (C : CCC) (U : C.Obj) (φ : C.Hom U (C.exp U U)),
      PointSurjective C φ →
      (∀ g : C.Hom U U, ∃ x : C.Pt U, C.comp g x = x) ∧
      (∀ a : C.Pt U, ∃ x : C.Pt U, app C φ a x = x)) ∧
    -- (1d) Retraction implies point-surjectivity and full combinatory completeness (K and S)
    (∀ (C : CCC) (U : C.Obj) (φ : C.Hom U (C.exp U U)),
      HasSection C φ →
      PointSurjective C φ ∧ IsCombinatoryAlgebra C φ) ∧
    -- (2a) Non-trivial positive witness: uReflObj in EquivScottCCC has ≥ 2 points and a retraction
    ((∃ u₀ u₁ : EquivScottCCC.Pt uReflObj, u₀ ≠ u₁) ∧
     (∃ φ : EquivScottCCC.Hom uReflObj (EquivScottCCC.exp uReflObj uReflObj),
        HasSection EquivScottCCC φ)) ∧
    -- (2b) Strict separation witness: uSepObj in EquivScottCCC has ≥ 2 points and a
    -- point-surjective φ : U → U^U with no section
    ((∃ u₀ u₁ : EquivScottCCC.Pt uSepObj, u₀ ≠ u₁) ∧
     (∃ φ : EquivScottCCC.Hom uSepObj (EquivScottCCC.exp uSepObj uSepObj),
        PointSurjective EquivScottCCC φ ∧ ¬ HasSection EquivScottCCC φ)) ∧
    -- (2c) Non-existence witness: no φ : Bool → Bool^Bool in SetCCC is point-surjective
    (∀ φ : SetCCC.Hom Bool (SetCCC.exp Bool Bool), ¬ PointSurjective SetCCC φ) := by
  sorry

end OMA.S_mo_382935
