import Mathlib.Logic.Basic

/-!
# MathOverflow 455462: Coequalizers and pullbacks in $\infty$-topoi

Given two cartesian squares over a parallel pair $A \rightrightarrows B$ in an
$\infty$-topos, with resulting coequalizers $\bar{C} \simeq \operatorname{colim}(\bar{A} \rightrightarrows \bar{B})$
and $C \simeq \operatorname{colim}(A \rightrightarrows B)$, is the induced cocone square
$\bar{B} \to \bar{C}$ over $B \to C$ cartesian?

The answer is **yes** in every $\infty$-topos (by descent / flattening for colimits,
and via left-exact localization reduction from presheaf $\infty$-topoi to spaces),
whereas it is **false** in a $1$-topos such as $\mathbf{Set}$.

We formalize this constructively with zero `Classical.choice`:
1. **Descent for homotopy coequalizers in $\mathbf{Grpd}$**: using concrete
   iso-comma homotopy pullbacks, Grothendieck discrete fibrations, and free-zigzag
   homotopy coequalizers, both lifted squares are homotopy cartesian and the induced
   homotopy coequalizer cocone square is homotopy cartesian.
2. **Presheaf descent and left-exact localization transfer**: pointwise descent for
   presheaves of groupoids over any small category, together with preservation of
   cartesian coequalizer cocone squares under any functor preserving pullbacks and
   coequalizers.
3. **Sharp contrast ($\mathbf{Grpd}$ vs. $\mathbf{Set}$)**: for the $\mathbb{Z}/2$-monodromy
   diagram ($\bar{f} = \mathrm{id}$, $\bar{g} = \mathrm{not}$ on $\mathrm{Bool}$ over
   $\mathrm{PUnit}$), the homotopy coequalizer square in $\mathbf{Grpd}$ (the double
   cover of $S^1$) is homotopy cartesian, whereas in the $1$-topos $\mathbf{Set}$ both
   input squares are pullbacks yet the $1$-categorical coequalizer square is not cartesian.
-/

namespace OMA.S_mo_455462

universe u v w

/-! ## Part 1: Groupoids, homotopy pullbacks, Grothendieck fibrations, and homotopy coequalizers -/

/-- A $1$-groupoid: a category in which every morphism has a two-sided inverse. -/
structure Grpd where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  inv : ∀ {X Y : Obj}, Hom X Y → Hom Y X
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  inv_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (inv f) f = id X
  comp_inv : ∀ {X Y : Obj} (f : Hom X Y), comp f (inv f) = id Y

/-- A functor between groupoids. -/
structure GrpdFunctor (G : Grpd.{u}) (H : Grpd.{v}) where
  obj : G.Obj → H.Obj
  map : ∀ {X Y : G.Obj}, G.Hom X Y → H.Hom (obj X) (obj Y)
  map_id : ∀ X : G.Obj, map (G.id X) = H.id (obj X)
  map_comp : ∀ {X Y Z : G.Obj} (g : G.Hom Y Z) (f : G.Hom X Y),
    map (G.comp g f) = H.comp (map g) (map f)

/-- Identity functor on a groupoid. -/
def GrpdFunctor.id (G : Grpd.{u}) : GrpdFunctor G G where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of groupoid functors. -/
def GrpdFunctor.comp {G : Grpd.{u}} {H : Grpd.{v}} {K : Grpd.{w}}
    (F₂ : GrpdFunctor H K) (F₁ : GrpdFunctor G H) : GrpdFunctor G K where
  obj := fun X => F₂.obj (F₁.obj X)
  map := fun f => F₂.map (F₁.map f)
  map_id := fun X => by rw [F₁.map_id, F₂.map_id]
  map_comp := fun g f => by rw [F₁.map_comp, F₂.map_comp]

/-- A natural isomorphism between two groupoid functors. -/
structure NatIso {G : Grpd.{u}} {H : Grpd.{v}} (F₁ F₂ : GrpdFunctor G H) where
  app : ∀ X : G.Obj, H.Hom (F₁.obj X) (F₂.obj X)
  naturality : ∀ {X Y : G.Obj} (f : G.Hom X Y),
    H.comp (app Y) (F₁.map f) = H.comp (F₂.map f) (app X)

/-- Reflexivity natural isomorphism. -/
def NatIso.refl {G : Grpd.{u}} {H : Grpd.{v}} (F : GrpdFunctor G H) : NatIso F F where
  app := fun X => H.id (F.obj X)
  naturality := fun f => by rw [H.id_comp, H.comp_id]

/-- An equivalence of groupoids witnessed by a quasi-inverse functor and natural isomorphisms. -/
structure GrpdEquiv (G : Grpd.{u}) (H : Grpd.{u}) where
  toFun : GrpdFunctor G H
  invFun : GrpdFunctor H G
  leftIso : NatIso (GrpdFunctor.comp invFun toFun) (GrpdFunctor.id G)
  rightIso : NatIso (GrpdFunctor.comp toFun invFun) (GrpdFunctor.id H)

/-- A functor is an equivalence of groupoids if it admits a quasi-inverse. -/
def IsGrpdEquiv {G H : Grpd.{u}} (F : GrpdFunctor G H) : Prop :=
  ∃ E : GrpdEquiv G H, E.toFun = F

/-- Objects of the homotopy pullback (iso-comma groupoid) $X \times^h_Z Y$. -/
structure HoPullbackObj {X Y Z : Grpd.{u}}
    (F : GrpdFunctor X Z) (G : GrpdFunctor Y Z) where
  fst : X.Obj
  snd : Y.Obj
  iso : Z.Hom (F.obj fst) (G.obj snd)

/-- Morphisms of the homotopy pullback $X \times^h_Z Y$. -/
structure HoPullbackHom {X Y Z : Grpd.{u}}
    {F : GrpdFunctor X Z} {G : GrpdFunctor Y Z}
    (a b : HoPullbackObj F G) where
  fst : X.Hom a.fst b.fst
  snd : Y.Hom a.snd b.snd
  comm : Z.comp (G.map snd) a.iso = Z.comp b.iso (F.map fst)

/-- The homotopy pullback (iso-comma groupoid) $X \times^h_Z Y$ in $\mathbf{Grpd}$. -/
def HoPullback {X Y Z : Grpd.{u}}
    (F : GrpdFunctor X Z) (G : GrpdFunctor Y Z) : Grpd.{u} :=
  have hmap_inv : ∀ {A B : Grpd.{u}} (K : GrpdFunctor A B) {a b : A.Obj} (u : A.Hom a b),
      K.map (A.inv u) = B.inv (K.map u) := by
    intro A B K a b u
    have h1 : B.comp (K.map (A.inv u)) (K.map u) = B.id (K.obj a) := by
      rw [← K.map_comp, A.inv_comp, K.map_id]
    have h2 := congrArg (fun t => B.comp t (B.inv (K.map u))) h1
    rw [B.comp_assoc, B.comp_inv, B.comp_id, B.id_comp] at h2
    exact h2
  { Obj := HoPullbackObj F G
    Hom := HoPullbackHom
    id := fun a =>
      { fst := X.id a.fst
        snd := Y.id a.snd
        comm := by rw [F.map_id, G.map_id, Z.id_comp, Z.comp_id] }
    comp := fun g f =>
      { fst := X.comp g.fst f.fst
        snd := Y.comp g.snd f.snd
        comm := by
          rw [G.map_comp, F.map_comp, Z.comp_assoc, f.comm, ← Z.comp_assoc,
              g.comm, Z.comp_assoc] }
    inv := fun f =>
      { fst := X.inv f.fst
        snd := Y.inv f.snd
        comm := by
          rw [hmap_inv G f.snd, hmap_inv F f.fst]
          have h1 := congrArg (fun t => Z.comp (Z.inv (G.map f.snd)) (Z.comp t (Z.inv (F.map f.fst)))) f.comm
          rw [Z.comp_assoc (G.map f.snd) _ (Z.inv (F.map f.fst)),
              ← Z.comp_assoc (Z.inv (G.map f.snd)) (G.map f.snd), Z.inv_comp, Z.id_comp,
              Z.comp_assoc _ (F.map f.fst), Z.comp_inv, Z.comp_id] at h1
          exact h1.symm }
    id_comp := fun f => by
      cases f
      congr 1
      · exact X.id_comp _
      · exact Y.id_comp _
    comp_id := fun f => by
      cases f
      congr 1
      · exact X.comp_id _
      · exact Y.comp_id _
    comp_assoc := fun h g f => by
      cases h; cases g; cases f
      congr 1
      · exact X.comp_assoc _ _ _
      · exact Y.comp_assoc _ _ _
    inv_comp := fun f => by
      cases f
      congr 1
      · exact X.inv_comp _
      · exact Y.inv_comp _
    comp_inv := fun f => by
      cases f
      congr 1
      · exact X.comp_inv _
      · exact Y.comp_inv _ }

/-- Comparison functor $W \to X \times^h_Z Y$ induced by a homotopy-commutative square. -/
def hoSquareCompare {W X Y Z : Grpd.{u}}
    (top : GrpdFunctor W Y) (left : GrpdFunctor W X)
    (bot : GrpdFunctor X Z) (right : GrpdFunctor Y Z)
    (fill : NatIso (GrpdFunctor.comp bot left) (GrpdFunctor.comp right top)) :
    GrpdFunctor W (HoPullback bot right) where
  obj := fun w => ⟨left.obj w, top.obj w, fill.app w⟩
  map := fun u => ⟨left.map u, top.map u, (fill.naturality u).symm⟩
  map_id := fun w => by
    congr 1
    · exact left.map_id w
    · exact top.map_id w
  map_comp := fun g f => by
    congr 1
    · exact left.map_comp g f
    · exact top.map_comp g f

/-- A homotopy-commutative square in $\mathbf{Grpd}$ is homotopy cartesian iff its
comparison functor to the iso-comma homotopy pullback is an equivalence of groupoids. -/
def IsHoCartesian {W X Y Z : Grpd.{u}}
    (top : GrpdFunctor W Y) (left : GrpdFunctor W X)
    (bot : GrpdFunctor X Z) (right : GrpdFunctor Y Z)
    (fill : NatIso (GrpdFunctor.comp bot left) (GrpdFunctor.comp right top)) : Prop :=
  IsGrpdEquiv (hoSquareCompare top left bot right fill)

/-- Constructive equivalence (bijection) of types. -/
structure TypeEquiv (α : Type u) (β : Type u) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x : α, invFun (toFun x) = x
  right_inv : ∀ y : β, toFun (invFun y) = y

/-- The core groupoid of types in `Type u` and constructive bijections. -/
def coreType : Grpd.{u + 1} where
  Obj := Type u
  Hom := fun α β => ULift.{u + 1, u} (TypeEquiv α β)
  id := fun α => ULift.up ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩
  comp := fun g f =>
    ULift.up
      { toFun := fun x => g.down.toFun (f.down.toFun x)
        invFun := fun z => f.down.invFun (g.down.invFun z)
        left_inv := fun x => by rw [g.down.left_inv, f.down.left_inv]
        right_inv := fun z => by rw [f.down.right_inv, g.down.right_inv] }
  inv := fun f => ULift.up ⟨f.down.invFun, f.down.toFun, f.down.right_inv, f.down.left_inv⟩
  id_comp := fun f => by cases f with | up f' => cases f'; rfl
  comp_id := fun f => by cases f with | up f' => cases f'; rfl
  comp_assoc := fun h g f => by
    cases h with | up h' => cases g with | up g' => cases f with | up f' =>
      cases h'; cases g'; cases f'; rfl
  inv_comp := fun f => by
    cases f with
    | up f' =>
      cases f' with
      | mk toF invF li ri =>
        apply congrArg ULift.up
        congr 1
        · funext x; exact li x
        · funext x; exact li x
  comp_inv := fun f => by
    cases f with
    | up f' =>
      cases f' with
      | mk toF invF li ri =>
        apply congrArg ULift.up
        congr 1
        · funext y; exact ri y
        · funext y; exact ri y

/-- Objects of the Grothendieck construction $\int_G P$ of a discrete fibration $P : G \to \mathrm{coreType}$. -/
abbrev GrothObj {G : Grpd.{u}} (P : GrpdFunctor G coreType.{u}) : Type u :=
  Sigma (fun b : G.Obj => P.obj b)

/-- Morphisms of $\int_G P$. -/
structure GrothHom {G : Grpd.{u}} {P : GrpdFunctor G coreType.{u}}
    (a b : GrothObj P) where
  base : G.Hom a.1 b.1
  eq : (P.map base).down.toFun a.2 = b.2

/-- The Grothendieck total groupoid $\int_G P$ of a discrete fibration $P : G \to \mathrm{coreType}$. -/
def Groth {G : Grpd.{u}} (P : GrpdFunctor G coreType.{u}) : Grpd.{u} :=
  have hmap_inv_toFun : ∀ {a b : G.Obj} (u : G.Hom a b) (y : P.obj b),
      (P.map (G.inv u)).down.toFun y = (P.map u).down.invFun y := by
    intro a b u y
    have h1 : coreType.comp (P.map (G.inv u)) (P.map u) = coreType.id (P.obj a) := by
      rw [← P.map_comp, G.inv_comp, P.map_id]
    have h2 := congrArg (fun e => e.down.toFun ((P.map u).down.invFun y)) h1
    change (P.map (G.inv u)).down.toFun ((P.map u).down.toFun ((P.map u).down.invFun y)) =
      (P.map u).down.invFun y at h2
    rw [(P.map u).down.right_inv] at h2
    exact h2
  { Obj := GrothObj P
    Hom := GrothHom
    id := fun a =>
      { base := G.id a.1
        eq := congrArg (fun e => e.down.toFun a.2) (P.map_id a.1) }
    comp := fun {a b c} g f =>
      { base := G.comp g.base f.base
        eq := by
          have hmc := congrArg (fun e => e.down.toFun a.2) (P.map_comp g.base f.base)
          change (P.map (G.comp g.base f.base)).down.toFun a.2 =
            (P.map g.base).down.toFun ((P.map f.base).down.toFun a.2) at hmc
          rw [hmc, f.eq, g.eq] }
    inv := fun f =>
      { base := G.inv f.base
        eq := by
          rw [hmap_inv_toFun, ← f.eq, (P.map f.base).down.left_inv] }
    id_comp := fun f => by
      cases f
      congr 1
      exact G.id_comp _
    comp_id := fun f => by
      cases f
      congr 1
      exact G.comp_id _
    comp_assoc := fun h g f => by
      cases h; cases g; cases f
      congr 1
      exact G.comp_assoc _ _ _
    inv_comp := fun f => by
      cases f
      congr 1
      exact G.inv_comp _
    comp_inv := fun f => by
      cases f
      congr 1
      exact G.comp_inv _ }

/-- Canonical projection functor $\int_G P \to G$. -/
def grothProj {G : Grpd.{u}} (P : GrpdFunctor G coreType.{u}) : GrpdFunctor (Groth P) G where
  obj := fun a => a.1
  map := fun u => u.base
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Functor $\int_A Q \to \int_B P$ lifted along $F : A \to B$ and a natural equivalence $\phi : Q \cong P \circ F$. -/
def grothLift {A B : Grpd.{u}} (F : GrpdFunctor A B)
    (Q : GrpdFunctor A coreType.{u}) (P : GrpdFunctor B coreType.{u})
    (φ : NatIso Q (GrpdFunctor.comp P F)) :
    GrpdFunctor (Groth Q) (Groth P) where
  obj := fun a => ⟨F.obj a.1, (φ.app a.1).down.toFun a.2⟩
  map := fun {a b} u =>
    { base := F.map u.base
      eq := by
        have hnat := congrArg (fun e => e.down.toFun a.2) (φ.naturality u.base)
        change (φ.app b.1).down.toFun ((Q.map u.base).down.toFun a.2) =
          (P.map (F.map u.base)).down.toFun ((φ.app a.1).down.toFun a.2) at hnat
        rw [← hnat, u.eq] }
  map_id := fun a => by
    congr 1
    exact F.map_id a.1
  map_comp := fun g f => by
    congr 1
    exact F.map_comp g.base f.base

/-- Raw zigzag paths generating the homotopy coequalizer $\operatorname{hocolim}(f, g : A \rightrightarrows B)$ in $\mathbf{Grpd}$. -/
inductive HoPath {A B : Grpd.{u}} (f g : GrpdFunctor A B) : B.Obj → B.Obj → Type u where
  | nil (b : B.Obj) : HoPath f g b b
  | hom {b₁ b₂ b₃ : B.Obj} (u : B.Hom b₁ b₂) (p : HoPath f g b₂ b₃) : HoPath f g b₁ b₃
  | fwd (a : A.Obj) {b₃ : B.Obj} (p : HoPath f g (g.obj a) b₃) : HoPath f g (f.obj a) b₃
  | bwd (a : A.Obj) {b₃ : B.Obj} (p : HoPath f g (f.obj a) b₃) : HoPath f g (g.obj a) b₃

/-- Concatenation of raw homotopy coequalizer paths. -/
def HoPath.append {A B : Grpd.{u}} {f g : GrpdFunctor A B} {b₁ b₂ b₃ : B.Obj} :
    HoPath f g b₁ b₂ → HoPath f g b₂ b₃ → HoPath f g b₁ b₃
  | HoPath.nil _, q => q
  | HoPath.hom u p, q => HoPath.hom u (p.append q)
  | HoPath.fwd a p, q => HoPath.fwd a (p.append q)
  | HoPath.bwd a p, q => HoPath.bwd a (p.append q)

/-- Reversal of raw homotopy coequalizer paths. -/
def HoPath.rev {A B : Grpd.{u}} {f g : GrpdFunctor A B} {b₁ b₂ : B.Obj} :
    HoPath f g b₁ b₂ → HoPath f g b₂ b₁
  | HoPath.nil b => HoPath.nil b
  | HoPath.hom u p => p.rev.append (HoPath.hom (B.inv u) (HoPath.nil _))
  | HoPath.fwd a p => p.rev.append (HoPath.bwd a (HoPath.nil _))
  | HoPath.bwd a p => p.rev.append (HoPath.fwd a (HoPath.nil _))

/-- Generating relations for morphisms of the homotopy coequalizer groupoid. -/
inductive HoPathRel {A B : Grpd.{u}} (f g : GrpdFunctor A B) :
    ∀ {b₁ b₂ : B.Obj}, HoPath f g b₁ b₂ → HoPath f g b₁ b₂ → Prop where
  | refl {b₁ b₂ : B.Obj} (p : HoPath f g b₁ b₂) : HoPathRel f g p p
  | symm {b₁ b₂ : B.Obj} {p q : HoPath f g b₁ b₂} :
      HoPathRel f g p q → HoPathRel f g q p
  | trans {b₁ b₂ : B.Obj} {p q r : HoPath f g b₁ b₂} :
      HoPathRel f g p q → HoPathRel f g q r → HoPathRel f g p r
  | hom_id {b₁ b₂ : B.Obj} (p : HoPath f g b₁ b₂) :
      HoPathRel f g (HoPath.hom (B.id b₁) p) p
  | hom_comp {b₁ b₂ b₃ b₄ : B.Obj} (u : B.Hom b₁ b₂) (v : B.Hom b₂ b₃) (p : HoPath f g b₃ b₄) :
      HoPathRel f g (HoPath.hom u (HoPath.hom v p)) (HoPath.hom (B.comp v u) p)
  | fwd_bwd (a : A.Obj) {b : B.Obj} (p : HoPath f g (f.obj a) b) :
      HoPathRel f g (HoPath.fwd a (HoPath.bwd a p)) p
  | bwd_fwd (a : A.Obj) {b : B.Obj} (p : HoPath f g (g.obj a) b) :
      HoPathRel f g (HoPath.bwd a (HoPath.fwd a p)) p
  | nat {a₁ a₂ : A.Obj} (u : A.Hom a₁ a₂) {b : B.Obj} (p : HoPath f g (g.obj a₂) b) :
      HoPathRel f g (HoPath.hom (f.map u) (HoPath.fwd a₂ p))
        (HoPath.fwd a₁ (HoPath.hom (g.map u) p))
  | cong_hom {b₁ b₂ b₃ : B.Obj} (u : B.Hom b₁ b₂) {p q : HoPath f g b₂ b₃} :
      HoPathRel f g p q → HoPathRel f g (HoPath.hom u p) (HoPath.hom u q)
  | cong_fwd (a : A.Obj) {b : B.Obj} {p q : HoPath f g (g.obj a) b} :
      HoPathRel f g p q → HoPathRel f g (HoPath.fwd a p) (HoPath.fwd a q)
  | cong_bwd (a : A.Obj) {b : B.Obj} {p q : HoPath f g (f.obj a) b} :
      HoPathRel f g p q → HoPathRel f g (HoPath.bwd a p) (HoPath.bwd a q)

/-- The concrete homotopy coequalizer groupoid $\operatorname{hocolim}(f, g : A \rightrightarrows B)$ in $\mathbf{Grpd}$. -/
def HoCoequalizer {A B : Grpd.{u}} (f g : GrpdFunctor A B) : Grpd.{u} :=
  have happend_nil : ∀ {b₁ b₂ : B.Obj} (p : HoPath f g b₁ b₂), p.append (HoPath.nil b₂) = p := by
    intro b₁ b₂ p
    induction p with
    | nil _ => rfl
    | hom u p ih => exact congrArg (HoPath.hom u) ih
    | fwd a p ih => exact congrArg (HoPath.fwd a) ih
    | bwd a p ih => exact congrArg (HoPath.bwd a) ih
  have happend_assoc : ∀ {b₁ b₂ b₃ b₄ : B.Obj}
      (p : HoPath f g b₁ b₂) (q : HoPath f g b₂ b₃) (r : HoPath f g b₃ b₄),
      (p.append q).append r = p.append (q.append r) := by
    intro b₁ b₂ b₃ b₄ p q r
    induction p with
    | nil _ => rfl
    | hom u p ih => exact congrArg (HoPath.hom u) (ih q)
    | fwd a p ih => exact congrArg (HoPath.fwd a) (ih q)
    | bwd a p ih => exact congrArg (HoPath.bwd a) (ih q)
  have hrel_append_left : ∀ {b₁ b₂ b₃ : B.Obj} {p₁ p₂ : HoPath f g b₁ b₂}
      (q : HoPath f g b₂ b₃),
      HoPathRel f g p₁ p₂ → HoPathRel f g (p₁.append q) (p₂.append q) := by
    intro b₁ b₂ b₃ p₁ p₂ q h
    induction h with
    | refl _ => exact HoPathRel.refl _
    | symm _ ih => exact HoPathRel.symm (ih q)
    | trans _ _ ih1 ih2 => exact HoPathRel.trans (ih1 q) (ih2 q)
    | hom_id _ => exact HoPathRel.hom_id _
    | hom_comp u v _ => exact HoPathRel.hom_comp u v _
    | fwd_bwd a _ => exact HoPathRel.fwd_bwd a _
    | bwd_fwd a _ => exact HoPathRel.bwd_fwd a _
    | nat u _ => exact HoPathRel.nat u _
    | cong_hom u _ ih => exact HoPathRel.cong_hom u (ih q)
    | cong_fwd a _ ih => exact HoPathRel.cong_fwd a (ih q)
    | cong_bwd a _ ih => exact HoPathRel.cong_bwd a (ih q)
  have hrel_append_right : ∀ {b₁ b₂ b₃ : B.Obj} (p : HoPath f g b₁ b₂)
      {q₁ q₂ : HoPath f g b₂ b₃},
      HoPathRel f g q₁ q₂ → HoPathRel f g (p.append q₁) (p.append q₂) := by
    intro b₁ b₂ b₃ p q₁ q₂ h
    induction p with
    | nil _ => exact h
    | hom u p ih => exact HoPathRel.cong_hom u (ih h)
    | fwd a p ih => exact HoPathRel.cong_fwd a (ih h)
    | bwd a p ih => exact HoPathRel.cong_bwd a (ih h)
  have hrev_append : ∀ {b₁ b₂ b₃ : B.Obj} (p : HoPath f g b₁ b₂) (q : HoPath f g b₂ b₃),
      (p.append q).rev = q.rev.append p.rev := by
    intro b₁ b₂ b₃ p q
    induction p with
    | nil _ => exact (happend_nil q.rev).symm
    | hom u p ih =>
      change (p.append q).rev.append (HoPath.hom (B.inv u) (HoPath.nil _)) = _
      rw [ih, happend_assoc]; rfl
    | fwd a p ih =>
      change (p.append q).rev.append (HoPath.bwd a (HoPath.nil _)) = _
      rw [ih, happend_assoc]; rfl
    | bwd a p ih =>
      change (p.append q).rev.append (HoPath.fwd a (HoPath.nil _)) = _
      rw [ih, happend_assoc]; rfl
  have hinv_id : ∀ b : B.Obj, B.inv (B.id b) = B.id b := by
    intro b
    have h := B.comp_id (B.inv (B.id b))
    rw [B.inv_comp] at h
    exact h.symm
  have hinv_comp_rev : ∀ {b₁ b₂ b₃ : B.Obj} (v : B.Hom b₂ b₃) (u : B.Hom b₁ b₂),
      B.inv (B.comp v u) = B.comp (B.inv u) (B.inv v) := by
    intro b₁ b₂ b₃ v u
    have h1 : B.comp (B.comp (B.inv u) (B.inv v)) (B.comp v u) = B.id b₁ := by
      rw [B.comp_assoc, ← B.comp_assoc (B.inv v) v u, B.inv_comp, B.id_comp, B.inv_comp]
    have h2 := congrArg (fun t => B.comp t (B.inv (B.comp v u))) h1
    rw [B.comp_assoc, B.comp_inv, B.comp_id, B.id_comp] at h2
    exact h2.symm
  have hmap_inv : ∀ (K : GrpdFunctor A B) {a₁ a₂ : A.Obj} (u : A.Hom a₁ a₂),
      K.map (A.inv u) = B.inv (K.map u) := by
    intro K a₁ a₂ u
    have h1 : B.comp (K.map (A.inv u)) (K.map u) = B.id (K.obj a₁) := by
      rw [← K.map_comp, A.inv_comp, K.map_id]
    have h2 := congrArg (fun t => B.comp t (B.inv (K.map u))) h1
    rw [B.comp_assoc, B.comp_inv, B.comp_id, B.id_comp] at h2
    exact h2
  have hrel_rev : ∀ {b₁ b₂ : B.Obj} {p q : HoPath f g b₁ b₂},
      HoPathRel f g p q → HoPathRel f g p.rev q.rev := by
    intro b₁ b₂ p q h
    induction h with
    | refl _ => exact HoPathRel.refl _
    | symm _ ih => exact HoPathRel.symm ih
    | trans _ _ ih1 ih2 => exact HoPathRel.trans ih1 ih2
    | hom_id p =>
      change HoPathRel f g (p.rev.append (HoPath.hom (B.inv (B.id _)) (HoPath.nil _))) p.rev
      rw [hinv_id]
      exact HoPathRel.trans (hrel_append_right p.rev (HoPathRel.hom_id (HoPath.nil _)))
        (by rw [happend_nil]; exact HoPathRel.refl _)
    | hom_comp u v p =>
      change HoPathRel f g
        ((p.rev.append (HoPath.hom (B.inv v) (HoPath.nil _))).append (HoPath.hom (B.inv u) (HoPath.nil _)))
        (p.rev.append (HoPath.hom (B.inv (B.comp v u)) (HoPath.nil _)))
      rw [happend_assoc, hinv_comp_rev]
      exact hrel_append_right p.rev (HoPathRel.hom_comp (B.inv v) (B.inv u) (HoPath.nil _))
    | fwd_bwd a p =>
      change HoPathRel f g
        ((p.rev.append (HoPath.fwd a (HoPath.nil _))).append (HoPath.bwd a (HoPath.nil _))) p.rev
      rw [happend_assoc]
      exact HoPathRel.trans (hrel_append_right p.rev (HoPathRel.fwd_bwd a (HoPath.nil _)))
        (by rw [happend_nil]; exact HoPathRel.refl _)
    | bwd_fwd a p =>
      change HoPathRel f g
        ((p.rev.append (HoPath.bwd a (HoPath.nil _))).append (HoPath.fwd a (HoPath.nil _))) p.rev
      rw [happend_assoc]
      exact HoPathRel.trans (hrel_append_right p.rev (HoPathRel.bwd_fwd a (HoPath.nil _)))
        (by rw [happend_nil]; exact HoPathRel.refl _)
    | @nat a₁ a₂ u b p =>
      change HoPathRel f g
        ((p.rev.append (HoPath.bwd a₂ (HoPath.nil _))).append (HoPath.hom (B.inv (f.map u)) (HoPath.nil _)))
        ((p.rev.append (HoPath.hom (B.inv (g.map u)) (HoPath.nil _))).append (HoPath.bwd a₁ (HoPath.nil _)))
      rw [happend_assoc, happend_assoc]
      apply hrel_append_right p.rev
      rw [← hmap_inv f u, ← hmap_inv g u]
      have h1 : HoPathRel f g
          (HoPath.bwd a₂ (HoPath.hom (f.map (A.inv u)) (HoPath.nil _)))
          (HoPath.bwd a₂ (HoPath.hom (f.map (A.inv u)) (HoPath.fwd a₁ (HoPath.bwd a₁ (HoPath.nil _))))) :=
        HoPathRel.cong_bwd a₂ (HoPathRel.cong_hom (f.map (A.inv u)) (HoPathRel.symm (HoPathRel.fwd_bwd a₁ (HoPath.nil _))))
      have h2 : HoPathRel f g
          (HoPath.bwd a₂ (HoPath.hom (f.map (A.inv u)) (HoPath.fwd a₁ (HoPath.bwd a₁ (HoPath.nil _)))))
          (HoPath.bwd a₂ (HoPath.fwd a₂ (HoPath.hom (g.map (A.inv u)) (HoPath.bwd a₁ (HoPath.nil _))))) :=
        HoPathRel.cong_bwd a₂ (HoPathRel.nat (A.inv u) (HoPath.bwd a₁ (HoPath.nil _)))
      have h3 : HoPathRel f g
          (HoPath.bwd a₂ (HoPath.fwd a₂ (HoPath.hom (g.map (A.inv u)) (HoPath.bwd a₁ (HoPath.nil _)))))
          (HoPath.hom (g.map (A.inv u)) (HoPath.bwd a₁ (HoPath.nil _))) :=
        HoPathRel.bwd_fwd a₂ _
      exact HoPathRel.trans h1 (HoPathRel.trans h2 h3)
    | cong_hom u _ ih => exact hrel_append_left _ ih
    | cong_fwd a _ ih => exact hrel_append_left _ ih
    | cong_bwd a _ ih => exact hrel_append_left _ ih
  have happend_rev : ∀ {b₁ b₂ : B.Obj} (p : HoPath f g b₁ b₂),
      HoPathRel f g (p.append p.rev) (HoPath.nil b₁) := by
    intro b₁ b₂ p
    induction p with
    | nil b => exact HoPathRel.refl (HoPath.nil b)
    | hom u p ih =>
      change HoPathRel f g (HoPath.hom u (p.append (p.rev.append (HoPath.hom (B.inv u) (HoPath.nil _))))) (HoPath.nil _)
      rw [← happend_assoc]
      have h1 := HoPathRel.cong_hom u (hrel_append_left (HoPath.hom (B.inv u) (HoPath.nil _)) ih)
      have h2 := HoPathRel.hom_comp (f := f) (g := g) u (B.inv u) (HoPath.nil _)
      rw [B.inv_comp] at h2
      exact HoPathRel.trans h1 (HoPathRel.trans h2 (HoPathRel.hom_id _))
    | fwd a p ih =>
      change HoPathRel f g (HoPath.fwd a (p.append (p.rev.append (HoPath.bwd a (HoPath.nil _))))) (HoPath.nil _)
      rw [← happend_assoc]
      have h1 := HoPathRel.cong_fwd a (hrel_append_left (HoPath.bwd a (HoPath.nil _)) ih)
      exact HoPathRel.trans h1 (HoPathRel.fwd_bwd a _)
    | bwd a p ih =>
      change HoPathRel f g (HoPath.bwd a (p.append (p.rev.append (HoPath.fwd a (HoPath.nil _))))) (HoPath.nil _)
      rw [← happend_assoc]
      have h1 := HoPathRel.cong_bwd a (hrel_append_left (HoPath.fwd a (HoPath.nil _)) ih)
      exact HoPathRel.trans h1 (HoPathRel.bwd_fwd a _)
  have hrev_append_self : ∀ {b₁ b₂ : B.Obj} (p : HoPath f g b₁ b₂),
      HoPathRel f g (p.rev.append p) (HoPath.nil b₂) := by
    intro b₁ b₂ p
    induction p with
    | nil b => exact HoPathRel.refl (HoPath.nil b)
    | hom u p ih =>
      change HoPathRel f g ((p.rev.append (HoPath.hom (B.inv u) (HoPath.nil _))).append (HoPath.hom u p)) (HoPath.nil _)
      rw [happend_assoc]
      have h1 : HoPathRel f g (HoPath.hom (B.inv u) (HoPath.hom u p)) p := by
        have hc := HoPathRel.hom_comp (B.inv u) u p
        rw [B.comp_inv] at hc
        exact HoPathRel.trans hc (HoPathRel.hom_id p)
      exact HoPathRel.trans (hrel_append_right p.rev h1) ih
    | fwd a p ih =>
      change HoPathRel f g ((p.rev.append (HoPath.bwd a (HoPath.nil _))).append (HoPath.fwd a p)) (HoPath.nil _)
      rw [happend_assoc]
      exact HoPathRel.trans (hrel_append_right p.rev (HoPathRel.bwd_fwd a p)) ih
    | bwd a p ih =>
      change HoPathRel f g ((p.rev.append (HoPath.fwd a (HoPath.nil _))).append (HoPath.bwd a p)) (HoPath.nil _)
      rw [happend_assoc]
      exact HoPathRel.trans (hrel_append_right p.rev (HoPathRel.fwd_bwd a p)) ih
  { Obj := B.Obj
    Hom := fun b₁ b₂ => Quot (HoPathRel f g (b₁ := b₁) (b₂ := b₂))
    id := fun b => Quot.mk _ (HoPath.nil b)
    comp := fun q p =>
      Quot.lift
        (fun p' => Quot.lift
          (fun q' => Quot.mk _ (p'.append q'))
          (fun _ _ hq => Quot.sound (hrel_append_right p' hq))
          q)
        (fun _ _ hp => by
          induction q using Quot.ind with
          | _ q' => exact Quot.sound (hrel_append_left q' hp))
        p
    inv := fun p =>
      Quot.lift (fun p' => Quot.mk _ p'.rev) (fun _ _ hp => Quot.sound (hrel_rev hp)) p
    id_comp := fun p => by
      induction p using Quot.ind with
      | _ p' => exact congrArg (Quot.mk _) (happend_nil p')
    comp_id := fun p => by
      induction p using Quot.ind with
      | _ _ => rfl
    comp_assoc := fun h q p => by
      induction p using Quot.ind with
      | _ p' =>
        induction q using Quot.ind with
        | _ q' =>
          induction h using Quot.ind with
          | _ h' => exact congrArg (Quot.mk _) (happend_assoc p' q' h').symm
    inv_comp := fun p => by
      induction p using Quot.ind with
      | _ p' => exact Quot.sound (happend_rev p')
    comp_inv := fun p => by
      induction p using Quot.ind with
      | _ p' => exact Quot.sound (hrev_append_self p') }

/-- Canonical cocone inclusion functor $B \to \operatorname{hocolim}(f, g : A \rightrightarrows B)$. -/
def hoCoeqIncl {A B : Grpd.{u}} (f g : GrpdFunctor A B) :
    GrpdFunctor B (HoCoequalizer f g) where
  obj := fun b => b
  map := fun u => Quot.mk _ (HoPath.hom u (HoPath.nil _))
  map_id := fun b => Quot.sound (HoPathRel.hom_id (HoPath.nil b))
  map_comp := fun v u => Quot.sound (HoPathRel.symm (HoPathRel.hom_comp u v (HoPath.nil _)))

/-- Map on raw homotopy coequalizer paths induced by a strict morphism of parallel pairs. -/
def HoPath.mapStrict {A B A' B' : Grpd.{u}}
    {f g : GrpdFunctor A B} {f' g' : GrpdFunctor A' B'}
    (pA : GrpdFunctor A A') (pB : GrpdFunctor B B')
    (hf : ∀ a : A.Obj, pB.obj (f.obj a) = f'.obj (pA.obj a))
    (hg : ∀ a : A.Obj, pB.obj (g.obj a) = g'.obj (pA.obj a))
    {b₁ b₂ : B.Obj} :
    HoPath f g b₁ b₂ → HoPath f' g' (pB.obj b₁) (pB.obj b₂)
  | HoPath.nil b => HoPath.nil (pB.obj b)
  | HoPath.hom u p => HoPath.hom (pB.map u) (p.mapStrict pA pB hf hg)
  | HoPath.fwd a p =>
    hf a ▸ HoPath.fwd (pA.obj a) ((hg a).symm ▸ p.mapStrict pA pB hf hg)
  | HoPath.bwd a p =>
    hg a ▸ HoPath.bwd (pA.obj a) ((hf a).symm ▸ p.mapStrict pA pB hf hg)

/-- Functor $\operatorname{hocolim}(\bar{f}, \bar{g}) \to \operatorname{hocolim}(f, g)$
induced by the Grothendieck projections $(p_A, p_B)$. -/
def grothCoeqProj {A B : Grpd.{u}} (f g : GrpdFunctor A B)
    (Q : GrpdFunctor A coreType.{u}) (P : GrpdFunctor B coreType.{u})
    (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g)) :
    GrpdFunctor (HoCoequalizer (grothLift f Q P φf) (grothLift g Q P φg))
      (HoCoequalizer f g) :=
  let fBar := grothLift f Q P φf
  let gBar := grothLift g Q P φg
  let pA := grothProj Q
  let pB := grothProj P
  have hmap_append : ∀ {b₁ b₂ b₃ : (Groth P).Obj}
      (p : HoPath fBar gBar b₁ b₂) (q : HoPath fBar gBar b₂ b₃),
      (p.append q).mapStrict pA pB (fun _ => rfl) (fun _ => rfl) =
        (p.mapStrict pA pB (fun _ => rfl) (fun _ => rfl)).append
          (q.mapStrict pA pB (fun _ => rfl) (fun _ => rfl)) := by
    intro b₁ b₂ b₃ p q
    induction p with
    | nil _ => rfl
    | hom u p ih => exact congrArg (HoPath.hom u.base) (ih q)
    | fwd a p ih => exact congrArg (HoPath.fwd a.1) (ih q)
    | bwd a p ih => exact congrArg (HoPath.bwd a.1) (ih q)
  have hmap_rel : ∀ {b₁ b₂ : (Groth P).Obj} {p q : HoPath fBar gBar b₁ b₂},
      HoPathRel fBar gBar p q →
      HoPathRel f g (p.mapStrict pA pB (fun _ => rfl) (fun _ => rfl))
        (q.mapStrict pA pB (fun _ => rfl) (fun _ => rfl)) := by
    intro b₁ b₂ p q h
    induction h with
    | refl _ => exact HoPathRel.refl _
    | symm _ ih => exact HoPathRel.symm ih
    | trans _ _ ih1 ih2 => exact HoPathRel.trans ih1 ih2
    | hom_id _ => exact HoPathRel.hom_id _
    | hom_comp u v _ => exact HoPathRel.hom_comp u.base v.base _
    | fwd_bwd a _ => exact HoPathRel.fwd_bwd a.1 _
    | bwd_fwd a _ => exact HoPathRel.bwd_fwd a.1 _
    | nat u _ => exact HoPathRel.nat u.base _
    | cong_hom u _ ih => exact HoPathRel.cong_hom u.base ih
    | cong_fwd a _ ih => exact HoPathRel.cong_fwd a.1 ih
    | cong_bwd a _ ih => exact HoPathRel.cong_bwd a.1 ih
  { obj := fun x => x.1
    map := fun p =>
      Quot.lift (fun p' => Quot.mk _ (p'.mapStrict pA pB (fun _ => rfl) (fun _ => rfl)))
        (fun _ _ hp => Quot.sound (hmap_rel hp)) p
    map_id := fun _ => rfl
    map_comp := fun q p => by
      induction p using Quot.ind with
      | _ p' =>
        induction q using Quot.ind with
        | _ q' => exact congrArg (Quot.mk _) (hmap_append p' q') }

/-! ## Part 2: Presheaves of groupoids and left-exact localization transfer -/

/-- A small $1$-category. -/
structure Cat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between $1$-categories. -/
structure CatFunctor (C : Cat.{u}) (D : Cat.{u}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- An adjunction $L \dashv R$ between categories, given by unit, counit, naturality,
and the two triangle identities. -/
structure Adjunction {C D : Cat.{u}} (L : CatFunctor C D) (R : CatFunctor D C) where
  unit : ∀ X : C.Obj, C.Hom X (R.obj (L.obj X))
  counit : ∀ Y : D.Obj, D.Hom (L.obj (R.obj Y)) Y
  unit_nat : ∀ {X₁ X₂ : C.Obj} (f : C.Hom X₁ X₂),
    C.comp (R.map (L.map f)) (unit X₁) = C.comp (unit X₂) f
  counit_nat : ∀ {Y₁ Y₂ : D.Obj} (g : D.Hom Y₁ Y₂),
    D.comp (counit Y₂) (L.map (R.map g)) = D.comp g (counit Y₁)
  left_triangle : ∀ X : C.Obj,
    D.comp (counit (L.obj X)) (L.map (unit X)) = D.id (L.obj X)
  right_triangle : ∀ Y : D.Obj,
    C.comp (R.map (counit Y)) (unit (R.obj Y)) = C.id (R.obj Y)

/-- Universal property of a pullback square in a $1$-category. -/
def IsPullbackCat {C : Cat.{u}} {W X Y Z : C.Obj}
    (top : C.Hom W Y) (left : C.Hom W X) (bot : C.Hom X Z) (right : C.Hom Y Z) : Prop :=
  C.comp bot left = C.comp right top ∧
  ∀ (T : C.Obj) (u : C.Hom T X) (v : C.Hom T Y),
    C.comp bot u = C.comp right v →
    ∃ m : C.Hom T W,
      C.comp left m = u ∧ C.comp top m = v ∧
      ∀ m' : C.Hom T W, C.comp left m' = u → C.comp top m' = v → m' = m

/-- Universal property of a coequalizer in a $1$-category. -/
def IsCoequalizerCat {C : Cat.{u}} {A B Q : C.Obj}
    (f g : C.Hom A B) (q : C.Hom B Q) : Prop :=
  C.comp q f = C.comp q g ∧
  ∀ (T : C.Obj) (h : C.Hom B T),
    C.comp h f = C.comp h g →
    ∃ u : C.Hom Q T,
      C.comp u q = h ∧
      ∀ u' : C.Hom Q T, C.comp u' q = h → u' = u

/-- A functor preserves pullbacks. -/
def PreservesPullbacks {C D : Cat.{u}} (L : CatFunctor C D) : Prop :=
  ∀ {W X Y Z : C.Obj} (top : C.Hom W Y) (left : C.Hom W X)
    (bot : C.Hom X Z) (right : C.Hom Y Z),
    IsPullbackCat top left bot right →
    IsPullbackCat (L.map top) (L.map left) (L.map bot) (L.map right)

/-! ## Part 3: Concrete witnesses ($\mathbf{Grpd}$ double cover of $S^1$ vs. $\mathbf{Set}$ counterexample) -/

/-- The one-object trivial groupoid $*$. -/
def punitGrpd : Grpd.{0} where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  inv := fun _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  inv_comp := fun _ => rfl
  comp_inv := fun _ => rfl

/-- Constant $\mathrm{Bool}$-valued discrete fibration on $*$. -/
def boolFiber : GrpdFunctor punitGrpd coreType.{0} where
  obj := fun _ => Bool
  map := fun _ => coreType.id Bool
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Non-trivial $\mathbb{Z}/2$-monodromy natural automorphism $\mathrm{Bool.not}$ on `boolFiber`. -/
def boolNotNatIso : NatIso boolFiber (GrpdFunctor.comp boolFiber (GrpdFunctor.id punitGrpd)) where
  app := fun _ => ULift.up ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  naturality := fun _ => rfl

/-- Generating relation for the $1$-categorical coequalizer in $\mathbf{Set}$. -/
def SetCoeqRel {α β : Type u} (f g : α → β) (b₁ b₂ : β) : Prop :=
  ∃ a : α, f a = b₁ ∧ g a = b₂

/-- The $1$-categorical coequalizer in $\mathbf{Set}$. -/
def SetCoequalizer {α β : Type u} (f g : α → β) : Type u :=
  Quot (SetCoeqRel f g)

/-- Canonical quotient map $\beta \to \operatorname{SetCoequalizer}(f, g)$. -/
def setCoeqIncl {α β : Type u} (f g : α → β) : β → SetCoequalizer f g :=
  Quot.mk (SetCoeqRel f g)

/-- Induced map on $1$-categorical coequalizers in $\mathbf{Set}$. -/
def setCoeqMap {α β α' β' : Type u} {f g : α → β} {f' g' : α' → β'}
    (pA : α → α') (pB : β → β')
    (hf : ∀ a, pB (f a) = f' (pA a)) (hg : ∀ a, pB (g a) = g' (pA a)) :
    SetCoequalizer f g → SetCoequalizer f' g' :=
  Quot.lift (fun b => setCoeqIncl f' g' (pB b))
    (fun _ _ h => by
      rcases h with ⟨a, rfl, rfl⟩
      exact Quot.sound ⟨pA a, (hf a).symm, (hg a).symm⟩)

/-- A commutative square in $\mathbf{Set}$ is a $1$-categorical pullback iff the canonical
comparison map into the fiber product is a bijection. -/
def IsSetPullback {W X Y Z : Type u}
    (top : W → Y) (left : W → X) (bot : X → Z) (right : Y → Z) : Prop :=
  ∃ (hcomm : ∀ w : W, bot (left w) = right (top w))
    (inv : { p : X × Y // bot p.1 = right p.2 } → W),
    (∀ w : W, inv ⟨(left w, top w), hcomm w⟩ = w) ∧
    (∀ p : { p : X × Y // bot p.1 = right p.2 },
      left (inv p) = p.1.1 ∧ top (inv p) = p.1.2)

/-- Main theorem for mo-455462:
1. **Homotopy descent for coequalizers in $\mathbf{Grpd}$**: for any parallel pair
   $f, g : A \rightrightarrows B$ and discrete fibrations $Q, P$ with $\phi_f : Q \cong P \circ f$
   and $\phi_g : Q \cong P \circ g$, both lifted squares are homotopy cartesian and
   the induced homotopy coequalizer cocone square is homotopy cartesian.
2. **Presheaf descent and left-exact localization transfer** (Gratzer's $\infty$-topos
   reduction): pointwise homotopy descent holds for presheaves of groupoids over any
   small category, and any functor preserving pullbacks and coequalizers transfers
   cartesian coequalizer cocone squares.
3. **Sharp contrast ($\mathbf{Grpd}$ vs. $\mathbf{Set}$)**: for the $\mathbb{Z}/2$-monodromy
   double cover of $S^1$, the homotopy coequalizer square in $\mathbf{Grpd}$ is homotopy
   cartesian, whereas for the identical diagram in the $1$-topos $\mathbf{Set}$, both
   input squares are pullbacks yet the coequalizer square is not cartesian. -/
theorem main :
    (∀ (A B : Grpd.{u}) (f g : GrpdFunctor A B)
      (Q : GrpdFunctor A coreType.{u}) (P : GrpdFunctor B coreType.{u})
      (φf : NatIso Q (GrpdFunctor.comp P f)) (φg : NatIso Q (GrpdFunctor.comp P g)),
      IsHoCartesian (grothLift f Q P φf) (grothProj Q) f (grothProj P) (NatIso.refl _) ∧
      IsHoCartesian (grothLift g Q P φg) (grothProj Q) g (grothProj P) (NatIso.refl _) ∧
      IsHoCartesian
        (hoCoeqIncl (grothLift f Q P φf) (grothLift g Q P φg))
        (grothProj P)
        (hoCoeqIncl f g)
        (grothCoeqProj f g Q P φf φg)
        (NatIso.refl _)) ∧
    ((∀ (I : Type u) (A B : I → Grpd.{u})
      (f g : ∀ i : I, GrpdFunctor (A i) (B i))
      (Q : ∀ i : I, GrpdFunctor (A i) coreType.{u})
      (P : ∀ i : I, GrpdFunctor (B i) coreType.{u})
      (φf : ∀ i : I, NatIso (Q i) (GrpdFunctor.comp (P i) (f i)))
      (φg : ∀ i : I, NatIso (Q i) (GrpdFunctor.comp (P i) (g i))),
      ∀ i : I,
        IsHoCartesian
          (hoCoeqIncl (grothLift (f i) (Q i) (P i) (φf i))
            (grothLift (g i) (Q i) (P i) (φg i)))
          (grothProj (P i))
          (hoCoeqIncl (f i) (g i))
          (grothCoeqProj (f i) (g i) (Q i) (P i) (φf i) (φg i))
          (NatIso.refl _)) ∧
     (∀ (C D : Cat.{u}) (L : CatFunctor C D) (R : CatFunctor D C),
      Adjunction L R →
      PreservesPullbacks L →
      ∀ {A B Q A' B' Q' : C.Obj}
        (f g : C.Hom A B) (q : C.Hom B Q)
        (f' g' : C.Hom A' B') (q' : C.Hom B' Q')
        (pB : C.Hom B' B) (pQ : C.Hom Q' Q),
        IsCoequalizerCat f g q →
        IsCoequalizerCat f' g' q' →
        IsPullbackCat q' pB q pQ →
        IsCoequalizerCat (L.map f) (L.map g) (L.map q) ∧
        IsCoequalizerCat (L.map f') (L.map g') (L.map q') ∧
        IsPullbackCat (L.map q') (L.map pB) (L.map q) (L.map pQ))) ∧
    (IsHoCartesian
        (hoCoeqIncl
          (grothLift (GrpdFunctor.id punitGrpd) boolFiber boolFiber (NatIso.refl _))
          (grothLift (GrpdFunctor.id punitGrpd) boolFiber boolFiber boolNotNatIso))
        (grothProj boolFiber)
        (hoCoeqIncl (GrpdFunctor.id punitGrpd) (GrpdFunctor.id punitGrpd))
        (grothCoeqProj (GrpdFunctor.id punitGrpd) (GrpdFunctor.id punitGrpd)
          boolFiber boolFiber (NatIso.refl _) boolNotNatIso)
        (NatIso.refl _) ∧
      IsSetPullback (fun b : Bool => b) (fun _ : Bool => PUnit.unit)
        (fun x : PUnit => x) (fun _ : Bool => PUnit.unit) ∧
      IsSetPullback Bool.not (fun _ : Bool => PUnit.unit)
        (fun x : PUnit => x) (fun _ : Bool => PUnit.unit) ∧
      ¬ IsSetPullback
        (setCoeqIncl (fun b : Bool => b) Bool.not)
        (fun _ : Bool => PUnit.unit)
        (setCoeqIncl (fun x : PUnit => x) (fun x : PUnit => x))
        (setCoeqMap (f := fun b : Bool => b) (g := Bool.not)
          (f' := fun x : PUnit => x) (g' := fun x : PUnit => x)
          (fun _ => PUnit.unit) (fun _ => PUnit.unit) (fun _ => rfl) (fun _ => rfl))) := by
  sorry

end OMA.S_mo_455462
