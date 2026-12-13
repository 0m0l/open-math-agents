import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_417992

/-- A small category (objects and morphisms in `Type`). -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- A presheaf of types on a small category `C`. -/
structure Presheaf (C : SmallCat) where
  val : C.Obj → Type
  map : ∀ {U V : C.Obj}, C.Hom U V → val V → val U
  map_id : ∀ {U : C.Obj} (x : val U), map (C.id U) x = x
  map_comp : ∀ {U V W : C.Obj} (g : C.Hom U V) (f : C.Hom V W) (x : val W),
    map (C.comp g f) x = map g (map f x)

/-- A natural transformation of presheaves on `C`. -/
structure PShHom {C : SmallCat} (F G : Presheaf C) where
  app : ∀ (U : C.Obj), F.val U → G.val U
  naturality : ∀ {U V : C.Obj} (f : C.Hom U V) (x : F.val V),
    app U (F.map f x) = G.map f (app V x)

/-- Identity natural transformation. -/
def pshId {C : SmallCat} (F : Presheaf C) : PShHom F F where
  app _ x := x
  naturality _ _ := rfl

/-- Composition of natural transformations (`f` followed by `g`). -/
def pshComp {C : SmallCat} {F G H : Presheaf C}
    (f : PShHom F G) (g : PShHom G H) : PShHom F H where
  app U x := g.app U (f.app U x)
  naturality h x := by
    rw [f.naturality, g.naturality]

/-- The representable presheaf `y(X) = Hom_C(-, X)`. -/
def yoneda (C : SmallCat) (X : C.Obj) : Presheaf C where
  val U := C.Hom U X
  map g f := C.comp g f
  map_id f := C.id_comp f
  map_comp g f h := C.comp_assoc g f h

/-- Standard categorical universal property of a pullback square in `PSh(C)`. -/
def IsPullback {C : SmallCat} {A B D P : Presheaf C}
    (f : PShHom A D) (g : PShHom B D)
    (p1 : PShHom P A) (p2 : PShHom P B) : Prop :=
  pshComp p1 f = pshComp p2 g ∧
  ∀ (Q : Presheaf C) (q1 : PShHom Q A) (q2 : PShHom Q B),
    pshComp q1 f = pshComp q2 g →
    ∃ u : PShHom Q P,
      (pshComp u p1 = q1 ∧ pshComp u p2 = q2) ∧
      ∀ v : PShHom Q P, pshComp v p1 = q1 → pshComp v p2 = q2 → v = u

/-- A sieve `R ⊆ y(X)` on an object `X` of `C`. -/
structure Sieve (C : SmallCat) (X : C.Obj) where
  mem : ∀ (U : C.Obj), C.Hom U X → Prop
  down_closed : ∀ {U V : C.Obj} (f : C.Hom U X) (g : C.Hom V U),
    mem U f → mem V (C.comp g f)

/-- Inclusion of sieves `D ⊆ R`. -/
def SieveSub {C : SmallCat} {X : C.Obj} (D R : Sieve C X) : Prop :=
  ∀ (U : C.Obj) (f : C.Hom U X), D.mem U f → R.mem U f

/-- The maximal sieve on `X`. -/
def maxSieve (C : SmallCat) (X : C.Obj) : Sieve C X where
  mem _ _ := True
  down_closed _ _ _ := trivial

/-- Pullback of a sieve `R` on `X` along a morphism `f : Y → X`. -/
def pullbackSieve {C : SmallCat} {X Y : C.Obj}
    (R : Sieve C X) (f : C.Hom Y X) : Sieve C Y where
  mem U g := R.mem U (C.comp g f)
  down_closed g h hg := by
    rw [C.comp_assoc]
    exact R.down_closed (C.comp g f) h hg

/-- A sieve `R` viewed as a subpresheaf of `y(X)`. -/
def sieveToPSh {C : SmallCat} {X : C.Obj} (R : Sieve C X) : Presheaf C where
  val U := { f : C.Hom U X // R.mem U f }
  map g x := ⟨C.comp g x.1, R.down_closed x.1 g x.2⟩
  map_id x := Subtype.ext (C.id_comp x.1)
  map_comp g f x := Subtype.ext (C.comp_assoc g f x.1)

/-- The canonical monomorphism `R ↪ y(X)`. -/
def sieveIncl {C : SmallCat} {X : C.Obj} (R : Sieve C X) :
    PShHom (sieveToPSh R) (yoneda C X) where
  app _ x := x.1
  naturality _ _ := rfl

/-- The fiber product presheaf `R ×_{y(X)} R`. -/
def sieveFiberProd {C : SmallCat} {X : C.Obj} (R : Sieve C X) : Presheaf C where
  val U := { p : { f : C.Hom U X // R.mem U f } × { f : C.Hom U X // R.mem U f } // p.1.1 = p.2.1 }
  map g p :=
    ⟨(⟨C.comp g p.1.1.1, R.down_closed p.1.1.1 g p.1.1.2⟩,
      ⟨C.comp g p.1.2.1, R.down_closed p.1.2.1 g p.1.2.2⟩),
     congrArg (C.comp g) p.2⟩
  map_id p := Subtype.ext (Prod.ext (Subtype.ext (C.id_comp p.1.1.1)) (Subtype.ext (C.id_comp p.1.2.1)))
  map_comp g f p := Subtype.ext (Prod.ext (Subtype.ext (C.comp_assoc g f p.1.1.1))
    (Subtype.ext (C.comp_assoc g f p.1.2.1)))

/-- First projection `π₁ : R ×_{y(X)} R → R`. -/
def sieveFst {C : SmallCat} {X : C.Obj} (R : Sieve C X) :
    PShHom (sieveFiberProd R) (sieveToPSh R) where
  app _ p := p.1.1
  naturality _ _ := rfl

/-- Second projection `π₂ : R ×_{y(X)} R → R`. -/
def sieveSnd {C : SmallCat} {X : C.Obj} (R : Sieve C X) :
    PShHom (sieveFiberProd R) (sieveToPSh R) where
  app _ p := p.1.2
  naturality _ _ := rfl

/-- Canonical diagonal `Δ_R : R → R ×_{y(X)} R`. -/
def sieveDiag {C : SmallCat} {X : C.Obj} (R : Sieve C X) :
    PShHom (sieveToPSh R) (sieveFiberProd R) where
  app _ x := ⟨(x, x), rfl⟩
  naturality _ _ := rfl

/-- A Grothendieck topology on a small category `C`. -/
structure GrothendieckTopology (C : SmallCat) where
  Covers : ∀ (X : C.Obj), Sieve C X → Prop
  max_mem : ∀ X : C.Obj, Covers X (maxSieve C X)
  pullback_mem : ∀ {X Y : C.Obj} (R : Sieve C X) (f : C.Hom Y X),
    Covers X R → Covers Y (pullbackSieve R f)
  trans_mem : ∀ {X : C.Obj} (R S : Sieve C X),
    Covers X R →
    (∀ {Y : C.Obj} (f : C.Hom Y X), R.mem Y f → Covers Y (pullbackSieve S f)) →
    Covers X S

/-- A matching family for a presheaf `F` on a sieve `R` over `X`. -/
structure MatchingFamily {C : SmallCat} (F : Presheaf C) {X : C.Obj} (R : Sieve C X) where
  sec : ∀ {U : C.Obj} (f : C.Hom U X), R.mem U f → F.val U
  compat : ∀ {U V : C.Obj} (f : C.Hom U X) (g : C.Hom V U) (hf : R.mem U f),
    F.map g (sec f hf) = sec (C.comp g f) (R.down_closed f g hf)

/-- Canonical restriction of a section `α ∈ F(X)` to a matching family on `R`. -/
def sieveRes {C : SmallCat} (F : Presheaf C) {X : C.Obj} (R : Sieve C X)
    (α : F.val X) : MatchingFamily F R where
  sec f _ := F.map f α
  compat f g _ := (F.map_comp g f α).symm

/-- Standard Grothendieck sheaf condition: `sieveRes F R` is bijective for every covering sieve `R`. -/
def IsSheaf {C : SmallCat} (J : GrothendieckTopology C) (F : Presheaf C) : Prop :=
  ∀ (X : C.Obj) (R : Sieve C X), J.Covers X R → Function.Bijective (sieveRes F R)

/-- A 1-truncated augmented simplicial presheaf `K₁ ⇉ K₀ → y(X)`. -/
structure PreHypercover (C : SmallCat) (X : C.Obj) where
  K0 : Presheaf C
  aug : PShHom K0 (yoneda C X)
  K1 : Presheaf C
  d0 : PShHom K1 K0
  d1 : PShHom K1 K0
  aug_eq : ∀ (U : C.Obj) (z : K1.val U), aug.app U (d0.app U z) = aug.app U (d1.app U z)

/-- Degree-0 image sieve of `K₀ → y(X)`. -/
def imageSieve0 {C : SmallCat} {X : C.Obj} (K : PreHypercover C X) : Sieve C X where
  mem U f := ∃ y : K.K0.val U, K.aug.app U y = f
  down_closed f g := fun ⟨y, hy⟩ =>
    ⟨K.K0.map g y, by rw [K.aug.naturality, hy]; rfl⟩

/-- Degree-1 pullback sieve for a pair `(y₀, y₁) ∈ (K₀ ×_X K₀)(U)`. -/
def pullbackSieve1 {C : SmallCat} {X : C.Obj} (K : PreHypercover C X)
    {U : C.Obj} (y0 y1 : K.K0.val U) : Sieve C U where
  mem V h := ∃ z : K.K1.val V, K.d0.app V z = K.K0.map h y0 ∧ K.d1.app V z = K.K0.map h y1
  down_closed h k := fun ⟨z, h0, h1⟩ =>
    ⟨K.K1.map k z,
     by rw [K.d0.naturality, h0, K.K0.map_comp],
     by rw [K.d1.naturality, h1, K.K0.map_comp]⟩

/-- Sieve-based 1-truncated hypercover condition: both matching maps are local epimorphisms
    (i.e. induce covering sieves in `J`). -/
def IsSieveHypercover {C : SmallCat} (J : GrothendieckTopology C)
    {X : C.Obj} (K : PreHypercover C X) : Prop :=
  J.Covers X (imageSieve0 K) ∧
  ∀ (U : C.Obj) (y0 y1 : K.K0.val U),
    K.aug.app U y0 = K.aug.app U y1 → J.Covers U (pullbackSieve1 K y0 y1)

/-- The Čech nerve `(K₀, K₀ ×_X K₀)` associated to `K₀ → y(X)`. -/
def cechNerve {C : SmallCat} {X : C.Obj} (K : PreHypercover C X) : PreHypercover C X where
  K0 := K.K0
  aug := K.aug
  K1 :=
    { val := fun U => { p : K.K0.val U × K.K0.val U // K.aug.app U p.1 = K.aug.app U p.2 }
      map := fun g p =>
        ⟨(K.K0.map g p.1.1, K.K0.map g p.1.2), by
          rw [K.aug.naturality, K.aug.naturality, p.2]⟩
      map_id := fun p => Subtype.ext (Prod.ext (K.K0.map_id p.1.1) (K.K0.map_id p.1.2))
      map_comp := fun g f p =>
        Subtype.ext (Prod.ext (K.K0.map_comp g f p.1.1) (K.K0.map_comp g f p.1.2)) }
  d0 := { app := fun _ p => p.1.1, naturality := fun _ _ => rfl }
  d1 := { app := fun _ p => p.1.2, naturality := fun _ _ => rfl }
  aug_eq := fun _ p => p.2

/-- Descent datum for a presheaf `F` along a pre-hypercover `K`:
    a map `K₀ → F` equalizing `d₀` and `d₁`. -/
structure DescentDatum {C : SmallCat} (F : Presheaf C) {X : C.Obj} (K : PreHypercover C X) where
  mor : PShHom K.K0 F
  cocycle : ∀ (U : C.Obj) (z : K.K1.val U),
    mor.app U (K.d0.app U z) = mor.app U (K.d1.app U z)

/-- Canonical restriction map `F(X) → Desc(F, K)` for a pre-hypercover `K`. -/
def hyperRes {C : SmallCat} (F : Presheaf C) {X : C.Obj} (K : PreHypercover C X)
    (α : F.val X) : DescentDatum F K where
  mor :=
    { app := fun U y => F.map (K.aug.app U y) α
      naturality := fun g y => by
        rw [K.aug.naturality]
        exact F.map_comp g (K.aug.app _ y) α }
  cocycle := fun U z => congrArg (fun f => F.map f α) (K.aug_eq U z)

/-- Canonical forgetful map from Čech descent data to refined hypercover descent data. -/
def forgetRefinement {C : SmallCat} (F : Presheaf C) {X : C.Obj} (K : PreHypercover C X)
    (d : DescentDatum F (cechNerve K)) : DescentDatum F K where
  mor := d.mor
  cocycle U z := d.cocycle U ⟨(K.d0.app U z, K.d1.app U z), K.aug_eq U z⟩

/-- A non-presheaf collection of morphisms into `X` (not required to be downward closed). -/
def MapFamily (C : SmallCat) (X : C.Obj) : Type :=
  (U : C.Obj) → C.Hom U X → Prop

/-- The sieve generated by a `MapFamily R` on `X`. -/
def genSieve {C : SmallCat} {X : C.Obj} (R : MapFamily C X) : Sieve C X where
  mem U f := ∃ (T : C.Obj) (u : C.Hom T X) (g : C.Hom U T), R T u ∧ C.comp g u = f
  down_closed f k := fun ⟨T, u, g, hu, hgu⟩ =>
    ⟨T, u, C.comp k g, hu, by rw [C.comp_assoc, hgu]⟩

/-- Leo Herr's degree-1 local-cover condition for a non-presheaf family `R` on `X`:
    `R` generates a covering sieve of `X`, and whenever `u : T → X` is in `R` and `g : S → T`,
    `S` is covered by morphisms whose composite into `X` lies in `R`. -/
def IsLocalCoverFamily {C : SmallCat} (J : GrothendieckTopology C)
    {X : C.Obj} (R : MapFamily C X) : Prop :=
  J.Covers X (genSieve R) ∧
  ∀ (T S : C.Obj) (u : C.Hom T X) (g : C.Hom S T),
    R T u → J.Covers S (genSieve (fun W h => R W (C.comp h (C.comp g u))))

/-- Degree-0 element of `herrHypercover R` over `U`: a map `U → T → X` factoring through `R`. -/
structure HerrK0Elem {C : SmallCat} {X : C.Obj} (R : MapFamily C X) (U : C.Obj) where
  target : C.Obj
  cover : C.Hom target X
  factor : C.Hom U target
  in_R : R target cover

/-- The presheaf of morphisms into `X` with chosen factorization through `R`. -/
def herrK0 {C : SmallCat} {X : C.Obj} (R : MapFamily C X) : Presheaf C where
  val U := HerrK0Elem R U
  map k y := ⟨y.target, y.cover, C.comp k y.factor, y.in_R⟩
  map_id y := by
    cases y with
    | mk T u g hu =>
      dsimp only
      rw [C.id_comp]
  map_comp k h y := by
    cases y with
    | mk T u g hu =>
      dsimp only
      rw [C.comp_assoc]

/-- Degree-1 element of `herrHypercover R` over `U`: an intersection pair factoring through `R`. -/
structure HerrK1Elem {C : SmallCat} {X : C.Obj} (R : MapFamily C X) (U : C.Obj) where
  mid : C.Obj
  left0 : HerrK0Elem R mid
  right0 : HerrK0Elem R mid
  proj : C.Hom U mid
  eq_aug : C.comp left0.factor left0.cover = C.comp right0.factor right0.cover
  mid_in_R : R mid (C.comp left0.factor left0.cover)

/-- The degree-1 presheaf of `herrHypercover R`. -/
def herrK1 {C : SmallCat} {X : C.Obj} (R : MapFamily C X) : Presheaf C where
  val U := HerrK1Elem R U
  map k z := ⟨z.mid, z.left0, z.right0, C.comp k z.proj, z.eq_aug, z.mid_in_R⟩
  map_id z := by
    cases z with
    | mk V y0 y1 h heq hR =>
      dsimp only
      rw [C.id_comp]
  map_comp k f z := by
    cases z with
    | mk V y0 y1 h heq hR =>
      dsimp only
      rw [C.comp_assoc]

/-- The 1-truncated sieve hypercover induced by a non-presheaf family `R` on `X`,
    whose degree-1 objects are fiber-product intersections covered by morphisms in `R`. -/
def herrHypercover {C : SmallCat} {X : C.Obj} (R : MapFamily C X) : PreHypercover C X where
  K0 := herrK0 R
  aug :=
    { app := fun _ y => C.comp y.factor y.cover
      naturality := fun g y => C.comp_assoc g y.factor y.cover }
  K1 := herrK1 R
  d0 :=
    { app := fun _ z => (herrK0 R).map z.proj z.left0
      naturality := fun g z => (herrK0 R).map_comp g z.proj z.left0 }
  d1 :=
    { app := fun _ z => (herrK0 R).map z.proj z.right0
      naturality := fun g z => (herrK0 R).map_comp g z.proj z.right0 }
  aug_eq := fun _ z => by
    dsimp only [herrK0]
    rw [C.comp_assoc, C.comp_assoc, z.eq_aug]

/-- Concrete 4-object open-set lattice of the discrete 2-point space `{false, true}`. -/
inductive Open2 where
  | empty
  | left
  | right
  | full
deriving DecidableEq

/-- Point membership in an open set of `{false, true}`. -/
def Open2.contains : Open2 → Bool → Prop
  | .empty, _ => False
  | .left, b => b = false
  | .right, b => b = true
  | .full, _ => True

/-- The poset category of open sets of `{false, true}`. -/
def Open2Cat : SmallCat where
  Obj := Open2
  Hom U V := PLift (∀ b : Bool, U.contains b → V.contains b)
  id _ := ⟨fun _ h => h⟩
  comp f g := ⟨fun b h => g.down b (f.down b h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The standard open-cover Grothendieck topology on `Open2Cat`. -/
def open2Top : GrothendieckTopology Open2Cat where
  Covers X R := ∀ b : Bool, X.contains b →
    ∃ (U : Open2) (f : Open2Cat.Hom U X), U.contains b ∧ R.mem U f
  max_mem X b hb := ⟨X, Open2Cat.id X, hb, trivial⟩
  pullback_mem {X Y} R f hR b hb := by
    rcases hR b (f.down b hb) with ⟨U, g, hUb, hRg⟩
    cases b with
    | false =>
      refine ⟨.left, ⟨fun c hc => hc ▸ hb⟩, rfl, ?_⟩
      have hlu : Open2Cat.Hom .left U := ⟨fun c hc => hc ▸ hUb⟩
      exact R.down_closed g hlu hRg
    | true =>
      refine ⟨.right, ⟨fun c hc => hc ▸ hb⟩, rfl, ?_⟩
      have hru : Open2Cat.Hom .right U := ⟨fun c hc => hc ▸ hUb⟩
      exact R.down_closed g hru hRg
  trans_mem {X} R S hR hS b hb := by
    rcases hR b hb with ⟨U, f, hUb, hRf⟩
    rcases hS f hRf b hUb with ⟨V, g, hVb, hSgf⟩
    exact ⟨V, Open2Cat.comp g f, hVb, hSgf⟩

/-- The sheaf of `Nat`-valued locally constant functions on `{false, true}`. -/
def natLocConst : Presheaf Open2Cat where
  val U := (b : Bool) → U.contains b → Nat
  map f s := fun b hb => s b (f.down b hb)
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- A non-sheaf presheaf on `Open2Cat` (takes `Unit` on `empty` and `Bool` on nonempty opens). -/
def badPresheaf : Presheaf Open2Cat where
  val
    | .empty => Unit
    | .left => Bool
    | .right => Bool
    | .full => Bool
  map {U V} f x :=
    match U, V with
    | .empty, _ => ()
    | .left, .empty => False.elim (f.down false rfl)
    | .left, .left => x
    | .left, .right => False.elim (Bool.noConfusion (f.down false rfl))
    | .left, .full => x
    | .right, .empty => False.elim (f.down true rfl)
    | .right, .left => False.elim (Bool.noConfusion (f.down true rfl))
    | .right, .right => x
    | .right, .full => x
    | .full, .empty => False.elim (f.down false trivial)
    | .full, .left => False.elim (Bool.noConfusion (f.down true trivial))
    | .full, .right => False.elim (Bool.noConfusion (f.down false trivial))
    | .full, .full => x
  map_id {U} x := by cases U <;> rfl
  map_comp {U V W} g f x := by
    cases U <;> cases V <;> cases W
    all_goals first
      | rfl
      | exact False.elim (g.down false rfl)
      | exact False.elim (g.down true rfl)
      | exact False.elim (g.down false trivial)
      | exact False.elim (Bool.noConfusion (g.down false rfl))
      | exact False.elim (Bool.noConfusion (g.down true rfl))
      | exact False.elim (Bool.noConfusion (g.down false trivial))
      | exact False.elim (Bool.noConfusion (g.down true trivial))
      | exact False.elim (f.down false rfl)
      | exact False.elim (f.down true rfl)
      | exact False.elim (f.down false trivial)
      | exact False.elim (Bool.noConfusion (f.down false rfl))
      | exact False.elim (Bool.noConfusion (f.down true rfl))
      | exact False.elim (Bool.noConfusion (f.down false trivial))
      | exact False.elim (Bool.noConfusion (f.down true trivial))

/-- Non-sieve covering family `{left ↪ full, right ↪ full}` (omitting `empty ↪ full`). -/
def herrCoverFull : MapFamily Open2Cat Open2.full :=
  fun U _ => U = Open2.left ∨ U = Open2.right

/-- Incomplete family `{left ↪ full}` (missing `right`). -/
def badCoverFull : MapFamily Open2Cat Open2.full :=
  fun U _ => U = Open2.left

/--
Main theorem for `mo-417992` (*Hypercovers with sieves*):
1. **Naive sieve collapse**: For any sieve `R ⊆ y(X)`, `R ×_{y(X)} R` satisfies the standard
   pullback universal property, `Δ_R : R → R ×_{y(X)} R` and `π₁ : R ×_{y(X)} R → R` are
   mutual inverses, and for any covering sieve `R ∈ J(X)` and sub-sieve `D₁ ⊆ R`, `D₁` covers
   `R` locally iff `D₁ ∈ J(X)`.
2. **Sieve-based hypercover descent & refinement invariance**: For any sheaf `F` on `(C, J)`
   and any 1-truncated sieve-based hypercover `K` of `X`, the canonical restriction
   `hyperRes F K` is injective, the canonical forgetful map
   `forgetRefinement F K : Desc(F, cechNerve K) → Desc(F, K)` is bijective, and hence
   `Function.Bijective (hyperRes F K) ↔ Function.Bijective (hyperRes F (cechNerve K))`.
3. **Direct descent for sieve-refined hypercovers**: If `K` is a sieve-based hypercover whose
   degree-0 presheaf is a sieve `R` with inclusion `sieveIncl R`, then `hyperRes F K` is bijective.
4. **Leo Herr's non-presheaf local-cover condition**: Every `IsLocalCoverFamily J R` on `X`
   induces a valid sieve-based hypercover `herrHypercover R` of `X`.
5. **Non-degenerate positive & negative witnesses on `(Open2Cat, open2Top)`**:
   - Positive: `herrCoverFull` is strictly not downward-closed (not a sieve), yet satisfies
     `IsLocalCoverFamily open2Top herrCoverFull`, `natLocConst` is a sheaf (`IsSheaf open2Top natLocConst`),
     and `Function.Bijective (hyperRes natLocConst (herrHypercover herrCoverFull))`.
   - Negative 1: `badPresheaf` fails hypercover descent
     (`¬ Function.Bijective (hyperRes badPresheaf (herrHypercover herrCoverFull))`) and is not a sheaf.
   - Negative 2: `badCoverFull` fails `IsLocalCoverFamily open2Top badCoverFull`, and even the
     sheaf `natLocConst` fails `Function.Injective (hyperRes natLocConst (herrHypercover badCoverFull))`.
-/
theorem main :
    (∀ (C : SmallCat) (X : C.Obj) (R : Sieve C X),
      IsPullback (sieveIncl R) (sieveIncl R) (sieveFst R) (sieveSnd R) ∧
      pshComp (sieveDiag R) (sieveFst R) = pshId (sieveToPSh R) ∧
      pshComp (sieveFst R) (sieveDiag R) = pshId (sieveFiberProd R)) ∧
    (∀ (C : SmallCat) (J : GrothendieckTopology C) (X : C.Obj) (R D1 : Sieve C X),
      J.Covers X R → SieveSub D1 R →
      ((∀ (U : C.Obj) (f : C.Hom U X), R.mem U f → J.Covers U (pullbackSieve D1 f)) ↔
        J.Covers X D1)) ∧
    (∀ (C : SmallCat) (J : GrothendieckTopology C) (F : Presheaf C) (X : C.Obj)
      (K : PreHypercover C X),
      IsSheaf J F → IsSieveHypercover J K →
      Function.Injective (hyperRes F K) ∧
      Function.Bijective (forgetRefinement F K) ∧
      (Function.Bijective (hyperRes F K) ↔ Function.Bijective (hyperRes F (cechNerve K)))) ∧
    (∀ (C : SmallCat) (J : GrothendieckTopology C) (F : Presheaf C) (X : C.Obj)
      (R : Sieve C X) (D1 : Presheaf C) (d0 d1 : PShHom D1 (sieveToPSh R))
      (heq : ∀ (U : C.Obj) (z : D1.val U), (d0.app U z).1 = (d1.app U z).1),
      let K : PreHypercover C X := ⟨sieveToPSh R, sieveIncl R, D1, d0, d1, heq⟩
      IsSheaf J F → IsSieveHypercover J K →
      Function.Bijective (hyperRes F K)) ∧
    (∀ (C : SmallCat) (J : GrothendieckTopology C) (X : C.Obj) (R : MapFamily C X),
      IsLocalCoverFamily J R → IsSieveHypercover J (herrHypercover R)) ∧
    ((¬ ∀ (U V : Open2) (f : Open2Cat.Hom U Open2.full) (g : Open2Cat.Hom V U),
        herrCoverFull U f → herrCoverFull V (Open2Cat.comp g f)) ∧
      IsLocalCoverFamily open2Top herrCoverFull ∧
      IsSheaf open2Top natLocConst ∧
      Function.Bijective (hyperRes natLocConst (herrHypercover herrCoverFull)) ∧
      ¬ Function.Bijective (hyperRes badPresheaf (herrHypercover herrCoverFull)) ∧
      ¬ IsSheaf open2Top badPresheaf ∧
      ¬ IsLocalCoverFamily open2Top badCoverFull ∧
      ¬ Function.Injective (hyperRes natLocConst (herrHypercover badCoverFull))) := by
  sorry

end OMA.S_mo_417992
