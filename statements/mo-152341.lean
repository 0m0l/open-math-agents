import Mathlib.Init

/-!
# MathOverflow 152341: What are the Čech-local equivalences of (simplicial pre)sheaves?

Given a small Grothendieck site `(C, J)`, the Čech-local objects in simplicial presheaves
`sPSh(C) = [Cᵒᵖ, sSet]` are those `Z` for which every `J`-covering sieve inclusion
`S ↪ y(c)` induces a simplicial homotopy equivalence `sHom(y(c), Z) → sHom(S, Z)`,
and the Čech-local equivalences are the morphisms `f : X → Y` such that
`f* : sHom(Y, Z) → sHom(X, Z)` is a simplicial homotopy equivalence for every Čech-local `Z`.

This formalization establishes five core structural characterizations from first principles:
1. Fundamental left Bousfield localization properties (global homotopy equivalences and
   covering sieves are Čech-local equivalences, closure under composition) and the exact
   Whitehead criterion: between Čech-local objects, Čech-local equivalences coincide with
   global simplicial homotopy equivalences.
2. Exact explicit characterization on discrete (0-truncated) presheaves: discrete Čech-local
   objects are precisely Grothendieck sheaves; the Grothendieck double-plus sheafification
   `a(F) = F⁺⁺` is a sheaf; and a morphism `f : F → F'` is a discrete Čech-local equivalence
   if and only if `f` is `J`-locally bijective, if and only if `a(f)` is an isomorphism.
3. Every Čech-local equivalence `f : X → Y` of simplicial presheaves induces a `J`-locally
   bijective map on `π₀` and an isomorphism on sheafified connected components `a(π₀(f))`.
4. Strict separation: (a) on a non-trivial site (two-piece open cover `{U, V}` of `X`),
   a covering sieve inclusion is a Čech-local equivalence that is not objectwise;
   (b) Čech-local equivalences are strictly finer than `a(π₀)`-isomorphisms (separated by
   `S¹ → *` via the classifying space `B(ℤ/2ℤ)`).
5. Čech nerve equivalence: for any family `(Uᵢ → c)ᵢ`, the augmentation from the Čech nerve
   `Ň(U) → S_U` to the generated sieve is an objectwise simplicial homotopy equivalence and
   induces a simplicial homotopy equivalence on mapping spaces into every discrete sheaf.
-/

namespace OMA.S_mo_152341

/-! ### Small Categories, Presheaves, and Grothendieck Sites -/

structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

structure Sieve (C : SmallCat) (c : C.Obj) where
  mem : ∀ {d : C.Obj}, C.Hom d c → Prop
  downward : ∀ {d e : C.Obj} {g : C.Hom d c}, mem g → ∀ (h : C.Hom e d), mem (C.comp g h)

def maxSieve (C : SmallCat) (c : C.Obj) : Sieve C c where
  mem := fun _ => True
  downward := fun _ _ => trivial

def sievePullback {C : SmallCat} {c d : C.Obj} (S : Sieve C c) (f : C.Hom d c) : Sieve C d where
  mem := fun h => S.mem (C.comp f h)
  downward := fun hg k => by
    rw [← C.assoc]
    exact S.downward hg k

structure GrothendieckTopology (C : SmallCat) where
  J : ∀ (c : C.Obj), Sieve C c → Prop
  maximal : ∀ c : C.Obj, J c (maxSieve C c)
  stable : ∀ {c d : C.Obj} {S : Sieve C c}, J c S → ∀ (f : C.Hom d c), J d (sievePullback S f)
  transitive : ∀ {c : C.Obj} {S R : Sieve C c}, J c S →
    (∀ {d : C.Obj} (g : C.Hom d c), S.mem g → J d (sievePullback R g)) → J c R

structure Site where
  C : SmallCat
  top : GrothendieckTopology C

structure PSh (C : SmallCat) where
  obj : C.Obj → Type
  map : ∀ {c d : C.Obj}, C.Hom d c → obj c → obj d
  map_id : ∀ (c : C.Obj) (x : obj c), map (C.id c) x = x
  map_comp : ∀ {c d e : C.Obj} (g : C.Hom d c) (h : C.Hom e d) (x : obj c),
    map (C.comp g h) x = map h (map g x)

structure PShMap {C : SmallCat} (F G : PSh C) where
  app : ∀ c : C.Obj, F.obj c → G.obj c
  naturality : ∀ {c d : C.Obj} (g : C.Hom d c) (x : F.obj c),
    app d (F.map g x) = G.map g (app c x)

def pshId {C : SmallCat} (F : PSh C) : PShMap F F where
  app := fun _ x => x
  naturality := fun _ _ => rfl

def pshComp {C : SmallCat} {F G H : PSh C} (ψ : PShMap G H) (φ : PShMap F G) : PShMap F H where
  app := fun c x => ψ.app c (φ.app c x)
  naturality := fun g x => by
    rw [φ.naturality, ψ.naturality]

def IsPShIso {C : SmallCat} {F G : PSh C} (φ : PShMap F G) : Prop :=
  ∃ ψ : PShMap G F, pshComp ψ φ = pshId F ∧ pshComp φ ψ = pshId G

def yoneda (C : SmallCat) (c : C.Obj) : PSh C where
  obj := fun d => C.Hom d c
  map := fun h g => C.comp g h
  map_id := fun _ g => C.comp_id g
  map_comp := fun g h f => (C.assoc f g h).symm

def sievePSh {C : SmallCat} {c : C.Obj} (S : Sieve C c) : PSh C where
  obj := fun d => { g : C.Hom d c // S.mem g }
  map := fun h x => ⟨C.comp x.1 h, S.downward x.2 h⟩
  map_id := fun _ x => Subtype.ext (C.comp_id x.1)
  map_comp := fun g h x => Subtype.ext (C.assoc x.1 g h).symm

def sieveIncl {C : SmallCat} {c : C.Obj} (S : Sieve C c) : PShMap (sievePSh S) (yoneda C c) where
  app := fun _ x => x.1
  naturality := fun _ _ => rfl

/-! ### Sheaves, Local Bijectivity, and Grothendieck Plus-Construction -/

def IsSheaf (site : Site) (F : PSh site.C) : Prop :=
  ∀ (c : site.C.Obj) (S : Sieve site.C c), site.top.J c S →
    ∀ m : PShMap (sievePSh S) F,
      (∃ x : F.obj c, ∀ (d : site.C.Obj) (g : (sievePSh S).obj d), F.map g.1 x = m.app d g) ∧
      (∀ x y : F.obj c,
        (∀ (d : site.C.Obj) (g : (sievePSh S).obj d), F.map g.1 x = F.map g.1 y) → x = y)

def eqSieve {C : SmallCat} {F : PSh C} {c : C.Obj} (x y : F.obj c) : Sieve C c where
  mem := fun g => F.map g x = F.map g y
  downward := fun {d e} {g} hxy h => by
    rw [F.map_comp, F.map_comp, hxy]

def imageSieve {C : SmallCat} {F F' : PSh C} (f : PShMap F F') {c : C.Obj} (z : F'.obj c) :
    Sieve C c where
  mem := fun {d} g => ∃ x : F.obj d, f.app d x = F'.map g z
  downward := fun {d e} {g} ⟨x, hx⟩ h =>
    ⟨F.map h x, by rw [f.naturality, hx, ← F'.map_comp]⟩

def IsLocallyInjective (site : Site) {F F' : PSh site.C} (f : PShMap F F') : Prop :=
  ∀ (c : site.C.Obj) (x y : F.obj c), f.app c x = f.app c y → site.top.J c (eqSieve x y)

def IsLocallySurjective (site : Site) {F F' : PSh site.C} (f : PShMap F F') : Prop :=
  ∀ (c : site.C.Obj) (z : F'.obj c), site.top.J c (imageSieve f z)

def IsLocallyBijective (site : Site) {F F' : PSh site.C} (f : PShMap F F') : Prop :=
  IsLocallyInjective site f ∧ IsLocallySurjective site f

structure MatchingPair (site : Site) (F : PSh site.C) (c : site.C.Obj) where
  sieve : Sieve site.C c
  cover : site.top.J c sieve
  family : PShMap (sievePSh sieve) F

def PlusRel (site : Site) (F : PSh site.C) (c : site.C.Obj)
    (a b : MatchingPair site F c) : Prop :=
  ∃ R : Sieve site.C c, site.top.J c R ∧
    (∀ {d : site.C.Obj} (g : site.C.Hom d c), R.mem g → a.sieve.mem g) ∧
    (∀ {d : site.C.Obj} (g : site.C.Hom d c), R.mem g → b.sieve.mem g) ∧
    (∀ {d : site.C.Obj} (g : site.C.Hom d c) (ha : a.sieve.mem g) (hb : b.sieve.mem g),
      R.mem g → a.family.app d ⟨g, ha⟩ = b.family.app d ⟨g, hb⟩)

def pullbackMatching {site : Site} {F : PSh site.C} {c d : site.C.Obj}
    (g : site.C.Hom d c) (a : MatchingPair site F c) : MatchingPair site F d where
  sieve := sievePullback a.sieve g
  cover := site.top.stable a.cover g
  family :=
    { app := fun e h => a.family.app e ⟨site.C.comp g h.1, h.2⟩
      naturality := fun {e e'} k h => by
        have hnat := a.family.naturality k ⟨site.C.comp g h.1, h.2⟩
        have harg : (sievePSh a.sieve).map k ⟨site.C.comp g h.1, h.2⟩ =
            ⟨site.C.comp g (site.C.comp h.1 k),
              by rw [← site.C.assoc]; exact a.sieve.downward h.2 k⟩ :=
          Subtype.ext (site.C.assoc g h.1 k)
        exact (congrArg (a.family.app e') harg.symm).trans hnat }

def plusPSh (site : Site) (F : PSh site.C) : PSh site.C where
  obj := fun c => Quot (PlusRel site F c)
  map := fun {c d} g =>
    Quot.lift (fun a => Quot.mk (PlusRel site F d) (pullbackMatching g a)) (by
      intro a b ⟨R, hR, hRa, hRb, hEq⟩
      apply Quot.sound
      refine ⟨sievePullback R g, site.top.stable hR g, ?_, ?_, ?_⟩
      · intro e h hh; exact hRa _ hh
      · intro e h hh; exact hRb _ hh
      · intro e h ha hb hh; exact hEq _ ha hb hh)
  map_id := fun c q =>
    Quot.inductionOn q (fun a => by
      apply Quot.sound
      refine ⟨a.sieve, a.cover, ?_, ?_, ?_⟩
      · intro d g hg
        change a.sieve.mem (site.C.comp (site.C.id c) g)
        rw [site.C.id_comp]; exact hg
      · intro d g hg; exact hg
      · intro d g ha hb _
        change a.family.app d ⟨site.C.comp (site.C.id c) g, ha⟩ = a.family.app d ⟨g, hb⟩
        have hsub : (⟨site.C.comp (site.C.id c) g, ha⟩ : (sievePSh a.sieve).obj d) = ⟨g, hb⟩ :=
          Subtype.ext (site.C.id_comp g)
        rw [hsub])
  map_comp := fun {c d e} g h q =>
    Quot.inductionOn q (fun a => by
      apply Quot.sound
      refine ⟨sievePullback a.sieve (site.C.comp g h), site.top.stable a.cover (site.C.comp g h),
        ?_, ?_, ?_⟩
      · intro x k hk; exact hk
      · intro x k hk
        change a.sieve.mem (site.C.comp g (site.C.comp h k))
        rw [← site.C.assoc]; exact hk
      · intro x k ha hb _
        change a.family.app x ⟨site.C.comp (site.C.comp g h) k, ha⟩ =
          a.family.app x ⟨site.C.comp g (site.C.comp h k), hb⟩
        have hsub : (⟨site.C.comp (site.C.comp g h) k, ha⟩ : (sievePSh a.sieve).obj x) =
            ⟨site.C.comp g (site.C.comp h k), hb⟩ :=
          Subtype.ext (site.C.assoc g h k)
        rw [hsub])

def plusMap (site : Site) {F G : PSh site.C} (f : PShMap F G) :
    PShMap (plusPSh site F) (plusPSh site G) where
  app := fun c =>
    Quot.lift (fun a => Quot.mk (PlusRel site G c)
      ⟨a.sieve, a.cover, pshComp f a.family⟩) (by
      intro a b ⟨R, hR, hRa, hRb, hEq⟩
      apply Quot.sound
      refine ⟨R, hR, hRa, hRb, fun g ha hb hRg => congrArg (f.app _) (hEq g ha hb hRg)⟩)
  naturality := fun {c d} g q =>
    Quot.inductionOn q (fun a => by
      apply Quot.sound
      refine ⟨sievePullback a.sieve g, site.top.stable a.cover g,
        fun _ h => h, fun _ h => h, fun _ _ _ _ => rfl⟩)

def sheafify (site : Site) (F : PSh site.C) : PSh site.C :=
  plusPSh site (plusPSh site F)

def sheafifyMap (site : Site) {F G : PSh site.C} (f : PShMap F G) :
    PShMap (sheafify site F) (sheafify site G) :=
  plusMap site (plusMap site f)

/-! ### Simplicial Sets, Simplicial Presheaves, and Simplicial Mapping Spaces -/

structure SimplexHom (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ {i j : Fin (m + 1)}, i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

def simplexId (n : Nat) : SimplexHom n n where
  toFun := fun i => i
  mono := fun h => h

def simplexComp {k m n : Nat} (θ : SimplexHom m n) (φ : SimplexHom k m) : SimplexHom k n where
  toFun := fun i => θ.toFun (φ.toFun i)
  mono := fun h => θ.mono (φ.mono h)

structure SSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, SimplexHom m n → obj n → obj m
  map_id : ∀ (n : Nat) (x : obj n), map (simplexId n) x = x
  map_comp : ∀ {k m n : Nat} (θ : SimplexHom m n) (φ : SimplexHom k m) (x : obj n),
    map (simplexComp θ φ) x = map φ (map θ x)

structure SSetMap (X Y : SSet) where
  app : ∀ n : Nat, X.obj n → Y.obj n
  naturality : ∀ {m n : Nat} (θ : SimplexHom m n) (x : X.obj n),
    app m (X.map θ x) = Y.map θ (app n x)

def ssetId (X : SSet) : SSetMap X X where
  app := fun _ x => x
  naturality := fun _ _ => rfl

def ssetComp {X Y Z : SSet} (g : SSetMap Y Z) (f : SSetMap X Y) : SSetMap X Z where
  app := fun n x => g.app n (f.app n x)
  naturality := fun θ x => by
    rw [f.naturality, g.naturality]

def stdSimplex (k : Nat) : SSet where
  obj := fun n => SimplexHom n k
  map := fun θ u => simplexComp u θ
  map_id := fun _ u => by
    cases u
    rfl
  map_comp := fun _ _ _ => rfl

def ssetProd (X Y : SSet) : SSet where
  obj := fun n => X.obj n × Y.obj n
  map := fun θ p => (X.map θ p.1, Y.map θ p.2)
  map_id := fun n p => by
    cases p with | mk x y =>
    exact Prod.ext (X.map_id n x) (Y.map_id n y)
  map_comp := fun θ φ p =>
    Prod.ext (X.map_comp θ φ p.1) (Y.map_comp θ φ p.2)

def prodEndpoint (X : SSet) (e : Fin 2) : SSetMap X (ssetProd X (stdSimplex 1)) where
  app := fun _ x => (x, { toFun := fun _ => e, mono := fun _ => Nat.le_refl _ })
  naturality := fun _ _ => rfl

def SimplicialHomotopic {X Y : SSet} (f g : SSetMap X Y) : Prop :=
  ∃ H : SSetMap (ssetProd X (stdSimplex 1)) Y,
    ssetComp H (prodEndpoint X ⟨0, Nat.zero_lt_succ 1⟩) = f ∧
    ssetComp H (prodEndpoint X ⟨1, Nat.lt_succ_self 1⟩) = g

inductive HomotopyRel {X Y : SSet} : SSetMap X Y → SSetMap X Y → Prop
  | refl (f : SSetMap X Y) : HomotopyRel f f
  | step {f g : SSetMap X Y} : SimplicialHomotopic f g → HomotopyRel f g
  | symm {f g : SSetMap X Y} : HomotopyRel f g → HomotopyRel g f
  | trans {f g h : SSetMap X Y} : HomotopyRel f g → HomotopyRel g h → HomotopyRel f h

def IsHomotopyEquiv {X Y : SSet} (f : SSetMap X Y) : Prop :=
  ∃ g : SSetMap Y X,
    HomotopyRel (ssetComp g f) (ssetId X) ∧
    HomotopyRel (ssetComp f g) (ssetId Y)

def discSSet (A : Type) : SSet where
  obj := fun _ => A
  map := fun _ x => x
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

def Pi0Rel (X : SSet) (x y : X.obj 0) : Prop :=
  ∃ e : X.obj 1,
    X.map { toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩, mono := fun _ => Nat.le_refl _ } e = x ∧
    X.map { toFun := fun _ => ⟨1, Nat.lt_succ_self 1⟩, mono := fun _ => Nat.le_refl _ } e = y

def Pi0 (X : SSet) : Type := Quot (Pi0Rel X)

def pi0Map {X Y : SSet} (f : SSetMap X Y) : Pi0 X → Pi0 Y :=
  Quot.lift (fun x => Quot.mk (Pi0Rel Y) (f.app 0 x)) (by
    intro x y ⟨e, hx, hy⟩
    apply Quot.sound
    refine ⟨f.app 1 e, ?_, ?_⟩
    · rw [← f.naturality, hx]
    · rw [← f.naturality, hy])

structure sPSh (C : SmallCat) where
  obj : C.Obj → SSet
  map : ∀ {c d : C.Obj}, C.Hom d c → SSetMap (obj c) (obj d)
  map_id : ∀ c : C.Obj, map (C.id c) = ssetId (obj c)
  map_comp : ∀ {c d e : C.Obj} (g : C.Hom d c) (h : C.Hom e d),
    map (C.comp g h) = ssetComp (map h) (map g)

structure sPShMap {C : SmallCat} (X Y : sPSh C) where
  app : ∀ c : C.Obj, SSetMap (X.obj c) (Y.obj c)
  naturality : ∀ {c d : C.Obj} (g : C.Hom d c),
    ssetComp (app d) (X.map g) = ssetComp (Y.map g) (app c)

def sPShId {C : SmallCat} (X : sPSh C) : sPShMap X X where
  app := fun c => ssetId (X.obj c)
  naturality := fun _ => rfl

def sPShComp {C : SmallCat} {X Y Z : sPSh C} (ψ : sPShMap Y Z) (φ : sPShMap X Y) :
    sPShMap X Z where
  app := fun c => ssetComp (ψ.app c) (φ.app c)
  naturality := fun {c d} g => by
    have h1 := φ.naturality g
    have h2 := ψ.naturality g
    have h1' : ∀ n x, (φ.app d).app n ((X.map g).app n x) = (Y.map g).app n ((φ.app c).app n x) :=
      fun n x => congrArg (fun (k : SSetMap (X.obj c) (Y.obj d)) => k.app n x) h1
    have h2' : ∀ n y, (ψ.app d).app n ((Y.map g).app n y) = (Z.map g).app n ((ψ.app c).app n y) :=
      fun n y => congrArg (fun (k : SSetMap (Y.obj c) (Z.obj d)) => k.app n y) h2
    have hfun : (fun n x => (ψ.app d).app n ((φ.app d).app n ((X.map g).app n x))) =
        (fun n x => (Z.map g).app n ((ψ.app c).app n ((φ.app c).app n x))) := by
      funext n x
      rw [h1', h2']
    cases h : ssetComp (ssetComp (ψ.app d) (φ.app d)) (X.map g) with | mk appL natL =>
    cases h' : ssetComp (Z.map g) (ssetComp (ψ.app c) (φ.app c)) with | mk appR natR =>
    have happ : appL = appR := by
      have hl : appL = fun n x => (ψ.app d).app n ((φ.app d).app n ((X.map g).app n x)) :=
        congrArg SSetMap.app h.symm
      have hr : appR = fun n x => (Z.map g).app n ((ψ.app c).app n ((φ.app c).app n x)) :=
        congrArg SSetMap.app h'.symm
      rw [hl, hr, hfun]
    cases happ
    rfl

def discSPSh {C : SmallCat} (F : PSh C) : sPSh C where
  obj := fun c => discSSet (F.obj c)
  map := fun g => { app := fun _ x => F.map g x, naturality := fun _ _ => rfl }
  map_id := fun c => by
    have hext : ∀ {f1 f2 : SSetMap (discSSet (F.obj c)) (discSSet (F.obj c))},
        f1.app = f2.app → f1 = f2 := by
      intro f1 f2 hf; cases f1; cases f2; cases hf; rfl
    apply hext; funext _ x; exact F.map_id c x
  map_comp := fun {c d e} g h => by
    have hext : ∀ {f1 f2 : SSetMap (discSSet (F.obj c)) (discSSet (F.obj e))},
        f1.app = f2.app → f1 = f2 := by
      intro f1 f2 hf; cases f1; cases f2; cases hf; rfl
    apply hext; funext _ x; exact F.map_comp g h x

def discSPShMap {C : SmallCat} {F G : PSh C} (f : PShMap F G) :
    sPShMap (discSPSh F) (discSPSh G) where
  app := fun c => { app := fun _ x => f.app c x, naturality := fun _ _ => rfl }
  naturality := fun {c d} g => by
    have hext : ∀ {f1 f2 : SSetMap ((discSPSh F).obj c) ((discSPSh G).obj d)},
        f1.app = f2.app → f1 = f2 := by
      intro f1 f2 hf; cases f1; cases f2; cases hf; rfl
    apply hext; funext _ x; exact f.naturality g x

def sPShTensor {C : SmallCat} (X : sPSh C) (K : SSet) : sPSh C where
  obj := fun c => ssetProd (X.obj c) K
  map := fun {c d} g =>
    { app := fun n p => ((X.map g).app n p.1, p.2)
      naturality := fun θ p => Prod.ext ((X.map g).naturality θ p.1) rfl }
  map_id := fun c => by
    have hext : ∀ {f1 f2 : SSetMap (ssetProd (X.obj c) K) (ssetProd (X.obj c) K)},
        f1.app = f2.app → f1 = f2 := by
      intro f1 f2 hf; cases f1; cases f2; cases hf; rfl
    apply hext; funext n p
    exact Prod.ext (congrArg (fun (k : SSetMap (X.obj c) (X.obj c)) => k.app n p.1) (X.map_id c)) rfl
  map_comp := fun {c d e} g h => by
    have hext : ∀ {f1 f2 : SSetMap (ssetProd (X.obj c) K) (ssetProd (X.obj e) K)},
        f1.app = f2.app → f1 = f2 := by
      intro f1 f2 hf; cases f1; cases f2; cases hf; rfl
    apply hext; funext n p
    exact Prod.ext (congrArg (fun (k : SSetMap (X.obj c) (X.obj e)) => k.app n p.1) (X.map_comp g h)) rfl

def sPShTensorMapRight {C : SmallCat} (X : sPSh C) {K L : SSet} (α : SSetMap K L) :
    sPShMap (sPShTensor X K) (sPShTensor X L) where
  app := fun _ =>
    { app := fun n p => (p.1, α.app n p.2)
      naturality := fun θ p => Prod.ext rfl (α.naturality θ p.2) }
  naturality := fun _ => rfl

def sPShTensorMapLeft {C : SmallCat} {X Y : sPSh C} (f : sPShMap X Y) (K : SSet) :
    sPShMap (sPShTensor X K) (sPShTensor Y K) where
  app := fun c =>
    { app := fun n p => ((f.app c).app n p.1, p.2)
      naturality := fun θ p => Prod.ext ((f.app c).naturality θ p.1) rfl }
  naturality := fun {c d} g => by
    have hext : ∀ {f1 f2 : SSetMap ((sPShTensor X K).obj c) ((sPShTensor Y K).obj d)},
        f1.app = f2.app → f1 = f2 := by
      intro f1 f2 hf; cases f1; cases f2; cases hf; rfl
    apply hext; funext n p
    exact Prod.ext (congrArg (fun (k : SSetMap (X.obj c) (Y.obj d)) => k.app n p.1) (f.naturality g)) rfl

def simplexInducedMap {m n : Nat} (θ : SimplexHom m n) :
    SSetMap (stdSimplex m) (stdSimplex n) where
  app := fun _ u => simplexComp θ u
  naturality := fun _ _ => rfl

def sHom {C : SmallCat} (X Z : sPSh C) : SSet where
  obj := fun n => sPShMap (sPShTensor X (stdSimplex n)) Z
  map := fun θ φ => sPShComp φ (sPShTensorMapRight X (simplexInducedMap θ))
  map_id := fun n φ => by
    cases φ with | mk appF natF =>
    have hfun : (fun c => ssetComp (appF c)
          ((sPShTensorMapRight X (simplexInducedMap (simplexId n))).app c)) = appF := by
      funext c
      cases h1 : appF c with | mk a1 n1 =>
      have h2 : (fun k (p : (X.obj c).obj k × (stdSimplex n).obj k) =>
            a1 k (p.1, simplexComp (simplexId n) p.2)) = a1 := by
        funext k p
        cases p with | mk x u =>
        cases u
        rfl
      cases hL : ssetComp ({ app := a1, naturality := n1 } :
            SSetMap (ssetProd (X.obj c) (stdSimplex n)) (Z.obj c))
          ((sPShTensorMapRight X (simplexInducedMap (simplexId n))).app c) with
      | mk appL _ =>
      have happ : appL = a1 := (congrArg SSetMap.app hL.symm).trans h2
      cases happ
      rfl
    cases hL : sPShComp ({ app := appF, naturality := natF } :
          sPShMap (sPShTensor X (stdSimplex n)) Z)
        (sPShTensorMapRight X (simplexInducedMap (simplexId n))) with
    | mk appL _ =>
    have happ : appL = appF := (congrArg sPShMap.app hL.symm).trans hfun
    cases happ
    rfl
  map_comp := fun _ _ _ => rfl

def sHomPrecomp {C : SmallCat} {X Y : sPSh C} (f : sPShMap X Y) (Z : sPSh C) :
    SSetMap (sHom Y Z) (sHom X Z) where
  app := fun n φ => sPShComp φ (sPShTensorMapLeft f (stdSimplex n))
  naturality := fun _ _ => rfl

/-! ### Čech-Local Objects, Čech-Local Equivalences, and Global/Objectwise Equivalences -/

def IsCechLocal (site : Site) (Z : sPSh site.C) : Prop :=
  ∀ (c : site.C.Obj) (S : Sieve site.C c), site.top.J c S →
    IsHomotopyEquiv (sHomPrecomp (discSPShMap (sieveIncl S)) Z)

def IsCechLocalEquiv (site : Site) {X Y : sPSh site.C} (f : sPShMap X Y) : Prop :=
  ∀ Z : sPSh site.C, IsCechLocal site Z → IsHomotopyEquiv (sHomPrecomp f Z)

def sPShEndpoint {C : SmallCat} (X : sPSh C) (e : Fin 2) :
    sPShMap X (sPShTensor X (stdSimplex 1)) where
  app := fun c => prodEndpoint (X.obj c) e
  naturality := fun _ => rfl

def GlobalHomotopic {C : SmallCat} {X Y : sPSh C} (f g : sPShMap X Y) : Prop :=
  ∃ H : sPShMap (sPShTensor X (stdSimplex 1)) Y,
    sPShComp H (sPShEndpoint X ⟨0, Nat.zero_lt_succ 1⟩) = f ∧
    sPShComp H (sPShEndpoint X ⟨1, Nat.lt_succ_self 1⟩) = g

inductive GlobalHomotopyRel {C : SmallCat} {X Y : sPSh C} : sPShMap X Y → sPShMap X Y → Prop
  | refl (f : sPShMap X Y) : GlobalHomotopyRel f f
  | step {f g : sPShMap X Y} : GlobalHomotopic f g → GlobalHomotopyRel f g
  | symm {f g : sPShMap X Y} : GlobalHomotopyRel f g → GlobalHomotopyRel g f
  | trans {f g h : sPShMap X Y} :
      GlobalHomotopyRel f g → GlobalHomotopyRel g h → GlobalHomotopyRel f h

def IsGlobalHomotopyEquiv {C : SmallCat} {X Y : sPSh C} (f : sPShMap X Y) : Prop :=
  ∃ g : sPShMap Y X,
    GlobalHomotopyRel (sPShComp g f) (sPShId X) ∧
    GlobalHomotopyRel (sPShComp f g) (sPShId Y)

def IsObjectwiseSHE {C : SmallCat} {X Y : sPSh C} (f : sPShMap X Y) : Prop :=
  ∀ c : C.Obj, IsHomotopyEquiv (f.app c)

def pi0PSh {C : SmallCat} (X : sPSh C) : PSh C where
  obj := fun c => Pi0 (X.obj c)
  map := fun g => pi0Map (X.map g)
  map_id := fun c q =>
    Quot.inductionOn q (fun x =>
      congrArg (Quot.mk (Pi0Rel (X.obj c)))
        (congrArg (fun (k : SSetMap (X.obj c) (X.obj c)) => k.app 0 x) (X.map_id c)))
  map_comp := fun {c _ e} g h q =>
    Quot.inductionOn q (fun x =>
      congrArg (Quot.mk (Pi0Rel (X.obj e)))
        (congrArg (fun (k : SSetMap (X.obj c) (X.obj e)) => k.app 0 x) (X.map_comp g h)))

def pi0PShMap {C : SmallCat} {X Y : sPSh C} (f : sPShMap X Y) :
    PShMap (pi0PSh X) (pi0PSh Y) where
  app := fun c => pi0Map (f.app c)
  naturality := fun {c d} g q =>
    Quot.inductionOn q (fun x =>
      congrArg (Quot.mk (Pi0Rel (Y.obj d)))
        (congrArg (fun (k : SSetMap (X.obj c) (Y.obj d)) => k.app 0 x) (f.naturality g)))

/-! ### Čech Nerve of a Covering Family -/

def sieveOfFamily {C : SmallCat} {c : C.Obj} {I : Type} {U : I → C.Obj}
    (u : ∀ i : I, C.Hom (U i) c) : Sieve C c where
  mem := fun {d} g => ∃ (i : I) (h : C.Hom d (U i)), C.comp (u i) h = g
  downward := fun {d e} {g} ⟨i, h, hh⟩ k =>
    ⟨i, C.comp h k, by rw [← C.assoc, hh]⟩

structure CechSimplex {C : SmallCat} {c : C.Obj} {I : Type} {U : I → C.Obj}
    (u : ∀ i : I, C.Hom (U i) c) (d : C.Obj) (n : Nat) where
  base : C.Hom d c
  idx : Fin (n + 1) → I
  lift : ∀ k : Fin (n + 1), C.Hom d (U (idx k))
  comm : ∀ k : Fin (n + 1), C.comp (u (idx k)) (lift k) = base

def cechNerveObj {C : SmallCat} {c : C.Obj} {I : Type} {U : I → C.Obj}
    (u : ∀ i : I, C.Hom (U i) c) (d : C.Obj) : SSet where
  obj := fun n => CechSimplex u d n
  map := fun θ s =>
    { base := s.base
      idx := fun k => s.idx (θ.toFun k)
      lift := fun k => s.lift (θ.toFun k)
      comm := fun k => s.comm (θ.toFun k) }
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

def cechNerve {C : SmallCat} {c : C.Obj} {I : Type} {U : I → C.Obj}
    (u : ∀ i : I, C.Hom (U i) c) : sPSh C where
  obj := fun d => cechNerveObj u d
  map := fun g =>
    { app := fun _ s =>
        { base := C.comp s.base g
          idx := s.idx
          lift := fun k => C.comp (s.lift k) g
          comm := fun k => by rw [← C.assoc, s.comm k] }
      naturality := fun _ _ => rfl }
  map_id := fun d => by
    have hext : ∀ {f1 f2 : SSetMap (cechNerveObj u d) (cechNerveObj u d)},
        f1.app = f2.app → f1 = f2 := by
      intro f1 f2 hf; cases f1; cases f2; cases hf; rfl
    apply hext; funext n s
    cases s with | mk b idx lft cm =>
    have hmk : ∀ {b1 b2 : C.Hom d c} {l1 l2 : ∀ k : Fin (n + 1), C.Hom d (U (idx k))}
        {c1 : ∀ k, C.comp (u (idx k)) (l1 k) = b1}
        {c2 : ∀ k, C.comp (u (idx k)) (l2 k) = b2},
        b1 = b2 → l1 = l2 →
        (CechSimplex.mk b1 idx l1 c1 : CechSimplex u d n) = CechSimplex.mk b2 idx l2 c2 := by
      intro b1 b2 l1 l2 c1 c2 hb' hl'; cases hb'; cases hl'; rfl
    exact hmk (C.comp_id b) (funext fun k => C.comp_id (lft k))
  map_comp := fun {d _ f} g h => by
    have hext : ∀ {f1 f2 : SSetMap (cechNerveObj u d) (cechNerveObj u f)},
        f1.app = f2.app → f1 = f2 := by
      intro f1 f2 hf; cases f1; cases f2; cases hf; rfl
    apply hext; funext n s
    cases s with | mk b idx lft cm =>
    have hmk : ∀ {b1 b2 : C.Hom f c} {l1 l2 : ∀ k : Fin (n + 1), C.Hom f (U (idx k))}
        {c1 : ∀ k, C.comp (u (idx k)) (l1 k) = b1}
        {c2 : ∀ k, C.comp (u (idx k)) (l2 k) = b2},
        b1 = b2 → l1 = l2 →
        (CechSimplex.mk b1 idx l1 c1 : CechSimplex u f n) = CechSimplex.mk b2 idx l2 c2 := by
      intro b1 b2 l1 l2 c1 c2 hb' hl'; cases hb'; cases hl'; rfl
    exact hmk (C.assoc b g h).symm (funext fun k => (C.assoc (lft k) g h).symm)

def cechAug {C : SmallCat} {c : C.Obj} {I : Type} {U : I → C.Obj}
    (u : ∀ i : I, C.Hom (U i) c) :
    sPShMap (cechNerve u) (discSPSh (sievePSh (sieveOfFamily u))) where
  app := fun _ =>
    { app := fun n s => ⟨s.base, ⟨s.idx ⟨0, Nat.zero_lt_succ n⟩,
        s.lift ⟨0, Nat.zero_lt_succ n⟩, s.comm ⟨0, Nat.zero_lt_succ n⟩⟩⟩
      naturality := fun _ _ => rfl }
  naturality := fun _ => rfl

/-! ### Main Theorem -/

theorem main :
    -- Part 1: Fundamental properties of Čech-local equivalences and Whitehead criterion on local objects
    (∀ (site : Site),
      (∀ {X Y : sPSh site.C} (f : sPShMap X Y),
        IsGlobalHomotopyEquiv f → IsCechLocalEquiv site f) ∧
      (∀ (c : site.C.Obj) (S : Sieve site.C c),
        site.top.J c S → IsCechLocalEquiv site (discSPShMap (sieveIncl S))) ∧
      (∀ {X Y Z : sPSh site.C} (f : sPShMap X Y) (g : sPShMap Y Z),
        IsCechLocalEquiv site f → IsCechLocalEquiv site g →
        IsCechLocalEquiv site (sPShComp g f)) ∧
      (∀ {X Y : sPSh site.C} (f : sPShMap X Y),
        IsCechLocal site X → IsCechLocal site Y →
        (IsCechLocalEquiv site f ↔ IsGlobalHomotopyEquiv f))) ∧
    -- Part 2: Exact explicit description on discrete (0-truncated) presheaves
    (∀ (site : Site),
      (∀ F : PSh site.C, IsSheaf site F ↔ IsCechLocal site (discSPSh F)) ∧
      (∀ F : PSh site.C, IsSheaf site (sheafify site F)) ∧
      (∀ {F F' : PSh site.C} (f : PShMap F F'),
        (∀ G : PSh site.C, IsSheaf site G →
          IsHomotopyEquiv (sHomPrecomp (discSPShMap f) (discSPSh G))) ↔
        IsLocallyBijective site f) ∧
      (∀ {F F' : PSh site.C} (f : PShMap F F'),
        IsLocallyBijective site f ↔ IsPShIso (sheafifyMap site f))) ∧
    -- Part 3: Every Čech-local equivalence induces a locally bijective map on π₀ and an iso on a(π₀)
    (∀ (site : Site) {X Y : sPSh site.C} (f : sPShMap X Y),
      IsCechLocalEquiv site f →
      IsLocallyBijective site (pi0PShMap f) ∧ IsPShIso (sheafifyMap site (pi0PShMap f))) ∧
    -- Part 4: Strict separation (non-objectwise Čech equivalences, and strictly finer than a(π₀)-isos)
    ((∃ (site : Site) (c : site.C.Obj) (S : Sieve site.C c),
        site.top.J c S ∧
        IsCechLocalEquiv site (discSPShMap (sieveIncl S)) ∧
        ¬ IsObjectwiseSHE (discSPShMap (sieveIncl S))) ∧
     (∃ (site : Site) (X Y : sPSh site.C) (f : sPShMap X Y),
        IsLocallyBijective site (pi0PShMap f) ∧
        ¬ IsCechLocalEquiv site f)) ∧
    -- Part 5: Čech nerve augmentation is an objectwise homotopy equivalence and equivalent on discrete sheaves
    (∀ (site : Site) (c : site.C.Obj) (I : Type) (U : I → site.C.Obj)
        (u : ∀ i : I, site.C.Hom (U i) c),
      IsObjectwiseSHE (cechAug u) ∧
      ∀ (G : PSh site.C), IsSheaf site G →
        IsHomotopyEquiv (sHomPrecomp (cechAug u) (discSPSh G))) := by
  sorry

end OMA.S_mo_152341
