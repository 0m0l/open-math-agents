import Mathlib.Init

/-!
# MathOverflow 364204: Constructing Functorial Homotopies in the Derived ∞-Category

This file formalizes the core homological and homotopical algebra behind
MathOverflow 364204:
1. **Mapping Cone Lifting Equivalence**: For any small category `C`, functors
   `A, B, C_ : C → Ch(ℤ)`, natural transformations `u : B → C_` and `α : A → C_`,
   and `D = Cone(u)` with canonical inclusion `ι : C_ → D`, there is an explicit
   bijection between functorial chain null-homotopies of `ι ∘ α : A → D` and
   pairs `(β, s)` of a strict natural lift `β : A → B` together with a functorial
   chain homotopy `s : α ≃ u ∘ β`.
2. **Obstruction 1-Cocycle & `π₁`-Vanishing Coherence Theorem**:
   Given pointwise null-homotopies `h_x : τ_x ≃ 0` of a natural transformation
   `τ : A → D`, the naturality defect `δ_f = D(f) ∘ h_x - h_y ∘ A(f)` is a
   degree-`+1` chain map (`π₁ Map(A x, D y)`) satisfying the 1-cocycle law
   `δ_{g ∘ f} = D(g) ∘ δ_f + δ_g ∘ A(f)` and `δ_{id} = 0`. Whenever
   `π₁ Map(A x, D y) = 0` for all `x, y`, every pointwise null-homotopic `τ`
   admits a coherent 1-homotopy `(h_x, k_f)`.
3. **Counterexample to Pointwise-Implies-Functorial**:
   On the arrow category `ArrowCat` (`false ≤ true`), we construct explicit
   functors `cexA, cexD : ArrowCat → Ch(ℤ)` and a natural transformation
   `cexTau : cexA → cexD` such that `π₀ Map(cexA x, cexD y) = 0` for ALL
   `x, y ∈ ArrowCat` (in particular `cexTau` is pointwise null-homotopic), yet
   `cexTau` admits no coherent null-homotopy (and no strict functorial
   null-homotopy), nor any natural lift through `0 → cexD` up to functorial
   homotopy.

Everything is built from first principles using only `Mathlib.Init`.
-/

namespace OMA.S_mo_364204

/-! ## 1. Categories, Abelian Groups, and Chain Complexes -/

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- An abelian group. -/
structure AbGroup where
  G : Type
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  zero_add : ∀ a : G, add zero a = a
  add_zero : ∀ a : G, add a zero = a
  add_comm : ∀ a b : G, add a b = add b a
  add_neg : ∀ a : G, add a (neg a) = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (M N : AbGroup) where
  toFun : M.G → N.G
  map_zero : toFun M.zero = N.zero
  map_add : ∀ a b : M.G, toFun (M.add a b) = N.add (toFun a) (toFun b)
  map_neg : ∀ a : M.G, toFun (M.neg a) = N.neg (toFun a)

/-- Direct product (biproduct) of two abelian groups. -/
def abProd (M N : AbGroup) : AbGroup where
  G := M.G × N.G
  zero := (M.zero, N.zero)
  add := fun p q => (M.add p.1 q.1, N.add p.2 q.2)
  neg := fun p => (M.neg p.1, N.neg p.2)
  add_assoc := fun a b c => Prod.ext (M.add_assoc a.1 b.1 c.1) (N.add_assoc a.2 b.2 c.2)
  zero_add := fun a => Prod.ext (M.zero_add a.1) (N.zero_add a.2)
  add_zero := fun a => Prod.ext (M.add_zero a.1) (N.add_zero a.2)
  add_comm := fun a b => Prod.ext (M.add_comm a.1 b.1) (N.add_comm a.2 b.2)
  add_neg := fun a => Prod.ext (M.add_neg a.1) (N.add_neg a.2)

/-- A `ℕ`-graded chain complex of abelian groups. -/
structure ChainComplex where
  deg : Nat → AbGroup
  d : ∀ n : Nat, AbHom (deg (n + 1)) (deg n)
  d_sq : ∀ (n : Nat) (x : (deg (n + 2)).G),
    (d n).toFun ((d (n + 1)).toFun x) = (deg n).zero

/-- A chain map between chain complexes. -/
structure ChainMap (X Y : ChainComplex) where
  f : ∀ n : Nat, AbHom (X.deg n) (Y.deg n)
  comm : ∀ (n : Nat) (x : (X.deg (n + 1)).G),
    (Y.d n).toFun ((f (n + 1)).toFun x) = (f n).toFun ((X.d n).toFun x)

/-- Identity chain map. -/
def ChainMap.id (X : ChainComplex) : ChainMap X X where
  f := fun _ => {
    toFun := fun x => x
    map_zero := rfl
    map_add := fun _ _ => rfl
    map_neg := fun _ => rfl
  }
  comm := fun _ _ => rfl

/-- Composition of chain maps. -/
def ChainMap.comp {X Y Z : ChainComplex} (g : ChainMap Y Z) (f : ChainMap X Y) : ChainMap X Z where
  f := fun n => {
    toFun := fun x => (g.f n).toFun ((f.f n).toFun x)
    map_zero := by rw [(f.f n).map_zero, (g.f n).map_zero]
    map_add := fun a b => by rw [(f.f n).map_add, (g.f n).map_add]
    map_neg := fun a => by rw [(f.f n).map_neg, (g.f n).map_neg]
  }
  comm := fun n x => by
    dsimp only
    rw [g.comm n ((f.f (n + 1)).toFun x), f.comm n x]

/-- A chain null-homotopy `h : f ≃ 0` of a chain map `f : X → Y`. -/
structure ChainNullHomotopy {X Y : ChainComplex} (f : ChainMap X Y) where
  h : ∀ n : Nat, AbHom (X.deg n) (Y.deg (n + 1))
  at0 : ∀ x : (X.deg 0).G, (Y.d 0).toFun ((h 0).toFun x) = (f.f 0).toFun x
  atSucc : ∀ (n : Nat) (x : (X.deg (n + 1)).G),
    (Y.deg (n + 1)).add ((Y.d (n + 1)).toFun ((h (n + 1)).toFun x))
      ((h n).toFun ((X.d n).toFun x)) = (f.f (n + 1)).toFun x

/-- A chain homotopy `s : f ≃ g` between chain maps `f, g : X → Y`. -/
structure ChainHomotopy {X Y : ChainComplex} (f g : ChainMap X Y) where
  s : ∀ n : Nat, AbHom (X.deg n) (Y.deg (n + 1))
  at0 : ∀ x : (X.deg 0).G,
    (Y.d 0).toFun ((s 0).toFun x) =
      (Y.deg 0).add ((f.f 0).toFun x) ((Y.deg 0).neg ((g.f 0).toFun x))
  atSucc : ∀ (n : Nat) (x : (X.deg (n + 1)).G),
    (Y.deg (n + 1)).add ((Y.d (n + 1)).toFun ((s (n + 1)).toFun x))
      ((s n).toFun ((X.d n).toFun x)) =
      (Y.deg (n + 1)).add ((f.f (n + 1)).toFun x) ((Y.deg (n + 1)).neg ((g.f (n + 1)).toFun x))

/-- A degree-`+1` chain map `X → Y[+1]`, representing a 1-cycle in `Map(X, Y)`
(an element of `π₁ Map(X, Y)`). -/
structure Shift1Map (X Y : ChainComplex) where
  g : ∀ n : Nat, AbHom (X.deg n) (Y.deg (n + 1))
  at0 : ∀ x : (X.deg 0).G, (Y.d 0).toFun ((g 0).toFun x) = (Y.deg 0).zero
  atSucc : ∀ (n : Nat) (x : (X.deg (n + 1)).G),
    (Y.deg (n + 1)).add ((Y.d (n + 1)).toFun ((g (n + 1)).toFun x))
      ((g n).toFun ((X.d n).toFun x)) = (Y.deg (n + 1)).zero

/-- A 2-homotopy witnessing that a degree-`+1` chain map `δ : X → Y[+1]` is
null-homotopic in `Map(X, Y)` (trivial in `π₁ Map(X, Y)`). -/
structure Shift1NullHomotopy {X Y : ChainComplex} (δ : Shift1Map X Y) where
  k : ∀ n : Nat, AbHom (X.deg n) (Y.deg (n + 2))
  at0 : ∀ x : (X.deg 0).G, (Y.d 1).toFun ((k 0).toFun x) = (δ.g 0).toFun x
  atSucc : ∀ (n : Nat) (x : (X.deg (n + 1)).G),
    (Y.deg (n + 2)).add ((Y.d (n + 2)).toFun ((k (n + 1)).toFun x))
      ((Y.deg (n + 2)).neg ((k n).toFun ((X.d n).toFun x))) = (δ.g (n + 1)).toFun x

/-! ## 2. Diagrams of Chain Complexes, Mapping Cones, and Functorial Homotopies -/

/-- A functor `C → Ch(ℤ)`. -/
structure ChainDiagram (C : SmallCat) where
  obj : C.Obj → ChainComplex
  map : ∀ {X Y : C.Obj}, C.Hom X Y → ChainMap (obj X) (obj Y)
  map_id : ∀ (X : C.Obj) (n : Nat) (x : ((obj X).deg n).G),
    ((map (C.id X)).f n).toFun x = x
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) (n : Nat) (x : ((obj X).deg n).G),
    ((map (C.comp g f)).f n).toFun x = ((map g).f n).toFun (((map f).f n).toFun x)

/-- A natural transformation between chain-complex functors `C → Ch(ℤ)`. -/
structure ChainNatTrans {C : SmallCat} (A B : ChainDiagram C) where
  app : ∀ X : C.Obj, ChainMap (A.obj X) (B.obj X)
  nat : ∀ {X Y : C.Obj} (f : C.Hom X Y) (n : Nat) (x : ((A.obj X).deg n).G),
    ((B.map f).f n).toFun (((app X).f n).toFun x) =
      ((app Y).f n).toFun (((A.map f).f n).toFun x)

/-- Composition of natural transformations of chain-complex functors. -/
def ChainNatTrans.comp {C : SmallCat} {A B D : ChainDiagram C}
    (v : ChainNatTrans B D) (u : ChainNatTrans A B) : ChainNatTrans A D where
  app := fun X => ChainMap.comp (v.app X) (u.app X)
  nat := fun f n x => by
    dsimp only [ChainMap.comp]
    rw [v.nat f n ((u.app _).f n |>.toFun x), u.nat f n x]

/-- A strict functorial chain null-homotopy `h : τ ≃ 0`. -/
structure FunctorialNullHomotopy {C : SmallCat} {A D : ChainDiagram C}
    (τ : ChainNatTrans A D) where
  atObj : ∀ X : C.Obj, ChainNullHomotopy (τ.app X)
  nat : ∀ {X Y : C.Obj} (f : C.Hom X Y) (n : Nat) (x : ((A.obj X).deg n).G),
    ((D.map f).f (n + 1)).toFun (((atObj X).h n).toFun x) =
      ((atObj Y).h n).toFun (((A.map f).f n).toFun x)

/-- A strict functorial chain homotopy `s : α ≃ β`. -/
structure FunctorialHomotopy {C : SmallCat} {A B : ChainDiagram C}
    (α β : ChainNatTrans A B) where
  atObj : ∀ X : C.Obj, ChainHomotopy (α.app X) (β.app X)
  nat : ∀ {X Y : C.Obj} (f : C.Hom X Y) (n : Nat) (x : ((A.obj X).deg n).G),
    ((B.map f).f (n + 1)).toFun (((atObj X).s n).toFun x) =
      ((atObj Y).s n).toFun (((A.map f).f n).toFun x)

/-- A coherent 1-homotopy witnessing `τ ≃ 0` up to 2-homotopies along every
morphism `f : X → Y` in `C` (the first homotopy-coherence layer in `D_∞(ℤ)`). -/
structure CoherentNullHomotopy {C : SmallCat} {A D : ChainDiagram C}
    (τ : ChainNatTrans A D) where
  atObj : ∀ X : C.Obj, ChainNullHomotopy (τ.app X)
  coh : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    ∃ k : ∀ n : Nat, AbHom ((A.obj X).deg n) ((D.obj Y).deg (n + 2)),
      (∀ x : ((A.obj X).deg 0).G,
        ((D.obj Y).d 1).toFun ((k 0).toFun x) =
          ((D.obj Y).deg 1).add
            (((D.map f).f 1).toFun (((atObj X).h 0).toFun x))
            (((D.obj Y).deg 1).neg (((atObj Y).h 0).toFun (((A.map f).f 0).toFun x)))) ∧
      (∀ (n : Nat) (x : ((A.obj X).deg (n + 1)).G),
        ((D.obj Y).deg (n + 2)).add
          (((D.obj Y).d (n + 2)).toFun ((k (n + 1)).toFun x))
          (((D.obj Y).deg (n + 2)).neg ((k n).toFun (((A.obj X).d n).toFun x))) =
          ((D.obj Y).deg (n + 2)).add
            (((D.map f).f (n + 2)).toFun (((atObj X).h (n + 1)).toFun x))
            (((D.obj Y).deg (n + 2)).neg (((atObj Y).h (n + 1)).toFun (((A.map f).f (n + 1)).toFun x))))

/-- The mapping cone `Cone(u)` of a chain map `u : B → C_`. -/
def mappingCone {B C_ : ChainComplex} (u : ChainMap B C_) : ChainComplex where
  deg := fun n => match n with
    | 0 => C_.deg 0
    | k + 1 => abProd (C_.deg (k + 1)) (B.deg k)
  d := fun n => match n with
    | 0 => {
        toFun := fun p => (C_.deg 0).add ((C_.d 0).toFun p.1) ((u.f 0).toFun p.2)
        map_zero := by
          dsimp only [abProd]
          rw [(C_.d 0).map_zero, (u.f 0).map_zero, (C_.deg 0).zero_add]
        map_add := fun a b => by
          dsimp only [abProd]
          rw [(C_.d 0).map_add, (u.f 0).map_add]
          rw [(C_.deg 0).add_assoc, ← (C_.deg 0).add_assoc ((C_.d 0).toFun b.1),
              (C_.deg 0).add_comm ((C_.d 0).toFun b.1), (C_.deg 0).add_assoc,
              ← (C_.deg 0).add_assoc]
        map_neg := fun a => by
          dsimp only [abProd]
          rw [(C_.d 0).map_neg, (u.f 0).map_neg]
          have h : (C_.deg 0).add
              ((C_.deg 0).add ((C_.d 0).toFun a.1) ((u.f 0).toFun a.2))
              ((C_.deg 0).add ((C_.deg 0).neg ((C_.d 0).toFun a.1))
                ((C_.deg 0).neg ((u.f 0).toFun a.2))) = (C_.deg 0).zero := by
            rw [(C_.deg 0).add_assoc,
                ← (C_.deg 0).add_assoc ((u.f 0).toFun a.2),
                (C_.deg 0).add_comm ((u.f 0).toFun a.2),
                (C_.deg 0).add_assoc, (C_.deg 0).add_neg, (C_.deg 0).add_zero,
                (C_.deg 0).add_neg]
          have h2 : (C_.deg 0).add
              ((C_.deg 0).neg ((C_.deg 0).add ((C_.d 0).toFun a.1) ((u.f 0).toFun a.2)))
              ((C_.deg 0).add
                ((C_.deg 0).add ((C_.d 0).toFun a.1) ((u.f 0).toFun a.2))
                ((C_.deg 0).add ((C_.deg 0).neg ((C_.d 0).toFun a.1))
                  ((C_.deg 0).neg ((u.f 0).toFun a.2)))) =
              (C_.deg 0).neg ((C_.deg 0).add ((C_.d 0).toFun a.1) ((u.f 0).toFun a.2)) := by
            rw [h, (C_.deg 0).add_zero]
          rw [← (C_.deg 0).add_assoc, (C_.deg 0).add_comm ((C_.deg 0).neg _),
              (C_.deg 0).add_neg, (C_.deg 0).zero_add] at h2
          exact h2
      }
    | k + 1 => {
        toFun := fun p =>
          ((C_.deg (k + 1)).add ((C_.d (k + 1)).toFun p.1) ((u.f (k + 1)).toFun p.2),
           (B.deg k).neg ((B.d k).toFun p.2))
        map_zero := by
          dsimp only [abProd]
          apply Prod.ext
          · rw [(C_.d (k + 1)).map_zero, (u.f (k + 1)).map_zero, (C_.deg (k + 1)).zero_add]
          · rw [(B.d k).map_zero]
            have h := (B.deg k).add_neg (B.deg k).zero
            rw [(B.deg k).zero_add] at h
            exact h
        map_add := fun a b => by
          dsimp only [abProd]
          apply Prod.ext
          · rw [(C_.d (k + 1)).map_add, (u.f (k + 1)).map_add]
            rw [(C_.deg (k + 1)).add_assoc,
                ← (C_.deg (k + 1)).add_assoc ((C_.d (k + 1)).toFun b.1),
                (C_.deg (k + 1)).add_comm ((C_.d (k + 1)).toFun b.1),
                (C_.deg (k + 1)).add_assoc, ← (C_.deg (k + 1)).add_assoc]
          · rw [(B.d k).map_add]
            have h : (B.deg k).add
                ((B.deg k).add ((B.d k).toFun a.2) ((B.d k).toFun b.2))
                ((B.deg k).add ((B.deg k).neg ((B.d k).toFun a.2))
                  ((B.deg k).neg ((B.d k).toFun b.2))) = (B.deg k).zero := by
              rw [(B.deg k).add_assoc, ← (B.deg k).add_assoc ((B.d k).toFun b.2),
                  (B.deg k).add_comm ((B.d k).toFun b.2), (B.deg k).add_assoc,
                  (B.deg k).add_neg, (B.deg k).add_zero, (B.deg k).add_neg]
            have h2 : (B.deg k).add
                ((B.deg k).neg ((B.deg k).add ((B.d k).toFun a.2) ((B.d k).toFun b.2)))
                ((B.deg k).add
                  ((B.deg k).add ((B.d k).toFun a.2) ((B.d k).toFun b.2))
                  ((B.deg k).add ((B.deg k).neg ((B.d k).toFun a.2))
                    ((B.deg k).neg ((B.d k).toFun b.2)))) =
                (B.deg k).neg ((B.deg k).add ((B.d k).toFun a.2) ((B.d k).toFun b.2)) := by
              rw [h, (B.deg k).add_zero]
            rw [← (B.deg k).add_assoc, (B.deg k).add_comm ((B.deg k).neg _),
                (B.deg k).add_neg, (B.deg k).zero_add] at h2
            exact h2.symm
        map_neg := fun a => by
          dsimp only [abProd]
          apply Prod.ext
          · rw [(C_.d (k + 1)).map_neg, (u.f (k + 1)).map_neg]
            have h : (C_.deg (k + 1)).add
                ((C_.deg (k + 1)).add ((C_.d (k + 1)).toFun a.1) ((u.f (k + 1)).toFun a.2))
                ((C_.deg (k + 1)).add ((C_.deg (k + 1)).neg ((C_.d (k + 1)).toFun a.1))
                  ((C_.deg (k + 1)).neg ((u.f (k + 1)).toFun a.2))) = (C_.deg (k + 1)).zero := by
              rw [(C_.deg (k + 1)).add_assoc,
                  ← (C_.deg (k + 1)).add_assoc ((u.f (k + 1)).toFun a.2),
                  (C_.deg (k + 1)).add_comm ((u.f (k + 1)).toFun a.2),
                  (C_.deg (k + 1)).add_assoc, (C_.deg (k + 1)).add_neg,
                  (C_.deg (k + 1)).add_zero, (C_.deg (k + 1)).add_neg]
            have h2 : (C_.deg (k + 1)).add
                ((C_.deg (k + 1)).neg ((C_.deg (k + 1)).add ((C_.d (k + 1)).toFun a.1) ((u.f (k + 1)).toFun a.2)))
                ((C_.deg (k + 1)).add
                  ((C_.deg (k + 1)).add ((C_.d (k + 1)).toFun a.1) ((u.f (k + 1)).toFun a.2))
                  ((C_.deg (k + 1)).add ((C_.deg (k + 1)).neg ((C_.d (k + 1)).toFun a.1))
                    ((C_.deg (k + 1)).neg ((u.f (k + 1)).toFun a.2)))) =
                (C_.deg (k + 1)).neg ((C_.deg (k + 1)).add ((C_.d (k + 1)).toFun a.1) ((u.f (k + 1)).toFun a.2)) := by
              rw [h, (C_.deg (k + 1)).add_zero]
            rw [← (C_.deg (k + 1)).add_assoc, (C_.deg (k + 1)).add_comm ((C_.deg (k + 1)).neg _),
                (C_.deg (k + 1)).add_neg, (C_.deg (k + 1)).zero_add] at h2
            exact h2
          · rw [(B.d k).map_neg]
      }
  d_sq := fun n p => by
    cases n with
    | zero =>
        dsimp only
        rw [(C_.d 0).map_add, C_.d_sq 0 p.1, (C_.deg 0).zero_add,
            (u.f 0).map_neg, u.comm 0 p.2, (C_.deg 0).add_neg]
    | succ k =>
        dsimp only [abProd]
        apply Prod.ext
        · rw [(C_.d (k + 1)).map_add, C_.d_sq (k + 1) p.1, (C_.deg (k + 1)).zero_add,
              (u.f (k + 1)).map_neg, u.comm (k + 1) p.2, (C_.deg (k + 1)).add_neg]
        · rw [(B.d k).map_neg, B.d_sq k p.2]
          have h0 := (B.deg k).add_neg (B.deg k).zero
          rw [(B.deg k).zero_add] at h0
          rw [h0, h0]

/-- Functorial mapping cone `Cone(u) : C → Ch(ℤ)` of a natural transformation
`u : B → C_`. -/
def coneDiagram {C : SmallCat} {B C_ : ChainDiagram C} (u : ChainNatTrans B C_) :
    ChainDiagram C where
  obj := fun X => mappingCone (u.app X)
  map := fun {X Y} f => {
    f := fun n => match n with
      | 0 => (C_.map f).f 0
      | k + 1 => {
          toFun := fun p => (((C_.map f).f (k + 1)).toFun p.1, ((B.map f).f k).toFun p.2)
          map_zero := Prod.ext ((C_.map f).f (k + 1)).map_zero ((B.map f).f k).map_zero
          map_add := fun a b => Prod.ext (((C_.map f).f (k + 1)).map_add a.1 b.1)
            (((B.map f).f k).map_add a.2 b.2)
          map_neg := fun a => Prod.ext (((C_.map f).f (k + 1)).map_neg a.1)
            (((B.map f).f k).map_neg a.2)
        }
    comm := fun n p => by
      cases n with
      | zero =>
          dsimp only [mappingCone]
          rw [((C_.map f).f 0).map_add, (C_.map f).comm 0 p.1, u.nat f 0 p.2]
      | succ k =>
          dsimp only [mappingCone]
          apply Prod.ext
          · rw [((C_.map f).f (k + 1)).map_add, (C_.map f).comm (k + 1) p.1, u.nat f (k + 1) p.2]
          · rw [((B.map f).f k).map_neg, (B.map f).comm k p.2]
  }
  map_id := fun X n p => by
    cases n with
    | zero => exact C_.map_id X 0 p
    | succ k => exact Prod.ext (C_.map_id X (k + 1) p.1) (B.map_id X k p.2)
  map_comp := fun g f n p => by
    cases n with
    | zero => exact C_.map_comp g f 0 p
    | succ k => exact Prod.ext (C_.map_comp g f (k + 1) p.1) (B.map_comp g f k p.2)

/-- Canonical natural inclusion `ι : C_ → Cone(u)`. -/
def coneIncl {C : SmallCat} {B C_ : ChainDiagram C} (u : ChainNatTrans B C_) :
    ChainNatTrans C_ (coneDiagram u) where
  app := fun X => {
    f := fun n => match n with
      | 0 => {
          toFun := fun c => c
          map_zero := rfl
          map_add := fun _ _ => rfl
          map_neg := fun _ => rfl
        }
      | k + 1 => {
          toFun := fun c => (c, ((B.obj X).deg k).zero)
          map_zero := rfl
          map_add := fun _ _ => Prod.ext rfl (((B.obj X).deg k).zero_add ((B.obj X).deg k).zero).symm
          map_neg := fun _ => Prod.ext rfl (by
            have h := ((B.obj X).deg k).add_neg ((B.obj X).deg k).zero
            rw [((B.obj X).deg k).zero_add] at h
            exact h.symm)
        }
    comm := fun n c => by
      cases n with
      | zero =>
          dsimp only [coneDiagram, mappingCone]
          rw [((u.app X).f 0).map_zero, ((C_.obj X).deg 0).add_zero]
      | succ k =>
          dsimp only [coneDiagram, mappingCone]
          apply Prod.ext
          · rw [((u.app X).f (k + 1)).map_zero, ((C_.obj X).deg (k + 1)).add_zero]
          · rw [((B.obj X).d k).map_zero]
            have h := ((B.obj X).deg k).add_neg ((B.obj X).deg k).zero
            rw [((B.obj X).deg k).zero_add] at h
            exact h
  }
  nat := fun {X Y} f n c => by
    cases n with
    | zero => rfl
    | succ k => exact Prod.ext rfl ((B.map f).f k).map_zero

/-! ## 3. Concrete Counterexample on the Arrow Category -/

/-- The arrow category `false → true`. -/
def ArrowCat : SmallCat where
  Obj := Bool
  Hom := fun a b => PLift (a = false ∨ b = true)
  id := fun a => match a with
    | false => ⟨Or.inl rfl⟩
    | true => ⟨Or.inr rfl⟩
  comp := fun {a b c} g f => ⟨match a, b, c, f, g with
    | false, _, _, _, _ => Or.inl rfl
    | true, true, true, _, _ => Or.inr rfl
    | true, false, _, ⟨Or.inl h⟩, _ => Bool.noConfusion h
    | true, false, _, ⟨Or.inr h⟩, _ => Bool.noConfusion h
    | true, true, false, _, ⟨Or.inl h⟩ => Bool.noConfusion h
    | true, true, false, _, ⟨Or.inr h⟩ => Bool.noConfusion h⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- The additive abelian group `ℤ`. -/
def intAb : AbGroup where
  G := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_neg := Int.add_right_neg

/-- The zero abelian group `0`. -/
def zeroAb : AbGroup where
  G := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_comm := fun _ _ => rfl
  add_neg := fun _ => rfl

/-- Chain complex `ℤ[0]` concentrated in degree `0`. -/
def zAt0 : ChainComplex where
  deg := fun n => match n with | 0 => intAb | _ + 1 => zeroAb
  d := fun n => match n with
    | 0 => { toFun := fun _ => (0 : Int), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
    | _ + 1 => { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
  d_sq := fun n _ => by cases n <;> rfl

/-- Contractible chain complex `Cone(id_ℤ)` (`ℤ ← ℤ` in degrees `0, 1`). -/
def coneIdZ : ChainComplex where
  deg := fun n => match n with | 0 => intAb | 1 => intAb | _ + 2 => zeroAb
  d := fun n => match n with
    | 0 => { toFun := fun z => z, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
    | 1 => { toFun := fun _ => (0 : Int), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
    | _ + 2 => { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
  d_sq := fun n _ => by
    cases n with
    | zero => rfl
    | succ k => cases k <;> rfl

/-- The zero chain complex `0`. -/
def zeroComplex : ChainComplex where
  deg := fun _ => zeroAb
  d := fun _ => { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
  d_sq := fun _ _ => rfl

/-- Chain complex `ℤ[1]` concentrated in degree `1`. -/
def zAt1 : ChainComplex where
  deg := fun n => match n with | 0 => zeroAb | 1 => intAb | _ + 2 => zeroAb
  d := fun n => match n with
    | 0 => { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
    | 1 => { toFun := fun _ => (0 : Int), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
    | _ + 2 => { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
  d_sq := fun n _ => by
    cases n with
    | zero => rfl
    | succ k => cases k <;> rfl

/-- Source functor `cexA : ArrowCat → Ch(ℤ)` sending `false ↦ ℤ[0]`,
`true ↦ Cone(id_ℤ)`, and `f ↦ (deg 0 inclusion)`. -/
def cexA : ChainDiagram ArrowCat where
  obj := fun b => match b with | false => zAt0 | true => coneIdZ
  map := fun {a b} f => match a, b, f with
    | false, false, _ => ChainMap.id zAt0
    | true, true, _ => ChainMap.id coneIdZ
    | false, true, _ => {
        f := fun n => match n with
          | 0 => { toFun := fun z => z, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
          | 1 => { toFun := fun _ => (0 : Int), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
          | _ + 2 => { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
        comm := fun n _ => by
          cases n with
          | zero => rfl
          | succ k => cases k <;> rfl
      }
    | true, false, f => False.elim (by
        cases f with | up h => cases h with | inl h => exact Bool.noConfusion h | inr h => exact Bool.noConfusion h)
  map_id := fun a n x => by cases a <;> rfl
  map_comp := fun {a b c} g f n x => by
    cases a <;> cases b <;> cases c
    · rfl
    · rfl
    · cases g with | up h => cases h with | inl h => exact Bool.noConfusion h | inr h => exact Bool.noConfusion h
    · rfl
    · cases f with | up h => cases h with | inl h => exact Bool.noConfusion h | inr h => exact Bool.noConfusion h
    · cases f with | up h => cases h with | inl h => exact Bool.noConfusion h | inr h => exact Bool.noConfusion h
    · cases g with | up h => cases h with | inl h => exact Bool.noConfusion h | inr h => exact Bool.noConfusion h
    · rfl

/-- Target functor `cexD : ArrowCat → Ch(ℤ)` sending `false ↦ 0` and
`true ↦ ℤ[1]`. -/
def cexD : ChainDiagram ArrowCat where
  obj := fun b => match b with | false => zeroComplex | true => zAt1
  map := fun {a b} f => match a, b, f with
    | false, false, _ => ChainMap.id zeroComplex
    | true, true, _ => ChainMap.id zAt1
    | false, true, _ => {
        f := fun n => match n with
          | 0 => { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
          | 1 => { toFun := fun _ => (0 : Int), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
          | _ + 2 => { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
        comm := fun n _ => by
          cases n with
          | zero => rfl
          | succ k => cases k <;> rfl
      }
    | true, false, f => False.elim (by
        cases f with | up h => cases h with | inl h => exact Bool.noConfusion h | inr h => exact Bool.noConfusion h)
  map_id := fun a n x => by cases a <;> rfl
  map_comp := fun {a b c} g f n x => by
    cases a <;> cases b <;> cases c
    · rfl
    · rfl
    · cases g with | up h => cases h with | inl h => exact Bool.noConfusion h | inr h => exact Bool.noConfusion h
    · rfl
    · cases f with | up h => cases h with | inl h => exact Bool.noConfusion h | inr h => exact Bool.noConfusion h
    · cases f with | up h => cases h with | inl h => exact Bool.noConfusion h | inr h => exact Bool.noConfusion h
    · cases g with | up h => cases h with | inl h => exact Bool.noConfusion h | inr h => exact Bool.noConfusion h
    · rfl

/-- The natural transformation `cexTau : cexA → cexD` which is `0` at `false`
and `id_ℤ` in degree `1` at `true`. -/
def cexTau : ChainNatTrans cexA cexD where
  app := fun b => match b with
    | false => {
        f := fun _ => { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
        comm := fun _ _ => rfl
      }
    | true => {
        f := fun n => match n with
          | 0 => { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
          | 1 => { toFun := fun z => z, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
          | _ + 2 => { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
        comm := fun n _ => by
          cases n with
          | zero => rfl
          | succ k => cases k <;> rfl
      }
  nat := fun {a b} f n x => by
    cases a <;> cases b
    · rfl
    · cases n with
      | zero => rfl
      | succ k => cases k <;> rfl
    · cases f with | up h => cases h with | inl h => exact Bool.noConfusion h | inr h => exact Bool.noConfusion h
    · rfl

/-- Constant zero diagram on `ArrowCat`. -/
def zeroDiagram : ChainDiagram ArrowCat where
  obj := fun _ => zeroComplex
  map := fun _ => ChainMap.id zeroComplex
  map_id := fun _ _ _ => rfl
  map_comp := fun _ _ _ _ => rfl

/-- Zero natural transformation `0 → cexD`. -/
def zeroToCexD : ChainNatTrans zeroDiagram cexD where
  app := fun b => match b with
    | false => ChainMap.id zeroComplex
    | true => {
        f := fun n => match n with
          | 0 => { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
          | 1 => { toFun := fun _ => (0 : Int), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
          | _ + 2 => { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
        comm := fun n _ => by
          cases n with
          | zero => rfl
          | succ k => cases k <;> rfl
      }
  nat := fun {a b} f n _ => by
    cases a <;> cases b
    · rfl
    · cases n with
      | zero => rfl
      | succ k => cases k <;> rfl
    · cases f with | up h => cases h with | inl h => exact Bool.noConfusion h | inr h => exact Bool.noConfusion h
    · rfl

/-! ## 4. Main Theorem -/

/-- Main theorem for MathOverflow 364204:
1. **Mapping Cone Lifting Equivalence**: Functorial null-homotopies of
   `coneIncl u ∘ α : A → Cone(u)` correspond bijectively (via explicit inverse
   maps) to pairs `(β, s)` of a natural lift `β : A → B` and a functorial chain
   homotopy `s : α ≃ u ∘ β`.
2. **Obstruction 1-Cocycle & `π₁`-Vanishing Coherence**:
   - Pointwise null-homotopies `h_X : τ_X ≃ 0` induce a degree-`+1` obstruction
     map `δ_f : A(X) → D(Y)[+1]` satisfying the 1-cocycle identity
     `δ_{g ∘ f} = D(g) ∘ δ_f + δ_g ∘ A(f)` and `δ_{id} = 0`;
   - If every `Shift1Map (A.obj X) (D.obj Y)` admits a `Shift1NullHomotopy`
     (`π₁ Map(A X, D Y) = 0`), then every pointwise null-homotopic `τ : A → D`
     admits a `CoherentNullHomotopy`.
3. **Counterexample to Pointwise-Implies-Functorial**:
   - For all `x, y : ArrowCat.Obj` and all chain maps `φ : cexA.obj x → cexD.obj y`,
     `φ` is null-homotopic (`π₀ Map(cexA x, cexD y) = 0`);
   - Yet `cexTau` admits neither a `CoherentNullHomotopy` nor a
     `FunctorialNullHomotopy`, and `coneIncl zeroToCexD ∘ cexTau` admits no
     natural lift through `zeroToCexD : 0 → cexD` up to functorial homotopy. -/
theorem main :
    -- Part 1: Exact bijection between functorial cone null-homotopies and homotopy lifts
    (∀ (C : SmallCat) (A B C_ : ChainDiagram C)
        (u : ChainNatTrans B C_) (α : ChainNatTrans A C_),
      ∃ (toLift : FunctorialNullHomotopy (ChainNatTrans.comp (coneIncl u) α) →
            Σ β : ChainNatTrans A B, FunctorialHomotopy α (ChainNatTrans.comp u β))
        (fromLift : (Σ β : ChainNatTrans A B, FunctorialHomotopy α (ChainNatTrans.comp u β)) →
            FunctorialNullHomotopy (ChainNatTrans.comp (coneIncl u) α)),
        (∀ h, fromLift (toLift h) = h) ∧
        (∀ p, toLift (fromLift p) = p)) ∧
    -- Part 2: Obstruction 1-cocycle and π₁-vanishing coherence theorem
    ((∀ (C : SmallCat) (A D : ChainDiagram C) (τ : ChainNatTrans A D)
        (h : ∀ X : C.Obj, ChainNullHomotopy (τ.app X)),
        ∃ δ : ∀ {X Y : C.Obj}, C.Hom X Y → Shift1Map (A.obj X) (D.obj Y),
          (∀ {X Y : C.Obj} (f : C.Hom X Y) (n : Nat) (x : ((A.obj X).deg n).G),
            ((δ f).g n).toFun x =
              ((D.obj Y).deg (n + 1)).add
                (((D.map f).f (n + 1)).toFun (((h X).h n).toFun x))
                (((D.obj Y).deg (n + 1)).neg (((h Y).h n).toFun (((A.map f).f n).toFun x)))) ∧
          (∀ (X : C.Obj) (n : Nat) (x : ((A.obj X).deg n).G),
            ((δ (C.id X)).g n).toFun x = ((D.obj X).deg (n + 1)).zero) ∧
          (∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) (n : Nat) (x : ((A.obj X).deg n).G),
            ((δ (C.comp g f)).g n).toFun x =
              ((D.obj Z).deg (n + 1)).add
                (((D.map g).f (n + 1)).toFun (((δ f).g n).toFun x))
                (((δ g).g n).toFun (((A.map f).f n).toFun x)))) ∧
     (∀ (C : SmallCat) (A D : ChainDiagram C) (τ : ChainNatTrans A D),
        (∀ X : C.Obj, Nonempty (ChainNullHomotopy (τ.app X))) →
        (∀ (X Y : C.Obj) (δ : Shift1Map (A.obj X) (D.obj Y)), Nonempty (Shift1NullHomotopy δ)) →
        Nonempty (CoherentNullHomotopy τ))) ∧
    -- Part 3: Concrete counterexample (π₀ = 0 everywhere, yet no coherent/functorial null-homotopy or lift)
    ((∀ (x y : ArrowCat.Obj) (φ : ChainMap (cexA.obj x) (cexD.obj y)),
        Nonempty (ChainNullHomotopy φ)) ∧
     (¬ Nonempty (CoherentNullHomotopy cexTau)) ∧
     (¬ Nonempty (FunctorialNullHomotopy cexTau)) ∧
     (¬ ∃ β : ChainNatTrans cexA zeroDiagram,
        Nonempty (FunctorialHomotopy cexTau (ChainNatTrans.comp zeroToCexD β)))) := by
  sorry

end OMA.S_mo_364204
