import Mathlib.Logic.Basic

/-!
# MathOverflow 51649: Maps of ∞-Stacks Inducing Monomorphisms on All Homotopy Sheaves

This file formalizes the structural theory and obstructions surrounding morphisms of
simplicial presheaves / ∞-prestacks that induce monomorphisms on all homotopy groups/sheaves
(`π_*`-monomorphisms), in contrast with `(-1)`-truncated maps (homotopy monomorphisms):

1. **Presheaves of Groupoids (1-Stacks on an Arbitrary Small Category `C`)**:
   - Constructive `Grpd`, `GrpdFun`, `Pi0`, `pi1Map`, 2-fiber products (homotopy pullbacks)
     `TwoFiberProd`, and presheaves of groupoids `GrpdPrestack C`.
   - Pullback-stable `(0-connected, (-1)-truncated)` image factorization for every morphism
     `F : X → Y`, with `0-connected ∧ (-1)-truncated ↔ weak equivalence`.
   - **Exact Pullback-Stability Characterization**: A morphism `F` is universally a
     `π_*`-monomorphism (every 2-fiber product projection of `F` is a `π_*`-monomorphism)
     if and only if `F` is `(-1)`-truncated.
   - **Concrete Counterexample (`* → B(ℤ/2)` on any nonempty `C`)**: The basepoint map
     `constPrestack C unitGrpd → constPrestack C bZ2Grpd` is both `0`-connected and a
     `π_*`-monomorphism, yet is neither a weak equivalence nor `(-1)`-truncated, and its
     self-homotopy-pullback fails to be a `π_*`-monomorphism.

2. **All Higher Degrees `n : Nat` via Non-Negatively Graded Chain Complexes (Dold-Kan Abelian
   ∞-Prestacks)**:
   - Constructive `AbGroup`, `ChainCpx`, `ChainMap`, homology `Homology C n` (`π_n = H_n`),
     explicit truncated mapping-cocone `HomotopyFiber f`, and `HomotopyPullback f g`.
   - Exact long exact sequence of homotopy groups `H_{n+1}(D) → H_n(hofib f) → H_n(C) → H_n(D)`
     for every `n : Nat`.
   - **Exact Homotopy-Fiber Characterizations**:
     - `f` is a `π_*`-monomorphism iff the connecting map `∂_{n+1} : H_{n+1}(D) → H_n(hofib f)`
       is surjective for every `n : Nat`.
     - `f` is `(-1)`-truncated (`H_0(f)` injective and `H_{n+1}(f)` bijective for all `n`) iff
       `hofib f` is acyclic (`∀ n, Subsingleton (Homology (HomotopyFiber f) n)`) iff every
       homotopy pullback of `f` is a `π_*`-monomorphism.
   - **Higher-Degree Counterexamples (`0 → K(ℤ/2, m)` for every `m ≥ 1`)**: For every `m ≥ 1`,
     the zero map `0 → K(ℤ/2, m)` is a `π_*`-monomorphism in all degrees `n : Nat`, yet its
     homotopy fiber `hofib(0 → K(ℤ/2, m))` has nontrivial `H_{m-1}` (not subsingleton), so its
     homotopy pullback along `0 → K(ℤ/2, m)` fails to be a `π_*`-monomorphism.
-/

namespace OMA.S_mo_51649

/-! ## Part 1: Small Categories, Groupoids, 2-Fiber Products, and Presheaves of Groupoids -/

/-- A small category `C` (serving as the base site for presheaves). -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ U : Obj, Hom U U
  comp : ∀ {U V W : Obj}, Hom V W → Hom U V → Hom U W
  id_comp : ∀ {U V : Obj} (f : Hom U V), comp (id V) f = f
  comp_id : ∀ {U V : Obj} (f : Hom U V), comp f (id U) = f
  assoc : ∀ {U V W Z : Obj} (h : Hom W Z) (g : Hom V W) (f : Hom U V),
    comp (comp h g) f = comp h (comp g f)

/-- A small groupoid. -/
structure Grpd where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  inv : ∀ {x y : Obj}, Hom x y → Hom y x
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)
  inv_comp : ∀ {x y : Obj} (f : Hom x y), comp (inv f) f = id x
  comp_inv : ∀ {x y : Obj} (f : Hom x y), comp f (inv f) = id y

/-- A functor between groupoids. -/
structure GrpdFun (G H : Grpd) where
  obj : G.Obj → H.Obj
  map : ∀ {x y : G.Obj}, G.Hom x y → H.Hom (obj x) (obj y)
  map_id : ∀ x : G.Obj, map (G.id x) = H.id (obj x)
  map_comp : ∀ {x y z : G.Obj} (g : G.Hom y z) (f : G.Hom x y),
    map (G.comp g f) = H.comp (map g) (map f)

/-- Identity functor on a groupoid. -/
def GrpdFun.id (G : Grpd) : GrpdFun G G where
  obj := fun x => x
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of groupoid functors. -/
def GrpdFun.comp {G H K : Grpd} (F₂ : GrpdFun H K) (F₁ : GrpdFun G H) : GrpdFun G K where
  obj := fun x => F₂.obj (F₁.obj x)
  map := fun f => F₂.map (F₁.map f)
  map_id := fun x => by rw [F₁.map_id, F₂.map_id]
  map_comp := fun g f => by rw [F₁.map_comp, F₂.map_comp]

/-- Connected components `π₀(G)` as the quotient of objects by existence of a morphism. -/
def Pi0 (G : Grpd) : Type :=
  Quot (fun x y : G.Obj => Nonempty (G.Hom x y))

/-- Induced map `π₀(F) : π₀(G) → π₀(H)`. -/
def pi0Map {G H : Grpd} (F : GrpdFun G H) : Pi0 G → Pi0 H :=
  Quot.lift (fun x => Quot.mk _ (F.obj x)) fun _ _ ⟨f⟩ => Quot.sound ⟨F.map f⟩

/-- Induced map on automorphism groups `π₁(F, x) : Aut_G(x) → Aut_H(F(x))`. -/
def pi1Map {G H : Grpd} (F : GrpdFun G H) (x : G.Obj) :
    G.Hom x x → H.Hom (F.obj x) (F.obj x) :=
  fun f => F.map f

/-- A groupoid functor inducing monomorphisms on `π₀` and all `π₁`. -/
def IsGrpdPiMono {G H : Grpd} (F : GrpdFun G H) : Prop :=
  Function.Injective (pi0Map F) ∧ ∀ x : G.Obj, Function.Injective (pi1Map F x)

/-- A `0`-connected (essentially surjective) groupoid functor. -/
def IsGrpdZeroConn {G H : Grpd} (F : GrpdFun G H) : Prop :=
  Function.Surjective (pi0Map F)

/-- A `(-1)`-truncated groupoid functor (homotopy monomorphism: injective on `π₀` and bijective on `π₁`). -/
def IsGrpdNegOneTrunc {G H : Grpd} (F : GrpdFun G H) : Prop :=
  Function.Injective (pi0Map F) ∧ ∀ x : G.Obj, Function.Injective (pi1Map F x) ∧ Function.Surjective (pi1Map F x)

/-- A weak equivalence of groupoids (bijective on `π₀` and all `π₁`). -/
def IsGrpdEquiv {G H : Grpd} (F : GrpdFun G H) : Prop :=
  (Function.Injective (pi0Map F) ∧ Function.Surjective (pi0Map F)) ∧ ∀ x : G.Obj, Function.Injective (pi1Map F x) ∧ Function.Surjective (pi1Map F x)

/-- Objects of the 2-fiber product (homotopy pullback) `G ×^h_K H`. -/
structure TwoFiberObj {G H K : Grpd} (F : GrpdFun G K) (J : GrpdFun H K) where
  fst : G.Obj
  snd : H.Obj
  iso : K.Hom (F.obj fst) (J.obj snd)

/-- Morphisms of the 2-fiber product `G ×^h_K H`. -/
structure TwoFiberHom {G H K : Grpd} {F : GrpdFun G K} {J : GrpdFun H K}
    (p q : TwoFiberObj F J) where
  fst : G.Hom p.fst q.fst
  snd : H.Hom p.snd q.snd
  comm : K.comp (J.map snd) p.iso = K.comp q.iso (F.map fst)

/-- The 2-fiber product (homotopy pullback) groupoid `G ×^h_K H`. -/
def TwoFiberProd {G H K : Grpd} (F : GrpdFun G K) (J : GrpdFun H K) : Grpd where
  Obj := TwoFiberObj F J
  Hom := TwoFiberHom
  id := fun p =>
    { fst := G.id p.fst
      snd := H.id p.snd
      comm := by rw [J.map_id, F.map_id, K.id_comp, K.comp_id] }
  comp := fun {p q r} m₂ m₁ =>
    { fst := G.comp m₂.fst m₁.fst
      snd := H.comp m₂.snd m₁.snd
      comm := by
        rw [J.map_comp, F.map_comp, K.assoc, m₁.comm, ← K.assoc, m₂.comm, K.assoc] }
  inv := fun {p q} m =>
    { fst := G.inv m.fst
      snd := H.inv m.snd
      comm := by
        have hF : K.comp (F.map (G.inv m.fst)) (F.map m.fst) = K.id (F.obj p.fst) := by
          rw [← F.map_comp, G.inv_comp, F.map_id]
        have hJ : K.comp (J.map (H.inv m.snd)) (J.map m.snd) = K.id (J.obj p.snd) := by
          rw [← J.map_comp, H.inv_comp, J.map_id]
        calc K.comp (J.map (H.inv m.snd)) q.iso
            = K.comp (K.comp (J.map (H.inv m.snd)) q.iso) (K.id (F.obj q.fst)) :=
              (K.comp_id _).symm
          _ = K.comp (K.comp (J.map (H.inv m.snd)) q.iso)
                (K.comp (F.map m.fst) (F.map (G.inv m.fst))) := by
              rw [← F.map_comp, G.comp_inv, F.map_id]
          _ = K.comp (K.comp (J.map (H.inv m.snd)) (K.comp q.iso (F.map m.fst)))
                (F.map (G.inv m.fst)) := by
              rw [← K.assoc, K.assoc (J.map (H.inv m.snd))]
          _ = K.comp (K.comp (J.map (H.inv m.snd)) (K.comp (J.map m.snd) p.iso))
                (F.map (G.inv m.fst)) := by
              rw [← m.comm]
          _ = K.comp (K.comp (K.comp (J.map (H.inv m.snd)) (J.map m.snd)) p.iso)
                (F.map (G.inv m.fst)) := by
              rw [← K.assoc (J.map (H.inv m.snd))]
          _ = K.comp p.iso (F.map (G.inv m.fst)) := by
              rw [hJ, K.id_comp] }
  id_comp := fun m => by
    cases m; simp only [TwoFiberHom.mk.injEq]; exact ⟨G.id_comp _, H.id_comp _⟩
  comp_id := fun m => by
    cases m; simp only [TwoFiberHom.mk.injEq]; exact ⟨G.comp_id _, H.comp_id _⟩
  assoc := fun h g f => by
    cases h; cases g; cases f
    simp only [TwoFiberHom.mk.injEq]
    exact ⟨G.assoc _ _ _, H.assoc _ _ _⟩
  inv_comp := fun m => by
    cases m; simp only [TwoFiberHom.mk.injEq]; exact ⟨G.inv_comp _, H.inv_comp _⟩
  comp_inv := fun m => by
    cases m; simp only [TwoFiberHom.mk.injEq]; exact ⟨G.comp_inv _, H.comp_inv _⟩

/-- Second projection `G ×^h_K H → H` from the 2-fiber product (the homotopy pullback of `F` along `J`). -/
def twoFiberProj2 {G H K : Grpd} (F : GrpdFun G K) (J : GrpdFun H K) :
    GrpdFun (TwoFiberProd F J) H where
  obj := fun p => p.snd
  map := fun m => m.snd
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- A presheaf of groupoids (1-prestack) on a small category `C`. -/
structure GrpdPrestack (C : SmallCat) where
  sec : C.Obj → Grpd
  res : ∀ {U V : C.Obj}, C.Hom U V → GrpdFun (sec V) (sec U)
  res_id : ∀ (U : C.Obj), res (C.id U) = GrpdFun.id (sec U)
  res_comp : ∀ {U V W : C.Obj} (g : C.Hom V W) (f : C.Hom U V),
    res (C.comp g f) = (res f).comp (res g)

/-- A morphism of presheaves of groupoids over `C`. -/
structure GrpdPrestackMor {C : SmallCat} (X Y : GrpdPrestack C) where
  app : ∀ U : C.Obj, GrpdFun (X.sec U) (Y.sec U)
  nat : ∀ {U V : C.Obj} (f : C.Hom U V), (app U).comp (X.res f) = (Y.res f).comp (app V)

/-- Composition of morphisms of presheaves of groupoids. -/
def GrpdPrestackMor.comp {C : SmallCat} {X Y Z : GrpdPrestack C}
    (G : GrpdPrestackMor Y Z) (F : GrpdPrestackMor X Y) : GrpdPrestackMor X Z where
  app := fun U => (G.app U).comp (F.app U)
  nat := fun {U V} f => by
    have hF := F.nat f
    have hG := G.nat f
    have hEq : ∀ {A B D E : Grpd} (f3 : GrpdFun D E) (f2 : GrpdFun B D) (f1 : GrpdFun A B),
        (f3.comp f2).comp f1 = f3.comp (f2.comp f1) := fun _ _ _ => rfl
    calc ((G.app U).comp (F.app U)).comp (X.res f)
        = (G.app U).comp ((F.app U).comp (X.res f)) := hEq _ _ _
      _ = (G.app U).comp ((Y.res f).comp (F.app V)) := by rw [hF]
      _ = ((G.app U).comp (Y.res f)).comp (F.app V) := (hEq _ _ _).symm
      _ = ((Z.res f).comp (G.app V)).comp (F.app V) := by rw [hG]
      _ = (Z.res f).comp ((G.app V).comp (F.app V)) := hEq _ _ _

/-- Sectionwise `π_*`-monomorphism of presheaves of groupoids. -/
def IsPrestackPiMono {C : SmallCat} {X Y : GrpdPrestack C} (F : GrpdPrestackMor X Y) : Prop :=
  ∀ U : C.Obj, IsGrpdPiMono (F.app U)

/-- Sectionwise `0`-connected morphism of presheaves of groupoids. -/
def IsPrestackZeroConn {C : SmallCat} {X Y : GrpdPrestack C} (F : GrpdPrestackMor X Y) : Prop :=
  ∀ U : C.Obj, IsGrpdZeroConn (F.app U)

/-- Sectionwise `(-1)`-truncated morphism of presheaves of groupoids. -/
def IsPrestackNegOneTrunc {C : SmallCat} {X Y : GrpdPrestack C} (F : GrpdPrestackMor X Y) : Prop :=
  ∀ U : C.Obj, IsGrpdNegOneTrunc (F.app U)

/-- Sectionwise weak equivalence of presheaves of groupoids. -/
def IsPrestackEquiv {C : SmallCat} {X Y : GrpdPrestack C} (F : GrpdPrestackMor X Y) : Prop :=
  ∀ U : C.Obj, IsGrpdEquiv (F.app U)

/-! ## Part 2: Higher Degrees `n : Nat` via Chain Complexes (Dold-Kan Abelian ∞-Prestacks) -/

/-- A constructive abelian group. -/
structure AbGroup where
  G : Type
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  zero_add : ∀ a : G, add zero a = a
  add_left_neg : ∀ a : G, add (neg a) a = zero
  add_comm : ∀ a b : G, add a b = add b a

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.G → B.G
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y : A.G, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- A non-negatively graded chain complex of abelian groups (modeling connective abelian ∞-groupoids). -/
structure ChainCpx where
  obj : Nat → AbGroup
  d : ∀ n : Nat, AbHom (obj (n + 1)) (obj n)
  dd : ∀ (n : Nat) (x : (obj (n + 2)).G), (d n).toFun ((d (n + 1)).toFun x) = (obj n).zero

/-- A morphism of chain complexes. -/
structure ChainMap (C D : ChainCpx) where
  map : ∀ n : Nat, AbHom (C.obj n) (D.obj n)
  comm : ∀ (n : Nat) (x : (C.obj (n + 1)).G),
    (D.d n).toFun ((map (n + 1)).toFun x) = (map n).toFun ((C.d n).toFun x)

/-- `n`-cycles of a non-negatively graded chain complex `C`. -/
def IsCycle (C : ChainCpx) : (n : Nat) → (C.obj n).G → Prop
  | 0, _ => True
  | m + 1, x => (C.d m).toFun x = (C.obj m).zero

/-- Subtype of `n`-cycles `Z_n(C)`. -/
def Cycle (C : ChainCpx) (n : Nat) : Type :=
  { x : (C.obj n).G // IsCycle C n x }

/-- `n`-th homology / homotopy group `π_n(C) = H_n(C) = Z_n(C) / B_n(C)`. -/
def Homology (C : ChainCpx) (n : Nat) : Type :=
  Quot (fun a b : Cycle C n =>
    ∃ z : (C.obj (n + 1)).G, (C.d n).toFun z = (C.obj n).add a.1 ((C.obj n).neg b.1))

/-- Induced map on `n`-th homotopy/homology group `H_n(f) : H_n(C) → H_n(D)`. -/
def homologyMap {C D : ChainCpx} (f : ChainMap C D) (n : Nat) :
    Homology C n → Homology D n :=
  Quot.lift
    (fun a => Quot.mk _ ⟨(f.map n).toFun a.1, by
      cases n with
      | zero => trivial
      | succ m =>
          show (D.d m).toFun ((f.map (m + 1)).toFun a.1) = (D.obj m).zero
          rw [f.comm m a.1, a.2, (f.map m).map_zero]⟩)
    (fun a b ⟨z, hz⟩ => Quot.sound ⟨(f.map (n + 1)).toFun z, by
      have hneg : ∀ (A B : AbGroup) (h : AbHom A B) (x : A.G),
          h.toFun (A.neg x) = B.neg (h.toFun x) := fun A B h x => by
        have hsum : B.add (h.toFun (A.neg x)) (h.toFun x) = B.zero := by
          rw [← h.map_add, A.add_left_neg, h.map_zero]
        calc h.toFun (A.neg x)
            = B.add B.zero (h.toFun (A.neg x)) := (B.zero_add _).symm
          _ = B.add (B.add (B.neg (h.toFun x)) (h.toFun x)) (h.toFun (A.neg x)) := by
              rw [B.add_left_neg]
          _ = B.add (B.neg (h.toFun x)) (B.add (h.toFun x) (h.toFun (A.neg x))) := B.add_assoc _ _ _
          _ = B.add (B.neg (h.toFun x)) (B.add (h.toFun (A.neg x)) (h.toFun x)) := by
              rw [B.add_comm (h.toFun x)]
          _ = B.add (B.neg (h.toFun x)) B.zero := by rw [hsum]
          _ = B.add B.zero (B.neg (h.toFun x)) := B.add_comm _ _
          _ = B.neg (h.toFun x) := B.zero_add _
      rw [f.comm n z, hz, (f.map n).map_add, hneg]⟩)

/-- A chain map inducing monomorphisms on all homotopy groups `π_n = H_n` (`n : Nat`). -/
def IsChainPiMono {C D : ChainCpx} (f : ChainMap C D) : Prop :=
  ∀ n : Nat, Function.Injective (homologyMap f n)

/-- A `(-1)`-truncated chain map (`H_0(f)` injective and `H_{n+1}(f)` bijective for all `n`). -/
def IsChainNegOneTrunc {C D : ChainCpx} (f : ChainMap C D) : Prop :=
  Function.Injective (homologyMap f 0) ∧ ∀ n : Nat, Function.Injective (homologyMap f (n + 1)) ∧ Function.Surjective (homologyMap f (n + 1))

/-- Product abelian group `A × B`. -/
def prodAbGroup (A B : AbGroup) : AbGroup where
  G := A.G × B.G
  zero := (A.zero, B.zero)
  add := fun p q => (A.add p.1 q.1, B.add p.2 q.2)
  neg := fun p => (A.neg p.1, B.neg p.2)
  add_assoc := fun _ _ _ => Prod.ext (A.add_assoc _ _ _) (B.add_assoc _ _ _)
  zero_add := fun _ => Prod.ext (A.zero_add _) (B.zero_add _)
  add_left_neg := fun _ => Prod.ext (A.add_left_neg _) (B.add_left_neg _)
  add_comm := fun _ _ => Prod.ext (A.add_comm _ _) (B.add_comm _ _)

/-- Zero-degree group of the homotopy pullback `C ×^h_D E`:
`{(c, e, y) ∈ C_0 × E_0 × D_1 | f_0(c) - g_0(e) = d_0(y)}`. -/
def pbDeg0Ab {C D E : ChainCpx} (f : ChainMap C D) (g : ChainMap E D) : AbGroup where
  G := { t : (C.obj 0).G × (E.obj 0).G × (D.obj 1).G //
    (D.obj 0).add ((f.map 0).toFun t.1) ((D.obj 0).neg ((g.map 0).toFun t.2.1)) =
      (D.d 0).toFun t.2.2 }
  zero := ⟨((C.obj 0).zero, (E.obj 0).zero, (D.obj 1).zero), by
    have hneg0 : ∀ (A : AbGroup), A.neg A.zero = A.zero := fun A => by
      have := A.add_left_neg A.zero
      rw [A.add_comm, A.zero_add] at this
      exact this
    rw [(f.map 0).map_zero, (g.map 0).map_zero, (D.d 0).map_zero, hneg0, (D.obj 0).zero_add]⟩
  add := fun p q =>
    ⟨((C.obj 0).add p.1.1 q.1.1, (E.obj 0).add p.1.2.1 q.1.2.1, (D.obj 1).add p.1.2.2 q.1.2.2), by
      have hneg_add : ∀ (A : AbGroup) (x y : A.G), A.neg (A.add x y) = A.add (A.neg x) (A.neg y) :=
        fun A x y => by
          have hsum : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
            rw [A.add_assoc, ← A.add_assoc (A.neg y), A.add_comm (A.neg y) x, A.add_assoc x,
              A.add_left_neg, A.add_comm x A.zero, A.zero_add, A.add_left_neg]
          calc A.neg (A.add x y)
              = A.add A.zero (A.neg (A.add x y)) := (A.zero_add _).symm
            _ = A.add (A.add (A.add (A.neg x) (A.neg y)) (A.add x y)) (A.neg (A.add x y)) := by
                rw [hsum]
            _ = A.add (A.add (A.neg x) (A.neg y)) (A.add (A.add x y) (A.neg (A.add x y))) :=
                A.add_assoc _ _ _
            _ = A.add (A.add (A.neg x) (A.neg y)) A.zero := by
                rw [A.add_comm (A.add x y), A.add_left_neg]
            _ = A.add (A.neg x) (A.neg y) := by rw [A.add_comm, A.zero_add]
      rw [(f.map 0).map_add, (g.map 0).map_add, (D.d 0).map_add, hneg_add, ← p.2, ← q.2]
      rw [(D.obj 0).add_assoc, ← (D.obj 0).add_assoc ((f.map 0).toFun q.1.1),
        (D.obj 0).add_comm ((f.map 0).toFun q.1.1), (D.obj 0).add_assoc, ← (D.obj 0).add_assoc]⟩
  neg := fun p =>
    ⟨((C.obj 0).neg p.1.1, (E.obj 0).neg p.1.2.1, (D.obj 1).neg p.1.2.2), by
      have hneg_hom : ∀ (A B : AbGroup) (h : AbHom A B) (x : A.G),
          h.toFun (A.neg x) = B.neg (h.toFun x) := fun A B h x => by
        have hsum : B.add (h.toFun (A.neg x)) (h.toFun x) = B.zero := by
          rw [← h.map_add, A.add_left_neg, h.map_zero]
        calc h.toFun (A.neg x)
            = B.add B.zero (h.toFun (A.neg x)) := (B.zero_add _).symm
          _ = B.add (B.add (B.neg (h.toFun x)) (h.toFun x)) (h.toFun (A.neg x)) := by
              rw [B.add_left_neg]
          _ = B.add (B.neg (h.toFun x)) (B.add (h.toFun x) (h.toFun (A.neg x))) := B.add_assoc _ _ _
          _ = B.add (B.neg (h.toFun x)) (B.add (h.toFun (A.neg x)) (h.toFun x)) := by
              rw [B.add_comm (h.toFun x)]
          _ = B.add (B.neg (h.toFun x)) B.zero := by rw [hsum]
          _ = B.neg (h.toFun x) := by rw [B.add_comm, B.zero_add]
      have hneg_add : ∀ (A : AbGroup) (x y : A.G), A.neg (A.add x y) = A.add (A.neg x) (A.neg y) :=
        fun A x y => by
          have hsum : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
            rw [A.add_assoc, ← A.add_assoc (A.neg y), A.add_comm (A.neg y) x, A.add_assoc x,
              A.add_left_neg, A.add_comm x A.zero, A.zero_add, A.add_left_neg]
          calc A.neg (A.add x y)
              = A.add A.zero (A.neg (A.add x y)) := (A.zero_add _).symm
            _ = A.add (A.add (A.add (A.neg x) (A.neg y)) (A.add x y)) (A.neg (A.add x y)) := by
                rw [hsum]
            _ = A.add (A.add (A.neg x) (A.neg y)) (A.add (A.add x y) (A.neg (A.add x y))) :=
                A.add_assoc _ _ _
            _ = A.add (A.add (A.neg x) (A.neg y)) A.zero := by
                rw [A.add_comm (A.add x y), A.add_left_neg]
            _ = A.add (A.neg x) (A.neg y) := by rw [A.add_comm, A.zero_add]
      rw [hneg_hom, hneg_hom, hneg_hom, ← hneg_add, p.2]⟩
  add_assoc := fun a b c => Subtype.ext <| Prod.ext ((C.obj 0).add_assoc _ _ _) <|
    Prod.ext ((E.obj 0).add_assoc _ _ _) ((D.obj 1).add_assoc _ _ _)
  zero_add := fun a => Subtype.ext <| Prod.ext ((C.obj 0).zero_add _) <|
    Prod.ext ((E.obj 0).zero_add _) ((D.obj 1).zero_add _)
  add_left_neg := fun a => Subtype.ext <| Prod.ext ((C.obj 0).add_left_neg _) <|
    Prod.ext ((E.obj 0).add_left_neg _) ((D.obj 1).add_left_neg _)
  add_comm := fun a b => Subtype.ext <| Prod.ext ((C.obj 0).add_comm _ _) <|
    Prod.ext ((E.obj 0).add_comm _ _) ((D.obj 1).add_comm _ _)

/-- Explicit homotopy pullback `C ×^h_D E` in `Ch_{\ge 0}` (good truncation of the mapping cocone
of `f - g : C ⊕ E → D`). -/
def HomotopyPullback {C D E : ChainCpx} (f : ChainMap C D) (g : ChainMap E D) : ChainCpx where
  obj := fun n =>
    match n with
    | 0 => pbDeg0Ab f g
    | m + 1 => prodAbGroup (C.obj (m + 1)) (prodAbGroup (E.obj (m + 1)) (D.obj (m + 2)))
  d := fun n =>
    match n with
    | 0 =>
      { toFun := fun t =>
          ⟨((C.d 0).toFun t.1, (E.d 0).toFun t.2.1,
            (D.obj 1).add
              ((D.obj 1).add ((f.map 1).toFun t.1) ((D.obj 1).neg ((g.map 1).toFun t.2.1)))
              ((D.obj 1).neg ((D.d 1).toFun t.2.2))),
           by
             have hneg_hom : ∀ (A B : AbGroup) (h : AbHom A B) (x : A.G),
                 h.toFun (A.neg x) = B.neg (h.toFun x) := fun A B h x => by
               have hsum : B.add (h.toFun (A.neg x)) (h.toFun x) = B.zero := by
                 rw [← h.map_add, A.add_left_neg, h.map_zero]
               calc h.toFun (A.neg x)
                   = B.add B.zero (h.toFun (A.neg x)) := (B.zero_add _).symm
                 _ = B.add (B.add (B.neg (h.toFun x)) (h.toFun x)) (h.toFun (A.neg x)) := by
                     rw [B.add_left_neg]
                 _ = B.add (B.neg (h.toFun x)) (B.add (h.toFun x) (h.toFun (A.neg x))) := B.add_assoc _ _ _
                 _ = B.add (B.neg (h.toFun x)) (B.add (h.toFun (A.neg x)) (h.toFun x)) := by
                     rw [B.add_comm (h.toFun x)]
                 _ = B.add (B.neg (h.toFun x)) B.zero := by rw [hsum]
                 _ = B.neg (h.toFun x) := by rw [B.add_comm, B.zero_add]
             have hneg0 : ∀ (A : AbGroup), A.neg A.zero = A.zero := fun A => by
               have := A.add_left_neg A.zero
               rw [A.add_comm, A.zero_add] at this
               exact this
             rw [(D.d 0).map_add, (D.d 0).map_add, hneg_hom, hneg_hom, D.dd 0 t.2.2, hneg0,
               (D.obj 0).add_comm _ (D.obj 0).zero, (D.obj 0).zero_add, f.comm 0 t.1, g.comm 0 t.2.1]⟩
        map_zero := by
          have hneg0 : ∀ (A : AbGroup), A.neg A.zero = A.zero := fun A => by
            have := A.add_left_neg A.zero
            rw [A.add_comm, A.zero_add] at this
            exact this
          apply Subtype.ext
          refine Prod.ext (C.d 0).map_zero (Prod.ext (E.d 0).map_zero ?_)
          show (D.obj 1).add ((D.obj 1).add ((f.map 1).toFun (C.obj 1).zero)
            ((D.obj 1).neg ((g.map 1).toFun (E.obj 1).zero)))
            ((D.obj 1).neg ((D.d 1).toFun (D.obj 2).zero)) = (D.obj 1).zero
          rw [(f.map 1).map_zero, (g.map 1).map_zero, (D.d 1).map_zero, hneg0, (D.obj 1).zero_add,
            (D.obj 1).zero_add]
        map_add := fun p q => by
          have hneg_add : ∀ (A : AbGroup) (x y : A.G), A.neg (A.add x y) = A.add (A.neg x) (A.neg y) :=
            fun A x y => by
              have hsum : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
                rw [A.add_assoc, ← A.add_assoc (A.neg y), A.add_comm (A.neg y) x, A.add_assoc x,
                  A.add_left_neg, A.add_comm x A.zero, A.zero_add, A.add_left_neg]
              calc A.neg (A.add x y)
                  = A.add A.zero (A.neg (A.add x y)) := (A.zero_add _).symm
                _ = A.add (A.add (A.add (A.neg x) (A.neg y)) (A.add x y)) (A.neg (A.add x y)) := by
                    rw [hsum]
                _ = A.add (A.add (A.neg x) (A.neg y)) (A.add (A.add x y) (A.neg (A.add x y))) :=
                    A.add_assoc _ _ _
                _ = A.add (A.add (A.neg x) (A.neg y)) A.zero := by
                    rw [A.add_comm (A.add x y), A.add_left_neg]
                _ = A.add (A.neg x) (A.neg y) := by rw [A.add_comm, A.zero_add]
          apply Subtype.ext
          refine Prod.ext ((C.d 0).map_add p.1 q.1) (Prod.ext ((E.d 0).map_add p.2.1 q.2.1) ?_)
          show (D.obj 1).add ((D.obj 1).add ((f.map 1).toFun ((C.obj 1).add p.1 q.1))
              ((D.obj 1).neg ((g.map 1).toFun ((E.obj 1).add p.2.1 q.2.1))))
              ((D.obj 1).neg ((D.d 1).toFun ((D.obj 2).add p.2.2 q.2.2))) =
            (D.obj 1).add
              ((D.obj 1).add ((D.obj 1).add ((f.map 1).toFun p.1) ((D.obj 1).neg ((g.map 1).toFun p.2.1)))
                ((D.obj 1).neg ((D.d 1).toFun p.2.2)))
              ((D.obj 1).add ((D.obj 1).add ((f.map 1).toFun q.1) ((D.obj 1).neg ((g.map 1).toFun q.2.1)))
                ((D.obj 1).neg ((D.d 1).toFun q.2.2)))
          rw [(f.map 1).map_add, (g.map 1).map_add, (D.d 1).map_add, hneg_add, hneg_add]
          let A := D.obj 1
          let a1 := (f.map 1).toFun p.1; let a2 := (f.map 1).toFun q.1
          let b1 := A.neg ((g.map 1).toFun p.2.1); let b2 := A.neg ((g.map 1).toFun q.2.1)
          let c1 := A.neg ((D.d 1).toFun p.2.2); let c2 := A.neg ((D.d 1).toFun q.2.2)
          have h4 : ∀ u v w z : A.G, A.add (A.add u v) (A.add w z) = A.add (A.add u w) (A.add v z) :=
            fun u v w z => by
              rw [A.add_assoc, ← A.add_assoc v, A.add_comm v w, A.add_assoc w, ← A.add_assoc]
          show A.add (A.add (A.add a1 a2) (A.add b1 b2)) (A.add c1 c2) =
            A.add (A.add (A.add a1 b1) c1) (A.add (A.add a2 b2) c2)
          rw [h4 a1 a2 b1 b2, h4 (A.add a1 b1) (A.add a2 b2) c1 c2] }
    | m + 1 =>
      { toFun := fun t =>
          ((C.d (m + 1)).toFun t.1, (E.d (m + 1)).toFun t.2.1,
            (D.obj (m + 2)).add
              ((D.obj (m + 2)).add ((f.map (m + 2)).toFun t.1) ((D.obj (m + 2)).neg ((g.map (m + 2)).toFun t.2.1)))
              ((D.obj (m + 2)).neg ((D.d (m + 2)).toFun t.2.2)))
        map_zero := by
          have hneg0 : ∀ (A : AbGroup), A.neg A.zero = A.zero := fun A => by
            have := A.add_left_neg A.zero
            rw [A.add_comm, A.zero_add] at this
            exact this
          refine Prod.ext (C.d (m + 1)).map_zero (Prod.ext (E.d (m + 1)).map_zero ?_)
          show (D.obj (m + 2)).add ((D.obj (m + 2)).add ((f.map (m + 2)).toFun (C.obj (m + 2)).zero)
            ((D.obj (m + 2)).neg ((g.map (m + 2)).toFun (E.obj (m + 2)).zero)))
            ((D.obj (m + 2)).neg ((D.d (m + 2)).toFun (D.obj (m + 3)).zero)) = (D.obj (m + 2)).zero
          rw [(f.map (m + 2)).map_zero, (g.map (m + 2)).map_zero, (D.d (m + 2)).map_zero,
            hneg0, (D.obj (m + 2)).zero_add, (D.obj (m + 2)).zero_add]
        map_add := fun p q => by
          have hneg_add : ∀ (A : AbGroup) (x y : A.G), A.neg (A.add x y) = A.add (A.neg x) (A.neg y) :=
            fun A x y => by
              have hsum : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
                rw [A.add_assoc, ← A.add_assoc (A.neg y), A.add_comm (A.neg y) x, A.add_assoc x,
                  A.add_left_neg, A.add_comm x A.zero, A.zero_add, A.add_left_neg]
              calc A.neg (A.add x y)
                  = A.add A.zero (A.neg (A.add x y)) := (A.zero_add _).symm
                _ = A.add (A.add (A.add (A.neg x) (A.neg y)) (A.add x y)) (A.neg (A.add x y)) := by
                    rw [hsum]
                _ = A.add (A.add (A.neg x) (A.neg y)) (A.add (A.add x y) (A.neg (A.add x y))) :=
                    A.add_assoc _ _ _
                _ = A.add (A.add (A.neg x) (A.neg y)) A.zero := by
                    rw [A.add_comm (A.add x y), A.add_left_neg]
                _ = A.add (A.neg x) (A.neg y) := by rw [A.add_comm, A.zero_add]
          refine Prod.ext ((C.d (m + 1)).map_add p.1 q.1) (Prod.ext ((E.d (m + 1)).map_add p.2.1 q.2.1) ?_)
          show (D.obj (m + 2)).add ((D.obj (m + 2)).add ((f.map (m + 2)).toFun ((C.obj (m + 2)).add p.1 q.1))
              ((D.obj (m + 2)).neg ((g.map (m + 2)).toFun ((E.obj (m + 2)).add p.2.1 q.2.1))))
              ((D.obj (m + 2)).neg ((D.d (m + 2)).toFun ((D.obj (m + 3)).add p.2.2 q.2.2))) =
            (D.obj (m + 2)).add
              ((D.obj (m + 2)).add ((D.obj (m + 2)).add ((f.map (m + 2)).toFun p.1) ((D.obj (m + 2)).neg ((g.map (m + 2)).toFun p.2.1)))
                ((D.obj (m + 2)).neg ((D.d (m + 2)).toFun p.2.2)))
              ((D.obj (m + 2)).add ((D.obj (m + 2)).add ((f.map (m + 2)).toFun q.1) ((D.obj (m + 2)).neg ((g.map (m + 2)).toFun q.2.1)))
                ((D.obj (m + 2)).neg ((D.d (m + 2)).toFun q.2.2)))
          rw [(f.map (m + 2)).map_add, (g.map (m + 2)).map_add, (D.d (m + 2)).map_add, hneg_add, hneg_add]
          let A := D.obj (m + 2)
          let a1 := (f.map (m + 2)).toFun p.1; let a2 := (f.map (m + 2)).toFun q.1
          let b1 := A.neg ((g.map (m + 2)).toFun p.2.1); let b2 := A.neg ((g.map (m + 2)).toFun q.2.1)
          let c1 := A.neg ((D.d (m + 2)).toFun p.2.2); let c2 := A.neg ((D.d (m + 2)).toFun q.2.2)
          have h4 : ∀ u v w z : A.G, A.add (A.add u v) (A.add w z) = A.add (A.add u w) (A.add v z) :=
            fun u v w z => by
              rw [A.add_assoc, ← A.add_assoc v, A.add_comm v w, A.add_assoc w, ← A.add_assoc]
          show A.add (A.add (A.add a1 a2) (A.add b1 b2)) (A.add c1 c2) =
            A.add (A.add (A.add a1 b1) c1) (A.add (A.add a2 b2) c2)
          rw [h4 a1 a2 b1 b2, h4 (A.add a1 b1) (A.add a2 b2) c1 c2] }
  dd := fun n t => by
    have hneg_hom : ∀ (A B : AbGroup) (h : AbHom A B) (x : A.G),
        h.toFun (A.neg x) = B.neg (h.toFun x) := fun A B h x => by
      have hsum : B.add (h.toFun (A.neg x)) (h.toFun x) = B.zero := by
        rw [← h.map_add, A.add_left_neg, h.map_zero]
      calc h.toFun (A.neg x)
          = B.add B.zero (h.toFun (A.neg x)) := (B.zero_add _).symm
        _ = B.add (B.add (B.neg (h.toFun x)) (h.toFun x)) (h.toFun (A.neg x)) := by
            rw [B.add_left_neg]
        _ = B.add (B.neg (h.toFun x)) (B.add (h.toFun x) (h.toFun (A.neg x))) := B.add_assoc _ _ _
        _ = B.add (B.neg (h.toFun x)) (B.add (h.toFun (A.neg x)) (h.toFun x)) := by
            rw [B.add_comm (h.toFun x)]
        _ = B.add (B.neg (h.toFun x)) B.zero := by rw [hsum]
        _ = B.neg (h.toFun x) := by rw [B.add_comm, B.zero_add]
    have hneg0 : ∀ (A : AbGroup), A.neg A.zero = A.zero := fun A => by
      have := A.add_left_neg A.zero
      rw [A.add_comm, A.zero_add] at this
      exact this
    have hkill : ∀ (A : AbGroup) (x : A.G), A.add x (A.neg x) = A.zero := fun A x => by
      rw [A.add_comm, A.add_left_neg]
    cases n with
    | zero =>
        apply Subtype.ext
        refine Prod.ext (C.dd 0 t.1) (Prod.ext (E.dd 0 t.2.1) ?_)
        show (D.obj 1).add
          ((D.obj 1).add ((f.map 1).toFun ((C.d 1).toFun t.1))
            ((D.obj 1).neg ((g.map 1).toFun ((E.d 1).toFun t.2.1))))
          ((D.obj 1).neg ((D.d 1).toFun
            ((D.obj 2).add ((D.obj 2).add ((f.map 2).toFun t.1) ((D.obj 2).neg ((g.map 2).toFun t.2.1)))
              ((D.obj 2).neg ((D.d 2).toFun t.2.2))))) = (D.obj 1).zero
        rw [(D.d 1).map_add, (D.d 1).map_add, hneg_hom, hneg_hom, D.dd 1 t.2.2, hneg0,
          (D.obj 1).add_comm _ (D.obj 1).zero, (D.obj 1).zero_add,
          f.comm 1 t.1, g.comm 1 t.2.1, hkill]
    | succ m =>
        refine Prod.ext (C.dd (m + 1) t.1) (Prod.ext (E.dd (m + 1) t.2.1) ?_)
        show (D.obj (m + 2)).add
          ((D.obj (m + 2)).add ((f.map (m + 2)).toFun ((C.d (m + 2)).toFun t.1))
            ((D.obj (m + 2)).neg ((g.map (m + 2)).toFun ((E.d (m + 2)).toFun t.2.1))))
          ((D.obj (m + 2)).neg ((D.d (m + 2)).toFun
            ((D.obj (m + 3)).add ((D.obj (m + 3)).add ((f.map (m + 3)).toFun t.1)
              ((D.obj (m + 3)).neg ((g.map (m + 3)).toFun t.2.1)))
              ((D.obj (m + 3)).neg ((D.d (m + 3)).toFun t.2.2))))) = (D.obj (m + 2)).zero
        rw [(D.d (m + 2)).map_add, (D.d (m + 2)).map_add, hneg_hom, hneg_hom, D.dd (m + 2) t.2.2,
          hneg0, (D.obj (m + 2)).add_comm _ (D.obj (m + 2)).zero, (D.obj (m + 2)).zero_add,
          f.comm (m + 2) t.1, g.comm (m + 2) t.2.1, hkill]

/-- Second projection `C ×^h_D E → E` of the homotopy pullback in `Ch_{\ge 0}`. -/
def homotopyPullbackProj2 {C D E : ChainCpx} (f : ChainMap C D) (g : ChainMap E D) :
    ChainMap (HomotopyPullback f g) E where
  map := fun n =>
    match n with
    | 0 => { toFun := fun t => t.1.2.1, map_zero := rfl, map_add := fun _ _ => rfl }
    | _ + 1 => { toFun := fun t => t.2.1, map_zero := rfl, map_add := fun _ _ => rfl }
  comm := fun n _ => by cases n <;> rfl

/-- Zero abelian group. -/
def zeroAbGroup : AbGroup where
  G := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_left_neg := fun _ => rfl
  add_comm := fun _ _ => rfl

/-- Zero chain complex `0`. -/
def zeroChainCpx : ChainCpx where
  obj := fun _ => zeroAbGroup
  d := fun _ => { toFun := fun _ => PUnit.unit, map_zero := rfl, map_add := fun _ _ => rfl }
  dd := fun _ _ => rfl

/-- Zero chain map `0 → D`. -/
def zeroToChainMap (D : ChainCpx) : ChainMap zeroChainCpx D where
  map := fun n => { toFun := fun _ => (D.obj n).zero, map_zero := rfl, map_add := fun _ _ => ((D.obj n).zero_add _).symm }
  comm := fun n _ => (D.d n).map_zero

/-- Homotopy fiber `hofib(f) = C ×^h_D 0` of a chain map `f : C → D`. -/
def HomotopyFiber {C D : ChainCpx} (f : ChainMap C D) : ChainCpx :=
  HomotopyPullback f (zeroToChainMap D)

/-- Connecting homomorphism `∂_{n+1} : H_{n+1}(D) → H_n(hofib(f))` in the homotopy fiber sequence. -/
def connectingMap {C D : ChainCpx} (f : ChainMap C D) (n : Nat) :
    Homology D (n + 1) → Homology (HomotopyFiber f) n :=
  Quot.lift
    (fun y => Quot.mk _ (match n, y with
      | 0, ⟨yv, hy⟩ =>
          ⟨⟨((C.obj 0).zero, PUnit.unit, yv), by
            have hneg0 : ∀ (A : AbGroup), A.neg A.zero = A.zero := fun A => by
              have := A.add_left_neg A.zero
              rw [A.add_comm, A.zero_add] at this
              exact this
            show (D.obj 0).add ((f.map 0).toFun (C.obj 0).zero) ((D.obj 0).neg (D.obj 0).zero) = (D.d 0).toFun yv
            rw [(f.map 0).map_zero, hneg0, (D.obj 0).zero_add, hy]⟩, trivial⟩
      | m + 1, ⟨yv, hy⟩ =>
          ⟨((C.obj (m + 1)).zero, PUnit.unit, yv), by
            have hneg0 : ∀ (A : AbGroup), A.neg A.zero = A.zero := fun A => by
              have := A.add_left_neg A.zero
              rw [A.add_comm, A.zero_add] at this
              exact this
            cases m with
            | zero =>
                apply Subtype.ext
                refine Prod.ext (C.d 0).map_zero (Prod.ext rfl ?_)
                show (D.obj 1).add ((D.obj 1).add ((f.map 1).toFun (C.obj 1).zero) ((D.obj 1).neg (D.obj 1).zero))
                  ((D.obj 1).neg ((D.d 1).toFun yv)) = (D.obj 1).zero
                rw [(f.map 1).map_zero, hneg0, (D.obj 1).zero_add, hy, hneg0, (D.obj 1).zero_add]
            | succ k =>
                refine Prod.ext (C.d (k + 1)).map_zero (Prod.ext rfl ?_)
                show (D.obj (k + 2)).add ((D.obj (k + 2)).add ((f.map (k + 2)).toFun (C.obj (k + 2)).zero)
                  ((D.obj (k + 2)).neg (D.obj (k + 2)).zero)) ((D.obj (k + 2)).neg ((D.d (k + 2)).toFun yv)) =
                  (D.obj (k + 2)).zero
                rw [(f.map (k + 2)).map_zero, hneg0, (D.obj (k + 2)).zero_add, hy, hneg0, (D.obj (k + 2)).zero_add]⟩))
    (fun a b ⟨w, hw⟩ => by
      have hneg0 : ∀ (A : AbGroup), A.neg A.zero = A.zero := fun A => by
        have := A.add_left_neg A.zero
        rw [A.add_comm, A.zero_add] at this
        exact this
      have hneg_hom : ∀ (A B : AbGroup) (h : AbHom A B) (x : A.G),
          h.toFun (A.neg x) = B.neg (h.toFun x) := fun A B h x => by
        have hsum : B.add (h.toFun (A.neg x)) (h.toFun x) = B.zero := by
          rw [← h.map_add, A.add_left_neg, h.map_zero]
        calc h.toFun (A.neg x)
            = B.add B.zero (h.toFun (A.neg x)) := (B.zero_add _).symm
          _ = B.add (B.add (B.neg (h.toFun x)) (h.toFun x)) (h.toFun (A.neg x)) := by
              rw [B.add_left_neg]
          _ = B.add (B.neg (h.toFun x)) (B.add (h.toFun x) (h.toFun (A.neg x))) := B.add_assoc _ _ _
          _ = B.add (B.neg (h.toFun x)) (B.add (h.toFun (A.neg x)) (h.toFun x)) := by
              rw [B.add_comm (h.toFun x)]
          _ = B.add (B.neg (h.toFun x)) B.zero := by rw [hsum]
          _ = B.neg (h.toFun x) := by rw [B.add_comm, B.zero_add]
      have hneg_neg : ∀ (A : AbGroup) (x : A.G), A.neg (A.neg x) = x := fun A x => by
        calc A.neg (A.neg x)
            = A.add A.zero (A.neg (A.neg x)) := (A.zero_add _).symm
          _ = A.add (A.add x (A.neg x)) (A.neg (A.neg x)) := by rw [A.add_comm x, A.add_left_neg]
          _ = A.add x (A.add (A.neg x) (A.neg (A.neg x))) := A.add_assoc _ _ _
          _ = A.add x A.zero := by rw [A.add_comm (A.neg x), A.add_left_neg]
          _ = x := by rw [A.add_comm, A.zero_add]
      apply Quot.sound
      refine ⟨((C.obj (n + 1)).zero, PUnit.unit, (D.obj (n + 2)).neg w), ?_⟩
      cases n with
      | zero =>
          apply Subtype.ext
          refine Prod.ext ?_ (Prod.ext rfl ?_)
          · show (C.d 0).toFun (C.obj 1).zero = (C.obj 0).add (C.obj 0).zero ((C.obj 0).neg (C.obj 0).zero)
            rw [(C.d 0).map_zero, hneg0, (C.obj 0).zero_add]
          · show (D.obj 1).add ((D.obj 1).add ((f.map 1).toFun (C.obj 1).zero) ((D.obj 1).neg (D.obj 1).zero))
              ((D.obj 1).neg ((D.d 1).toFun ((D.obj 2).neg w))) = (D.obj 1).add a.1 ((D.obj 1).neg b.1)
            rw [(f.map 1).map_zero, hneg0, (D.obj 1).zero_add, hneg_hom, hneg_neg, (D.obj 1).zero_add, hw]
      | succ m =>
          refine Prod.ext ?_ (Prod.ext rfl ?_)
          · show (C.d (m + 1)).toFun (C.obj (m + 2)).zero =
              (C.obj (m + 1)).add (C.obj (m + 1)).zero ((C.obj (m + 1)).neg (C.obj (m + 1)).zero)
            rw [(C.d (m + 1)).map_zero, hneg0, (C.obj (m + 1)).zero_add]
          · show (D.obj (m + 2)).add ((D.obj (m + 2)).add ((f.map (m + 2)).toFun (C.obj (m + 2)).zero)
              ((D.obj (m + 2)).neg (D.obj (m + 2)).zero))
              ((D.obj (m + 2)).neg ((D.d (m + 2)).toFun ((D.obj (m + 3)).neg w))) =
              (D.obj (m + 2)).add a.1 ((D.obj (m + 2)).neg b.1)
            rw [(f.map (m + 2)).map_zero, hneg0, (D.obj (m + 2)).zero_add, hneg_hom, hneg_neg,
              (D.obj (m + 2)).zero_add, hw])

/-- Main theorem for `mo-51649`: exact theory and obstructions for `π_*`-monomorphisms of
presheaves of groupoids (1-stacks) and connective abelian ∞-stacks in all degrees `n : Nat`. -/
theorem main :
    -- (1) Pullback-stable `(0-connected, (-1)-truncated)` image factorization for presheaves of groupoids
    (∀ (C : SmallCat) (X Y : GrpdPrestack C) (F : GrpdPrestackMor X Y),
      (∃ (I : GrpdPrestack C) (E : GrpdPrestackMor X I) (M : GrpdPrestackMor I Y),
        IsPrestackZeroConn E ∧ IsPrestackNegOneTrunc M ∧ M.comp E = F) ∧
      (IsPrestackZeroConn F ∧ IsPrestackNegOneTrunc F ↔ IsPrestackEquiv F) ∧
      (IsPrestackNegOneTrunc F → ∀ (Z : GrpdPrestack C) (J : GrpdPrestackMor Z Y) (U : C.Obj),
        IsGrpdNegOneTrunc (twoFiberProj2 (F.app U) (J.app U)))) ∧
    -- (2) Exact pullback-stability characterization on presheaves of groupoids:
    --     `F` is universally a `π_*`-monomorphism iff `F` is `(-1)`-truncated
    (∀ (C : SmallCat) (X Y : GrpdPrestack C) (F : GrpdPrestackMor X Y),
      (∀ (Z : GrpdPrestack C) (J : GrpdPrestackMor Z Y) (U : C.Obj),
        IsGrpdPiMono (twoFiberProj2 (F.app U) (J.app U))) ↔
      IsPrestackNegOneTrunc F) ∧
    -- (3) Concrete counterexample on every nonempty small category `C` (`* → B(ℤ/2)`):
    --     both `0`-connected and a `π_*`-monomorphism, yet not an equivalence, not `(-1)`-truncated,
    --     and its self-homotopy-pullback fails to be a `π_*`-monomorphism
    (∀ (C : SmallCat), Nonempty C.Obj →
      ∃ (X Y : GrpdPrestack C) (i : GrpdPrestackMor X Y),
        IsPrestackZeroConn i ∧
        IsPrestackPiMono i ∧
        ¬ IsPrestackEquiv i ∧
        ¬ IsPrestackNegOneTrunc i ∧
        ∃ U : C.Obj, ¬ IsGrpdPiMono (twoFiberProj2 (i.app U) (i.app U))) ∧
    -- (4) All higher degrees `n : Nat` (Dold-Kan connective chain complexes):
    --     (a) `f` is a `π_*`-monomorphism iff `∂_{n+1} : H_{n+1}(D) → H_n(hofib f)` is surjective for all `n`
    --     (b) `f` is `(-1)`-truncated iff `hofib f` is acyclic iff every homotopy pullback of `f` is a `π_*`-mono
    (∀ (C D : ChainCpx) (f : ChainMap C D),
      (IsChainPiMono f ↔ ∀ n : Nat, Function.Surjective (connectingMap f n)) ∧
      (IsChainNegOneTrunc f ↔ ∀ n : Nat, Subsingleton (Homology (HomotopyFiber f) n)) ∧
      ((∀ (E : ChainCpx) (g : ChainMap E D), IsChainPiMono (homotopyPullbackProj2 f g)) ↔
        IsChainNegOneTrunc f)) ∧
    -- (5) Concrete higher-degree counterexamples for every `m ≥ 1` (`0 → K(ℤ/2, m)`):
    --     a `π_*`-monomorphism in all degrees `n : Nat`, yet not `(-1)`-truncated and its
    --     homotopy pullback along itself fails to be a `π_*`-monomorphism
    (∀ m : Nat, ∃ D : ChainCpx,
      IsChainPiMono (zeroToChainMap D) ∧
      ¬ IsChainNegOneTrunc (zeroToChainMap D) ∧
      ¬ Subsingleton (Homology (HomotopyFiber (zeroToChainMap D)) m) ∧
      ¬ IsChainPiMono (homotopyPullbackProj2 (zeroToChainMap D) (zeroToChainMap D))) := by
  sorry

end OMA.S_mo_51649
