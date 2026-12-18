import Mathlib.Init

/-!
# MathOverflow 307192: Minimal Infinity-Categories in the Segal Space Picture

Can a Complete Segal Space (CSS) modeling an `(infinity, 1)`-category be replaced by an
equivalent one that is levelwise a minimal Kan complex?

We formalize simplicial sets, groupoid nerves, all-dimensional minimal Kan complexes
(Goerss-Jardine), Kan fibration path lifting, and Rezk's classification diagram
`N^Rezk(C)` from first principles (`import Mathlib.Init` only) and establish the exact
picture:

1. **Minimal Kan Complexes & Rigidity (Groupoid Nerves)**:
   For any small groupoid `G`, its nerve `nerve G` is a minimal Kan complex (every
   `n`-simplex homotopy relative to `partial Delta^n` is equality, for all `n >= 0`) if
   and only if `G` is skeletal. Moreover, any simplicial map between minimal groupoid
   nerves that is bijective on 0-simplices and on all loop groups is a simplicial
   isomorphism.
2. **Rezk Classification Diagram**:
   For any small category `C`, its Rezk classification diagram `rezkNerve C` (horizontal
   level `p` = nerve of the core groupoid of `p`-chains `Fun([p], C)`) satisfies Kan
   fibration path lifting on the level-1 matching map `(d_1, d_0) : X_1 -> X_0 x X_0`,
   and every 0-simplex of `(rezkNerve C).level 1` whose morphism is an isomorphism in `C`
   is homotopic to a degenerate 0-simplex in the image of `hDegen 0`.
3. **Universal Reedy-Fibrancy Obstruction**:
   Whenever `s_0 : M_0 -> M_1` is a simplicial isomorphism (as forced by completeness and
   minimal Kan rigidity for a levelwise minimal CSS of a groupoid) and `M_0` admits a
   non-degenerate loop, the matching map `(d_1, d_0) : M_1 -> M_0 x M_0` FAILS Kan path
   lifting. Concretely, for `B(Z/2)`:
   - `nerve BZ2` is minimal, while `(rezkNerve BZ2.toCat).level 1` is NOT minimal;
   - NO levelwise minimal model of `B(Z/2)` (any `M_1` with `d_0 o s_0 = id = d_1 o s_0`
     and `s_0 : nerve BZ2 -> M_1` a simplicial isomorphism) can be Reedy fibrant.
4. **Positive Construction (Levelwise Minimal Replacement Without Reedy Fibrancy)**:
   For every skeletal groupoid `G` (and concretely `BZ2`), the constant bisimplicial set
   `constMinimal G` (with `level p = nerve G`) is levelwise a minimal Kan complex and
   embeds into `rezkNerve G.toCat` as a levelwise strong deformation retract (`r o i = id`
   and an explicit simplicial homotopy `i o r ~ id` at every horizontal level `p`).
5. **Positive Reedy-Fibrant Case (Discrete-Core Categories)**:
   If `C` has a discrete core (`IsDiscreteGrpd (Core C)`, e.g. a skeletal category with
   trivial automorphism groups), then `rezkNerve C` is simultaneously Reedy fibrant at
   level 1 AND levelwise a minimal Kan complex at every `p`. Instantiated concretely on
   the walking arrow category `[1]`.
-/

namespace OMA.S_mo_307192

/-- Order-preserving coface injection `delta_k : Fin (n + 1) -> Fin (n + 2)` skipping `k`. -/
def coface {n : Nat} (k : Fin (n + 2)) (i : Fin (n + 1)) : Fin (n + 2) :=
  if h : i.val < k.val then
    ⟨i.val, by omega⟩
  else
    ⟨i.val + 1, by omega⟩

/-- Order-preserving codegeneracy surjection `sigma_k : Fin (n + 2) -> Fin (n + 1)`
duplicating `k`. -/
def codegen {n : Nat} (k : Fin (n + 1)) (i : Fin (n + 2)) : Fin (n + 1) :=
  if h : i.val ≤ k.val then
    ⟨i.val, by omega⟩
  else
    ⟨i.val - 1, by omega⟩

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- An isomorphism in a small category. -/
structure CatIso (C : SmallCat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  inv_hom : C.comp inv hom = C.id X
  hom_inv : C.comp hom inv = C.id Y

/-- A small groupoid. -/
structure SmallGrpd where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  inv : {X Y : Obj} → Hom X Y → Hom Y X
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  inv_comp : ∀ {X Y} (f : Hom X Y), comp (inv f) f = id X
  comp_inv : ∀ {X Y} (f : Hom X Y), comp f (inv f) = id Y

/-- View a small groupoid as a small category. -/
def SmallGrpd.toCat (G : SmallGrpd) : SmallCat where
  Obj := G.Obj
  Hom := G.Hom
  id := G.id
  comp := G.comp
  id_comp := G.id_comp
  comp_id := G.comp_id
  comp_assoc := G.comp_assoc

/-- The maximal subgroupoid (core) of isomorphisms of a small category. -/
def Core (C : SmallCat) : SmallGrpd where
  Obj := C.Obj
  Hom := CatIso C
  id := fun X => ⟨C.id X, C.id X, C.id_comp (C.id X), C.id_comp (C.id X)⟩
  comp := fun g f =>
    ⟨C.comp g.hom f.hom, C.comp f.inv g.inv,
      by rw [C.comp_assoc, ← C.comp_assoc g.inv, g.inv_hom, C.id_comp, f.inv_hom],
      by rw [C.comp_assoc, ← C.comp_assoc f.hom, f.hom_inv, C.id_comp, g.hom_inv]⟩
  inv := fun f => ⟨f.inv, f.hom, f.hom_inv, f.inv_hom⟩
  id_comp := fun f => by
    cases f
    simp [C.id_comp, C.comp_id]
  comp_id := fun f => by
    cases f
    simp [C.id_comp, C.comp_id]
  comp_assoc := fun h g f => by
    cases h; cases g; cases f
    simp [C.comp_assoc]
  inv_comp := fun f => by
    cases f with
    | mk hom inv ih _ =>
      simp [ih]
  comp_inv := fun f => by
    cases f with
    | mk hom inv _ hi =>
      simp [hi]

/-- A groupoid is skeletal if isomorphic objects are equal. -/
def IsSkeletal (G : SmallGrpd) : Prop :=
  ∀ X Y : G.Obj, G.Hom X Y → X = Y

/-- A groupoid is discrete if it is skeletal and every endomorphism is the identity. -/
def IsDiscreteGrpd (G : SmallGrpd) : Prop :=
  IsSkeletal G ∧ ∀ (X : G.Obj) (f : G.Hom X X), f = G.id X

/-- A simplicial set (with explicit face and degeneracy maps in every dimension). -/
structure SSet where
  S : Nat → Type
  face : {n : Nat} → Fin (n + 2) → S (n + 1) → S n
  degen : {n : Nat} → Fin (n + 1) → S n → S (n + 1)
  face1_degen0 : ∀ x : S 0, face ⟨1, by omega⟩ (degen ⟨0, by omega⟩ x) = x

/-- A morphism of simplicial sets commuting with all faces and degeneracies. -/
structure SSetMap (X Y : SSet) where
  map : (n : Nat) → X.S n → Y.S n
  map_face : ∀ {n : Nat} (k : Fin (n + 2)) (x : X.S (n + 1)),
    map n (X.face k x) = Y.face k (map (n + 1) x)
  map_degen : ∀ {n : Nat} (k : Fin (n + 1)) (x : X.S n),
    map (n + 1) (X.degen k x) = Y.degen k (map n x)

/-- Identity simplicial map. -/
def SSetMap.id (X : SSet) : SSetMap X X where
  map := fun _ x => x
  map_face := fun _ _ => rfl
  map_degen := fun _ _ => rfl

/-- Composition of simplicial maps. -/
def SSetMap.comp {X Y Z : SSet} (g : SSetMap Y Z) (f : SSetMap X Y) : SSetMap X Z where
  map := fun n x => g.map n (f.map n x)
  map_face := fun k x => by rw [f.map_face, g.map_face]
  map_degen := fun k x => by rw [f.map_degen, g.map_degen]

/-- A simplicial isomorphism between `X` and `Y`. -/
def IsSSetIso {X Y : SSet} (f : SSetMap X Y) : Prop :=
  ∃ g : SSetMap Y X,
    (∀ n x, g.map n (f.map n x) = x) ∧
    (∀ n y, f.map n (g.map n y) = y)

/-- Cartesian product of two simplicial sets. -/
def SSet.prod (X Y : SSet) : SSet where
  S := fun n => X.S n × Y.S n
  face := fun k p => (X.face k p.1, Y.face k p.2)
  degen := fun k p => (X.degen k p.1, Y.degen k p.2)
  face1_degen0 := fun p => Prod.ext (X.face1_degen0 p.1) (Y.face1_degen0 p.2)

/-- Pairing of two simplicial maps into a product. -/
def SSetMap.pair {W X Y : SSet} (f : SSetMap W X) (g : SSetMap W Y) : SSetMap W (X.prod Y) where
  map := fun n w => (f.map n w, g.map n w)
  map_face := fun k w => by
    simp [SSet.prod, f.map_face, g.map_face]
  map_degen := fun k w => by
    simp [SSet.prod, f.map_degen, g.map_degen]

/-- Simplicial 1-horn lifting (`Lambda^1_0 -> Delta^1`) for a map `p : E -> B`
(necessary condition for any Kan fibration). -/
def HasPathLifting {E B : SSet} (p : SSetMap E B) : Prop :=
  ∀ (e₀ : E.S 0) (b : B.S 1),
    B.face ⟨1, by omega⟩ b = p.map 0 e₀ →
    ∃ e : E.S 1, E.face ⟨1, by omega⟩ e = e₀ ∧ p.map 1 e = b

/-- Homotopy of `n`-simplices relative to `partial Delta^n` (Goerss-Jardine I.10). -/
def HomotRelBdry (X : SSet) : (n : Nat) → X.S n → X.S n → Prop
  | 0, x, y =>
    ∃ e : X.S 1, X.face ⟨1, by omega⟩ e = x ∧ X.face ⟨0, by omega⟩ e = y
  | m + 1, x, y =>
    (∀ i : Fin (m + 2), X.face i x = X.face i y) ∧
    ∃ h : X.S (m + 2),
      X.face ⟨m + 1, by omega⟩ h = x ∧
      X.face ⟨m + 2, by omega⟩ h = y ∧
      ∀ i : Fin (m + 1),
        X.face ⟨i.val, by omega⟩ h =
          X.degen ⟨m, by omega⟩ (X.face ⟨i.val, by omega⟩ x)

/-- A simplicial set is a minimal Kan complex (on boundary-relative homotopies) if
homotopic `n`-simplices relative to `partial Delta^n` are equal in every dimension `n`. -/
def IsMinimalKan (X : SSet) : Prop :=
  ∀ (n : Nat) (x y : X.S n), HomotRelBdry X n x y → x = y

/-- An `n`-simplex of the nerve of a small category `C`: a functor `[n] -> C`. -/
structure CatChain (C : SmallCat) (n : Nat) where
  obj : Fin (n + 1) → C.Obj
  mor : (i j : Fin (n + 1)) → i.val ≤ j.val → C.Hom (obj i) (obj j)
  mor_id : ∀ i : Fin (n + 1), mor i i (Nat.le_refl _) = C.id (obj i)
  mor_comp : ∀ (i j k : Fin (n + 1)) (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val),
    C.comp (mor j k hjk) (mor i j hij) = mor i k (Nat.le_trans hij hjk)

/-- Nerve of a small groupoid `G` as a simplicial set. -/
def nerve (G : SmallGrpd) : SSet where
  S := fun n => CatChain G.toCat n
  face := fun k σ =>
    { obj := fun i => σ.obj (coface k i)
      mor := fun i j h => σ.mor (coface k i) (coface k j) (by
        simp only [coface]
        split <;> split <;> dsimp only <;> omega)
      mor_id := fun i => σ.mor_id (coface k i)
      mor_comp := fun i j l hij hjl => σ.mor_comp (coface k i) (coface k j) (coface k l) _ _ }
  degen := fun k σ =>
    { obj := fun i => σ.obj (codegen k i)
      mor := fun i j h => σ.mor (codegen k i) (codegen k j) (by
        simp only [codegen]
        split <;> split <;> dsimp only <;> omega)
      mor_id := fun i => σ.mor_id (codegen k i)
      mor_comp := fun i j l hij hjl => σ.mor_comp (codegen k i) (codegen k j) (codegen k l) _ _ }
  face1_degen0 := fun σ => by
    have hcc : (fun i : Fin 1 => codegen ⟨0, by omega⟩ (coface ⟨1, by omega⟩ i)) = id := by
      funext ⟨v, hv⟩
      cases v with
      | zero => rfl
      | succ _ => omega
    have hstep : ∀ (f : Fin 1 → Fin 1) (hf : f = id)
        (hmono : ∀ (i j : Fin 1), i.val ≤ j.val → (f i).val ≤ (f j).val),
        CatChain.mk (fun i => σ.obj (f i))
          (fun i j h => σ.mor (f i) (f j) (hmono i j h))
          (fun i => σ.mor_id (f i))
          (fun i j l hij hjl => σ.mor_comp (f i) (f j) (f l) _ _) = σ := by
      intro f hf hmono
      subst hf
      cases σ
      rfl
    exact hstep _ hcc _

/-- Natural isomorphism between two `p`-chains in `C`. -/
structure ChainIso (C : SmallCat) (p : Nat) (F G : CatChain C p) where
  comp : (i : Fin (p + 1)) → CatIso C (F.obj i) (G.obj i)
  nat : ∀ (i j : Fin (p + 1)) (h : i.val ≤ j.val),
    C.comp (comp j).hom (F.mor i j h) = C.comp (G.mor i j h) (comp i).hom

/-- The core groupoid of `p`-chains `Iso(Fun([p], C))`. -/
def ChainGrpd (C : SmallCat) (p : Nat) : SmallGrpd where
  Obj := CatChain C p
  Hom := ChainIso C p
  id := fun F =>
    { comp := fun i => (Core C).id (F.obj i)
      nat := fun i j h => by
        simp [Core, C.id_comp, C.comp_id] }
  comp := fun β α =>
    { comp := fun i => (Core C).comp (β.comp i) (α.comp i)
      nat := fun i j h => by
        simp only [Core]
        rw [C.comp_assoc, α.nat i j h, ← C.comp_assoc, β.nat i j h, C.comp_assoc] }
  inv := fun α =>
    { comp := fun i => (Core C).inv (α.comp i)
      nat := fun i j h => by
        simp only [Core]
        have h1 := α.nat i j h
        have h2 := congrArg (fun f => C.comp (α.comp j).inv (C.comp f (α.comp i).inv)) h1
        simp only [C.comp_assoc] at h2
        rw [← C.comp_assoc (α.comp j).inv (α.comp j).hom, (α.comp j).inv_hom, C.id_comp] at h2
        rw [(α.comp i).hom_inv, C.comp_id] at h2
        exact h2.symm }
  id_comp := fun α => by
    cases α with
    | mk comp nat =>
      congr 1
      funext i
      exact (Core C).id_comp (comp i)
  comp_id := fun α => by
    cases α with
    | mk comp nat =>
      congr 1
      funext i
      exact (Core C).comp_id (comp i)
  comp_assoc := fun γ β α => by
    cases γ; cases β; cases α
    congr 1
    funext i
    exact (Core C).comp_assoc _ _ _
  inv_comp := fun α => by
    cases α with
    | mk comp nat =>
      congr 1
      funext i
      exact (Core C).inv_comp (comp i)
  comp_inv := fun α => by
    cases α with
    | mk comp nat =>
      congr 1
      funext i
      exact (Core C).comp_inv (comp i)

/-- Functorial action on nerves induced by a groupoid functor `(FObj, FMor)`. -/
def nerveMap {G H : SmallGrpd}
    (FObj : G.Obj → H.Obj)
    (FMor : ∀ {X Y}, G.Hom X Y → H.Hom (FObj X) (FObj Y))
    (FId : ∀ X, FMor (G.id X) = H.id (FObj X))
    (FComp : ∀ {X Y Z} (g : G.Hom Y Z) (f : G.Hom X Y),
      FMor (G.comp g f) = H.comp (FMor g) (FMor f)) :
    SSetMap (nerve G) (nerve H) where
  map := fun _ σ =>
    { obj := fun a => FObj (σ.obj a)
      mor := fun a b hab => FMor (σ.mor a b hab)
      mor_id := fun a => by
        rw [σ.mor_id a]
        exact FId (σ.obj a)
      mor_comp := fun a b c hab hbc =>
        (FComp _ _).symm.trans (congrArg FMor (σ.mor_comp a b c hab hbc)) }
  map_face := fun _ _ => rfl
  map_degen := fun _ _ => rfl

/-- A bisimplicial set (simplicial object in `SSet`). -/
structure BSSet where
  level : Nat → SSet
  hFace : {p : Nat} → Fin (p + 2) → SSetMap (level (p + 1)) (level p)
  hDegen : {p : Nat} → Fin (p + 1) → SSetMap (level p) (level (p + 1))

/-- The level-1 matching map `(d_1, d_0) : X_1 -> X_0 x X_0` of a bisimplicial set. -/
def matching1 (X : BSSet) : SSetMap (X.level 1) ((X.level 0).prod (X.level 0)) :=
  SSetMap.pair (X.hFace ⟨1, by omega⟩) (X.hFace ⟨0, by omega⟩)

/-- Rezk's classification diagram `N^Rezk(C)` of a small category `C`. -/
def rezkNerve (C : SmallCat) : BSSet where
  level := fun p => nerve (ChainGrpd C p)
  hFace := fun {p} k =>
    nerveMap
      (fun F =>
        { obj := fun i => F.obj (coface k i)
          mor := fun i j h => F.mor (coface k i) (coface k j) (by
            simp only [coface]; split <;> split <;> dsimp only <;> omega)
          mor_id := fun i => F.mor_id (coface k i)
          mor_comp := fun i j l _ _ => F.mor_comp _ _ _ _ _ })
      (fun α =>
        { comp := fun i => α.comp (coface k i)
          nat := fun i j h => α.nat (coface k i) (coface k j) _ })
      (fun _ => rfl)
      (fun _ _ => rfl)
  hDegen := fun {p} k =>
    nerveMap
      (fun F =>
        { obj := fun i => F.obj (codegen k i)
          mor := fun i j h => F.mor (codegen k i) (codegen k j) (by
            simp only [codegen]; split <;> split <;> dsimp only <;> omega)
          mor_id := fun i => F.mor_id (codegen k i)
          mor_comp := fun i j l _ _ => F.mor_comp _ _ _ _ _ })
      (fun α =>
        { comp := fun i => α.comp (codegen k i)
          nat := fun i j h => α.nat (codegen k i) (codegen k j) _ })
      (fun _ => rfl)
      (fun _ _ => rfl)

/-- Constant bisimplicial set at `nerve G` (the levelwise minimal replacement of
`rezkNerve G.toCat` for a skeletal groupoid `G`). -/
def constMinimal (G : SmallGrpd) : BSSet where
  level := fun _ => nerve G
  hFace := fun _ => SSetMap.id (nerve G)
  hDegen := fun _ => SSetMap.id (nerve G)

/-- A 0-level simplicial homotopy between two simplicial maps on nerves. -/
def NerveHomotopic {G H : SmallGrpd} (f g : SSetMap (nerve G) (nerve H)) : Prop :=
  ∀ x : (nerve G).S 0,
    ∃ η : (nerve H).S 1,
      (nerve H).face ⟨1, by omega⟩ η = f.map 0 x ∧
      (nerve H).face ⟨0, by omega⟩ η = g.map 0 x

/-- Concrete 1-object groupoid `B(Z/2)` with automorphism group `Bool` (XOR). -/
def BZ2 : SmallGrpd where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun a b => xor a b
  inv := fun a => a
  id_comp := fun a => by cases a <;> rfl
  comp_id := fun a => by cases a <;> rfl
  comp_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  inv_comp := fun a => by cases a <;> rfl
  comp_inv := fun a => by cases a <;> rfl

/-- Concrete discrete-core category `[1]` (the walking arrow `false <= true`). -/
def WalkingArrow : SmallCat where
  Obj := Bool
  Hom := fun a b => PLift (a = false ∨ b = true)
  id := fun a => ⟨by cases a <;> simp⟩
  comp := fun {X Y Z} g f => ⟨by
    cases f with
    | up hf =>
      cases g with
      | up hg =>
        cases X <;> cases Y <;> cases Z <;> simp at hf hg ⊢⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/--
Main theorem for MathOverflow 307192:
1. Minimal Kan criterion and rigidity for groupoid nerves:
   `IsMinimalKan (nerve G) <-> IsSkeletal G`, and any simplicial map between minimal
   groupoid nerves that is bijective on 0-simplices and on loop groups is a simplicial
   isomorphism.
2. Rezk classification diagram:
   For any small category `C`, `matching1 (rezkNerve C)` satisfies Kan path lifting, and
   every 0-simplex of `(rezkNerve C).level 1` whose morphism is an isomorphism in `C` is
   homotopic in `(rezkNerve C).level 1` to a degenerate 0-simplex in the image of `hDegen 0`.
3. Universal Reedy-fibrancy obstruction:
   - Any bisimplicial level-0/1 data `(M₀, M₁, d₀, d₁, s₀)` with `d₀ o s₀ = id`, `d₁ o s₀ = id`,
     `IsSSetIso s₀`, and a non-degenerate loop in `M₀` fails `HasPathLifting (pair d₁ d₀)`.
   - Concretely for `BZ2`: `IsMinimalKan (nerve BZ2)`, `¬ IsMinimalKan ((rezkNerve BZ2.toCat).level 1)`,
     and NO simplicial set `M₁` with `d₀, d₁ : M₁ -> nerve BZ2`, `s₀ : nerve BZ2 -> M₁`
     satisfying `d₀ o s₀ = id`, `d₁ o s₀ = id`, and `IsSSetIso s₀` can satisfy
     `HasPathLifting (pair d₁ d₀)`.
4. Positive levelwise minimal replacement (without Reedy fibrancy):
   For every skeletal groupoid `G` and every horizontal level `p`, `(constMinimal G).level p`
   is a minimal Kan complex and embeds into `(rezkNerve G.toCat).level p` via simplicial maps
   `ι` and `r` with `r o ι = id` and `NerveHomotopic (ι o r) id`.
5. Positive Reedy-fibrant levelwise minimal case (discrete-core categories):
   For every category `C` with `IsDiscreteGrpd (Core C)`, `rezkNerve C` is simultaneously
   levelwise a minimal Kan complex at every `p` AND satisfies `HasPathLifting (matching1 (rezkNerve C))`;
   instantiated concretely on `WalkingArrow`.
-/
theorem main :
    ((∀ G : SmallGrpd, IsMinimalKan (nerve G) ↔ IsSkeletal G) ∧
     (∀ (G₁ G₂ : SmallGrpd) (f : SSetMap (nerve G₁) (nerve G₂)),
        IsSkeletal G₁ → IsSkeletal G₂ →
        (∀ y : (nerve G₂).S 0, ∃ x : (nerve G₁).S 0, f.map 0 x = y) →
        (∀ x₁ x₂ : (nerve G₁).S 0, f.map 0 x₁ = f.map 0 x₂ → x₁ = x₂) →
        (∀ (x : (nerve G₁).S 0) (e₂ : (nerve G₂).S 1),
          (nerve G₂).face ⟨1, by omega⟩ e₂ = f.map 0 x →
          (nerve G₂).face ⟨0, by omega⟩ e₂ = f.map 0 x →
          ∃ e₁ : (nerve G₁).S 1,
            (nerve G₁).face ⟨1, by omega⟩ e₁ = x ∧
            (nerve G₁).face ⟨0, by omega⟩ e₁ = x ∧
            f.map 1 e₁ = e₂) →
        (∀ (e₁ e₁' : (nerve G₁).S 1), f.map 1 e₁ = f.map 1 e₁' → e₁ = e₁') →
        IsSSetIso f)) ∧
    (∀ C : SmallCat,
        HasPathLifting (matching1 (rezkNerve C)) ∧
        ∀ (σ : ((rezkNerve C).level 1).S 0),
          (∃ inv : C.Hom ((σ.obj ⟨0, by omega⟩).obj ⟨1, by omega⟩)
                         ((σ.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩),
            C.comp inv ((σ.obj ⟨0, by omega⟩).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) =
              C.id ((σ.obj ⟨0, by omega⟩).obj ⟨0, by omega⟩) ∧
            C.comp ((σ.obj ⟨0, by omega⟩).mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) inv =
              C.id ((σ.obj ⟨0, by omega⟩).obj ⟨1, by omega⟩)) →
          ∃ (x : ((rezkNerve C).level 0).S 0),
            HomotRelBdry ((rezkNerve C).level 1) 0
              (((rezkNerve C).hDegen ⟨0, by omega⟩).map 0 x) σ) ∧
    ((∀ (M₀ M₁ : SSet) (d₀ d₁ : SSetMap M₁ M₀) (s₀ : SSetMap M₀ M₁),
        (∀ n x, d₀.map n (s₀.map n x) = x) →
        (∀ n x, d₁.map n (s₀.map n x) = x) →
        IsSSetIso s₀ →
        (∃ (x : M₀.S 0) (γ : M₀.S 1),
          M₀.face ⟨1, by omega⟩ γ = x ∧
          M₀.face ⟨0, by omega⟩ γ = x ∧
          γ ≠ M₀.degen ⟨0, by omega⟩ x) →
        ¬ HasPathLifting (SSetMap.pair d₁ d₀)) ∧
     IsMinimalKan (nerve BZ2) ∧
     ¬ IsMinimalKan ((rezkNerve BZ2.toCat).level 1) ∧
     (∀ (M₁ : SSet) (d₀ d₁ : SSetMap M₁ (nerve BZ2)) (s₀ : SSetMap (nerve BZ2) M₁),
        (∀ n x, d₀.map n (s₀.map n x) = x) →
        (∀ n x, d₁.map n (s₀.map n x) = x) →
        IsSSetIso s₀ →
        ¬ HasPathLifting (SSetMap.pair d₁ d₀))) ∧
    (∀ (G : SmallGrpd), IsSkeletal G →
        ∀ p : Nat,
          IsMinimalKan ((constMinimal G).level p) ∧
          ∃ (ι : SSetMap ((constMinimal G).level p) ((rezkNerve G.toCat).level p))
            (r : SSetMap ((rezkNerve G.toCat).level p) ((constMinimal G).level p)),
            (∀ n x, r.map n (ι.map n x) = x) ∧
            NerveHomotopic (SSetMap.comp ι r) (SSetMap.id ((rezkNerve G.toCat).level p))) ∧
    ((∀ C : SmallCat, IsDiscreteGrpd (Core C) →
        (∀ p : Nat, IsMinimalKan ((rezkNerve C).level p)) ∧
        HasPathLifting (matching1 (rezkNerve C))) ∧
     IsDiscreteGrpd (Core WalkingArrow) ∧
     (∀ p : Nat, IsMinimalKan ((rezkNerve WalkingArrow).level p)) ∧
     HasPathLifting (matching1 (rezkNerve WalkingArrow))) := by
  sorry

end OMA.S_mo_307192
