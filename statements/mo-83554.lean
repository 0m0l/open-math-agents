import Mathlib.Init

/-!
# Étale Homotopy Groups and the Long Exact Sequence of a Fibration (`mo-83554`)

MathOverflow 83554 asks:
1. Whether there is a definition and theory of higher homotopy groups `π_n(X)` (`n > 1`)
   for algebraic varieties/schemes analogous to Grothendieck's étale fundamental group
   `π_1^{et}(X)`.
2. Whether there is a non-trivial long exact sequence
   `⋯ → π_2(B) → π_1(F) → π_1(E) → π_1(B) → π_0(F) → π_0(E) → π_0(B)`
   for a fibration `F → E → B`.
3. Whether there is a simple concrete example where the connecting map `π_2(B) → π_1(F)`
   is non-trivial.

The affirmative answer is given by Artin–Mazur / Friedlander étale homotopy theory, which
models the étale homotopy type of a scheme as a pro-simplicial set (cofiltered diagram of
Kan complexes) whose homotopy groups form pro-groups, together with the long exact sequence
of a Kan fibration and the concrete algebraic Hopf / `G_m`-torsor fibration
`G_m → A² \ {0} → P¹`, whose homotopy type in degrees `≤ 2` is realized integrally and at
every finite level `Z/mZ` of the Artin–Mazur profinite tower by the universal
`K(A, 1)`-fibration `K(A, 1) → E K(A, 1) → K(A, 2)`.

This file formalizes from first principles:
- Simplicial sets (`SSet`), simplicial maps (`SSetMap`), Kan fibrations (`IsKanFibration`),
  Kan complexes (`IsKanComplex`), and simplicial fibers (`FiberSSet`).
- Combinatorial homotopy sets/groups `Pi0`, `Pi1`, `Pi2` defined directly as quotients of
  0-simplices, 1-loops, and 2-spheres modulo Kan homotopy, with induced maps and connecting
  maps `partial2 : Pi2 B → Pi1 F` and `partial1 : Pi1 B → Pi0 F`.
- Cofiltered pro-Kan fibrations (`ProKanFibration`), modeling Artin–Mazur étale homotopy
  types of fibrations of schemes, with levelwise exactness and naturality.
- The concrete abelian-group cochain/cocycle Kan fibration `K(A, 1) → E K(A, 1) → K(A, 2)`
  realized integrally (`A = Int`) and as the profinite Artin–Mazur tower (`A = ZMod m`
  for `m ≥ 1`), where `partial2 : Pi2(K(A, 2)) → Pi1(K(A, 1))` is a bijection `A ≃ A`
  (hence strictly non-trivial for `A = Int` and for every `m ≥ 2`).
-/

namespace OMA.S_mo_83554

/-! ### Part 1: Simplicial Sets, Kan Fibrations, and Fibers -/

/-- A simplicial set given by `n`-simplices, face maps `d_i`, and degeneracy maps `s_i`
satisfying all simplicial identities. -/
structure SSet where
  obj : Nat → Type
  face : (n : Nat) → Fin (n + 2) → obj (n + 1) → obj n
  degen : (n : Nat) → Fin (n + 1) → obj n → obj (n + 1)
  face_face : ∀ (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 3)),
    i.val < j.val → ∀ x : obj (n + 2),
      face n i (face (n + 1) j x) =
      face n ⟨j.val - 1, by omega⟩ (face (n + 1) ⟨i.val, by omega⟩ x)
  face_degen_lt : ∀ (k : Nat) (i : Fin (k + 3)) (j : Fin (k + 2))
    (hij : i.val < j.val) (x : obj (k + 1)),
      face (k + 1) i (degen (k + 1) j x) =
      degen k ⟨j.val - 1, by omega⟩ (face k ⟨i.val, by omega⟩ x)
  face_degen_eq : ∀ (n : Nat) (i : Fin (n + 1)) (x : obj n),
    face n ⟨i.val, by omega⟩ (degen n i x) = x
  face_degen_succ : ∀ (n : Nat) (i : Fin (n + 1)) (x : obj n),
    face n ⟨i.val + 1, by omega⟩ (degen n i x) = x
  face_degen_gt : ∀ (k : Nat) (i : Fin (k + 3)) (j : Fin (k + 2))
    (hji : j.val + 1 < i.val) (x : obj (k + 1)),
      face (k + 1) i (degen (k + 1) j x) =
      degen k ⟨j.val, by omega⟩ (face k ⟨i.val - 1, by omega⟩ x)
  degen_degen : ∀ (n : Nat) (i j : Fin (n + 1)),
    i.val ≤ j.val → ∀ x : obj n,
      degen (n + 1) ⟨i.val, by omega⟩ (degen n j x) =
      degen (n + 1) ⟨j.val + 1, by omega⟩ (degen n i x)

/-- A morphism of simplicial sets commuting with all face and degeneracy maps. -/
structure SSetMap (X Y : SSet) where
  map : (n : Nat) → X.obj n → Y.obj n
  map_face : ∀ (n : Nat) (i : Fin (n + 2)) (x : X.obj (n + 1)),
    map n (X.face n i x) = Y.face n i (map (n + 1) x)
  map_degen : ∀ (n : Nat) (i : Fin (n + 1)) (x : X.obj n),
    map (n + 1) (X.degen n i x) = Y.degen n i (map n x)

/-- Iterated `s_0`-degeneracy of a 0-simplex `x0` into degree `n`. -/
def degPt (X : SSet) (x0 : X.obj 0) : (n : Nat) → X.obj n
  | 0 => x0
  | n + 1 => X.degen n ⟨0, Nat.zero_lt_succ n⟩ (degPt X x0 n)

/-- A pointed simplicial set. -/
structure PointedSSet where
  sset : SSet
  pt : sset.obj 0

/-- A pointed simplicial map. -/
structure PointedSSetMap (X Y : PointedSSet) extends SSetMap X.sset Y.sset where
  map_pt : map 0 X.pt = Y.pt

/-- Terminal simplicial set `Δ⁰` (one simplex in every degree). -/
def terminalSSet : SSet where
  obj _ := Unit
  face _ _ _ := ()
  degen _ _ _ := ()
  face_face _ _ _ _ _ := rfl
  face_degen_lt _ _ _ _ _ := rfl
  face_degen_eq _ _ _ := rfl
  face_degen_succ _ _ _ := rfl
  face_degen_gt _ _ _ _ _ := rfl
  degen_degen _ _ _ _ _ := rfl

/-- Unique simplicial map to the terminal simplicial set. -/
def toTerminal (X : SSet) : SSetMap X terminalSSet where
  map _ _ := ()
  map_face _ _ _ := rfl
  map_degen _ _ _ := rfl

/-- Kan fibration condition in dimensions 1, 2, and 3 (governing `π_0`, `π_1`, `π_2` and the
connecting homomorphisms `∂_1`, `∂_2`). -/
structure IsKanFibration {E B : SSet} (p : SSetMap E B) : Prop where
  fill1 : ∀ (k : Fin 2) (e : E.obj 0) (b : B.obj 1),
    p.map 0 e = B.face 0 ⟨1 - k.val, by omega⟩ b →
    ∃ x : E.obj 1, p.map 1 x = b ∧ E.face 0 ⟨1 - k.val, by omega⟩ x = e
  fill2 : ∀ (k : Fin 3) (f : (i : Fin 3) → i ≠ k → E.obj 1) (b : B.obj 2),
    (∀ (i : Fin 3) (hi : i ≠ k), p.map 1 (f i hi) = B.face 1 i b) →
    (∀ (i j : Fin 3) (hi : i ≠ k) (hj : j ≠ k) (hij : i.val < j.val),
      E.face 0 ⟨i.val, by omega⟩ (f j hj) =
      E.face 0 ⟨j.val - 1, by omega⟩ (f i hi)) →
    ∃ x : E.obj 2, p.map 2 x = b ∧ ∀ (i : Fin 3) (hi : i ≠ k), E.face 1 i x = f i hi
  fill3 : ∀ (k : Fin 4) (f : (i : Fin 4) → i ≠ k → E.obj 2) (b : B.obj 3),
    (∀ (i : Fin 4) (hi : i ≠ k), p.map 2 (f i hi) = B.face 2 i b) →
    (∀ (i j : Fin 4) (hi : i ≠ k) (hj : j ≠ k) (hij : i.val < j.val),
      E.face 1 ⟨i.val, by omega⟩ (f j hj) =
      E.face 1 ⟨j.val - 1, by omega⟩ (f i hi)) →
    ∃ x : E.obj 3, p.map 3 x = b ∧ ∀ (i : Fin 4) (hi : i ≠ k), E.face 2 i x = f i hi

/-- A Kan complex (simplicial set whose map to the terminal simplicial set is a Kan fibration). -/
def IsKanComplex (X : SSet) : Prop :=
  IsKanFibration (toTerminal X)

/-- Simplicial fiber of `p : E → B` over a basepoint `b0 : B.obj 0`. -/
def FiberSSet {E B : SSet} (p : SSetMap E B) (b0 : B.obj 0) : SSet where
  obj n := { x : E.obj n // p.map n x = degPt B b0 n }
  face n i x := ⟨E.face n i x.val, by
    rw [p.map_face, x.property]
    have hrec : ∀ (r : Nat) (j : Fin (r + 2)),
        B.face r j (degPt B b0 (r + 1)) = degPt B b0 r := by
      intro r
      induction r with
      | zero =>
        intro j
        match j with
        | ⟨0, _⟩ => exact B.face_degen_eq 0 ⟨0, by decide⟩ b0
        | ⟨1, _⟩ => exact B.face_degen_succ 0 ⟨0, by decide⟩ b0
      | succ r' ih =>
        intro j
        match j with
        | ⟨0, _⟩ => exact B.face_degen_eq (r' + 1) ⟨0, by omega⟩ (degPt B b0 (r' + 1))
        | ⟨1, _⟩ => exact B.face_degen_succ (r' + 1) ⟨0, by omega⟩ (degPt B b0 (r' + 1))
        | ⟨q + 2, hq⟩ =>
          have h2 := B.face_degen_gt r' ⟨q + 2, hq⟩ ⟨0, by omega⟩ (show 0 + 1 < q + 2 by omega) (degPt B b0 (r' + 1))
          change B.face (r' + 1) ⟨q + 2, hq⟩ (B.degen (r' + 1) ⟨0, by omega⟩ (degPt B b0 (r' + 1))) = degPt B b0 (r' + 1)
          rw [h2]
          exact congrArg (B.degen r' ⟨0, by omega⟩) (ih ⟨q + 1, by omega⟩)
    exact hrec n i⟩
  degen n i x := ⟨E.degen n i x.val, by
    rw [p.map_degen, x.property]
    have hrec : ∀ (r : Nat) (j : Fin (r + 1)),
        B.degen r j (degPt B b0 r) = degPt B b0 (r + 1) := by
      intro r
      induction r with
      | zero =>
        intro j
        match j with
        | ⟨0, _⟩ => rfl
      | succ r' ih =>
        intro j
        cases j with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ v' =>
            have h1 := B.degen_degen r' ⟨0, by omega⟩ ⟨v', by omega⟩ (Nat.zero_le _) (degPt B b0 r')
            rw [ih ⟨v', by omega⟩] at h1
            exact h1.symm
    exact hrec n i⟩
  face_face n i j h x := Subtype.ext (E.face_face n i j h x.val)
  face_degen_lt k i j h x := Subtype.ext (E.face_degen_lt k i j h x.val)
  face_degen_eq n i x := Subtype.ext (E.face_degen_eq n i x.val)
  face_degen_succ n i x := Subtype.ext (E.face_degen_succ n i x.val)
  face_degen_gt k i j h x := Subtype.ext (E.face_degen_gt k i j h x.val)
  degen_degen n i j h x := Subtype.ext (E.degen_degen n i j h x.val)

/-- Pointed fiber of a pointed map `p : E → B`. -/
def PointedFiber {E B : PointedSSet} (p : PointedSSetMap E B) : PointedSSet where
  sset := FiberSSet p.toSSetMap B.pt
  pt := ⟨E.pt, p.map_pt⟩

/-- Canonical pointed inclusion `i : F ↪ E` of the fiber. -/
def fiberIncl {E B : PointedSSet} (p : PointedSSetMap E B) :
    PointedSSetMap (PointedFiber p) E where
  map _ x := x.val
  map_face _ _ _ := rfl
  map_degen _ _ _ := rfl
  map_pt := rfl

/-! ### Part 2: Combinatorial Homotopy Groups `π_0`, `π_1`, `π_2` -/

/-- Homotopy relation on 0-simplices: `x ~_0 y` iff there is a 1-simplex from `x` to `y`. -/
def Pi0Rel (X : SSet) (x y : X.obj 0) : Prop :=
  ∃ e : X.obj 1, X.face 0 ⟨1, by decide⟩ e = x ∧ X.face 0 ⟨0, by decide⟩ e = y

/-- Set of path components `π_0(X) = X_0 / ~_0`. -/
def Pi0 (X : SSet) : Type :=
  Quot (Pi0Rel X)

/-- Canonical class in `π_0(X)`. -/
def pi0Mk {X : SSet} (x : X.obj 0) : Pi0 X :=
  Quot.mk (Pi0Rel X) x

/-- Pointed 1-loops in `X` at `X.pt`. -/
def Loop1 (X : PointedSSet) : Type :=
  { e : X.sset.obj 1 //
      X.sset.face 0 ⟨0, by decide⟩ e = X.pt ∧
      X.sset.face 0 ⟨1, by decide⟩ e = X.pt }

/-- Basepoint (constant) 1-loop `s_0(x_0)`. -/
def loop1One (X : PointedSSet) : Loop1 X :=
  ⟨degPt X.sset X.pt 1,
    X.sset.face_degen_eq 0 ⟨0, by decide⟩ X.pt,
    X.sset.face_degen_succ 0 ⟨0, by decide⟩ X.pt⟩

/-- Combinatorial homotopy relation on 1-loops: `e1 ~_1 e2` via a 2-simplex `σ` with
`d_2 σ = e1`, `d_1 σ = e2`, `d_0 σ = s_0(x_0)`. -/
def Pi1Rel (X : PointedSSet) (e1 e2 : Loop1 X) : Prop :=
  ∃ σ : X.sset.obj 2,
    X.sset.face 1 ⟨2, by decide⟩ σ = e1.val ∧
    X.sset.face 1 ⟨1, by decide⟩ σ = e2.val ∧
    X.sset.face 1 ⟨0, by decide⟩ σ = degPt X.sset X.pt 1

/-- Fundamental group `π_1(X, x_0) = Loop1(X) / ~_1`. -/
def Pi1 (X : PointedSSet) : Type :=
  Quot (Pi1Rel X)

/-- Canonical class in `π_1(X, x_0)`. -/
def pi1Mk {X : PointedSSet} (e : Loop1 X) : Pi1 X :=
  Quot.mk (Pi1Rel X) e

/-- Basepoint identity element of `π_1(X, x_0)`. -/
def pi1One (X : PointedSSet) : Pi1 X :=
  pi1Mk (loop1One X)

/-- Pointed 2-spheres in `X` at `X.pt`. -/
def Sphere2 (X : PointedSSet) : Type :=
  { α : X.sset.obj 2 //
      X.sset.face 1 ⟨0, by decide⟩ α = degPt X.sset X.pt 1 ∧
      X.sset.face 1 ⟨1, by decide⟩ α = degPt X.sset X.pt 1 ∧
      X.sset.face 1 ⟨2, by decide⟩ α = degPt X.sset X.pt 1 }

/-- Basepoint (constant) 2-sphere `s_0(s_0(x_0))`. -/
def sphere2One (X : PointedSSet) : Sphere2 X :=
  ⟨degPt X.sset X.pt 2,
    X.sset.face_degen_eq 1 ⟨0, by decide⟩ (degPt X.sset X.pt 1),
    X.sset.face_degen_succ 1 ⟨0, by decide⟩ (degPt X.sset X.pt 1),
    by
      have h := X.sset.face_degen_gt 0 ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) (degPt X.sset X.pt 1)
      change X.sset.face 1 ⟨2, by decide⟩ (X.sset.degen 1 ⟨0, by decide⟩ (degPt X.sset X.pt 1)) = degPt X.sset X.pt 1
      rw [h]
      exact congrArg (X.sset.degen 0 ⟨0, by decide⟩) (X.sset.face_degen_succ 0 ⟨0, by decide⟩ X.pt)⟩

/-- Combinatorial homotopy relation on 2-spheres: `α ~_2 β` via a 3-simplex `τ` with
`d_3 τ = α`, `d_2 τ = β`, `d_1 τ = d_0 τ = s_0^2(x_0)`. -/
def Pi2Rel (X : PointedSSet) (α β : Sphere2 X) : Prop :=
  ∃ τ : X.sset.obj 3,
    X.sset.face 2 ⟨3, by decide⟩ τ = α.val ∧
    X.sset.face 2 ⟨2, by decide⟩ τ = β.val ∧
    X.sset.face 2 ⟨1, by decide⟩ τ = degPt X.sset X.pt 2 ∧
    X.sset.face 2 ⟨0, by decide⟩ τ = degPt X.sset X.pt 2

/-- Second homotopy group `π_2(X, x_0) = Sphere2(X) / ~_2`. -/
def Pi2 (X : PointedSSet) : Type :=
  Quot (Pi2Rel X)

/-- Canonical class in `π_2(X, x_0)`. -/
def pi2Mk {X : PointedSSet} (α : Sphere2 X) : Pi2 X :=
  Quot.mk (Pi2Rel X) α

/-- Basepoint identity element of `π_2(X, x_0)`. -/
def pi2One (X : PointedSSet) : Pi2 X :=
  pi2Mk (sphere2One X)

/-- Induced map on `π_0`. -/
def pi0Map {X Y : SSet} (f : SSetMap X Y) : Pi0 X → Pi0 Y :=
  Quot.lift (fun x => pi0Mk (f.map 0 x)) (fun _ _ ⟨e, h1, h0⟩ =>
    Quot.sound ⟨f.map 1 e, by rw [← f.map_face, h1], by rw [← f.map_face, h0]⟩)

/-- Induced map on `π_1`. -/
def pi1Map {X Y : PointedSSet} (f : PointedSSetMap X Y) : Pi1 X → Pi1 Y :=
  Quot.lift
    (fun e => pi1Mk ⟨f.map 1 e.val,
      by rw [← f.map_face, e.property.1, f.map_pt],
      by rw [← f.map_face, e.property.2, f.map_pt]⟩)
    (fun _ _ ⟨σ, h2, h1, h0⟩ =>
      Quot.sound ⟨f.map 2 σ,
        by rw [← f.map_face, h2],
        by rw [← f.map_face, h1],
        by rw [← f.map_face, h0]; dsimp only [degPt]; rw [f.map_degen, f.map_pt]⟩)

/-- Induced map on `π_2`. -/
def pi2Map {X Y : PointedSSet} (f : PointedSSetMap X Y) : Pi2 X → Pi2 Y :=
  Quot.lift
    (fun α => pi2Mk ⟨f.map 2 α.val,
      by rw [← f.map_face, α.property.1]; dsimp only [degPt]; rw [f.map_degen, f.map_pt],
      by rw [← f.map_face, α.property.2.1]; dsimp only [degPt]; rw [f.map_degen, f.map_pt],
      by rw [← f.map_face, α.property.2.2]; dsimp only [degPt]; rw [f.map_degen, f.map_pt]⟩)
    (fun _ _ ⟨τ, h3, h2, h1, h0⟩ =>
      Quot.sound ⟨f.map 3 τ,
        by rw [← f.map_face, h3],
        by rw [← f.map_face, h2],
        by rw [← f.map_face, h1]; dsimp only [degPt]; rw [f.map_degen, f.map_degen, f.map_pt],
        by rw [← f.map_face, h0]; dsimp only [degPt]; rw [f.map_degen, f.map_degen, f.map_pt]⟩)

/-- Exactness of a 3-term sequence of pointed sets/groups `A --f--> B --g--> C` at `B`. -/
def IsPointedExact {A B C : Type} (c0 : C) (f : A → B) (g : B → C) : Prop :=
  ∀ b : B, g b = c0 ↔ ∃ a : A, f a = b

/-- Exactness data for the homotopy long exact sequence of a pointed Kan fibration `F → E → B`
through degree 2. -/
def HasHomotopyLES {E B : PointedSSet} (p : PointedSSetMap E B) : Prop :=
  let F := PointedFiber p
  let i := fiberIncl p
  ∃ (d2 : Pi2 B → Pi1 F) (d1 : Pi1 B → Pi0 F.sset),
    IsPointedExact (pi1One F) (pi2Map p) d2 ∧
    IsPointedExact (pi1One E) d2 (pi1Map i) ∧
    IsPointedExact (pi1One B) (pi1Map i) (pi1Map p) ∧
    IsPointedExact (pi0Mk F.pt) (pi1Map p) d1 ∧
    IsPointedExact (pi0Mk E.pt) d1 (pi0Map i.toSSetMap)

/-! ### Part 3: Pro-Kan Fibrations (Artin–Mazur Étale Homotopy Framework) -/

/-- A cofiltered indexing preorder (modeling the hypercovering category `HR(X)` or
profinite quotient system `ℕ^×` in Artin–Mazur étale homotopy theory). -/
structure CofilteredIdx where
  Idx : Type
  le : Idx → Idx → Prop
  le_refl : ∀ i, le i i
  le_trans : ∀ {i j k}, le i j → le j k → le i k
  cofiltered : ∀ i j, ∃ k, le k i ∧ le k j

/-- A pro-Kan fibration over a cofiltered index `I`: a cofiltered diagram of pointed Kan
fibrations `F_i → E_i → B_i` with commutative transition squares. -/
structure ProKanFibration (I : CofilteredIdx) where
  E : I.Idx → PointedSSet
  B : I.Idx → PointedSSet
  p : (i : I.Idx) → PointedSSetMap (E i) (B i)
  isFib : ∀ i, IsKanFibration (p i).toSSetMap
  isKanB : ∀ i, IsKanComplex (B i).sset
  transE : ∀ {i j}, I.le i j → PointedSSetMap (E i) (E j)
  transB : ∀ {i j}, I.le i j → PointedSSetMap (B i) (B j)
  comm : ∀ {i j} (h : I.le i j) (n : Nat) (x : (E i).sset.obj n),
    (p j).map n ((transE h).map n x) = (transB h).map n ((p i).map n x)

/-! ### Part 4: Concrete Universal `K(A, 1) → E K(A, 1) → K(A, 2)` Fibration
(Modeling `G_m → A² \ {0} → P¹` Integrally and as a Profinite Artin–Mazur Tower) -/

/-- A minimal first-principles abelian group structure (carrier + operations + axioms). -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- The additive group `ℤ`. -/
def intAbGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg

/-- The finite cyclic group `ℤ / mℤ` for `m ≥ 1`. -/
def zmodAbGrp (m : Nat) (hm : 0 < m) : AbGrp where
  Carrier := Fin m
  zero := ⟨0, hm⟩
  add a b := ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩
  neg a := ⟨(m - a.val % m) % m, Nat.mod_lt _ hm⟩
  add_assoc a b c := Fin.ext (by
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  zero_add a := Fin.ext (by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt])
  add_comm a b := Fin.ext (by dsimp only; rw [Nat.add_comm])
  add_left_neg a := Fin.ext (by
    dsimp only
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_add_mod]
    have hlt : a.val < m := a.isLt
    have heq : m - a.val + a.val = m := by omega
    rw [heq, Nat.mod_self])

/-- Order-preserving face insertion `δ_i : Fin (n + 1) → Fin (n + 2)` skipping `i`. -/
def deltaMap (n : Nat) (i : Fin (n + 2)) (k : Fin (n + 1)) : Fin (n + 2) :=
  if h : k.val < i.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

/-- Order-preserving degeneracy surjection `σ_i : Fin (n + 2) → Fin (n + 1)` repeating `i`. -/
def sigmaMap (n : Nat) (i : Fin (n + 1)) (k : Fin (n + 2)) : Fin (n + 1) :=
  if h : k.val ≤ i.val then ⟨k.val, by omega⟩ else ⟨k.val - 1, by omega⟩

/-- Alternating normalized 1-cochains on `Δ^n` with coefficients in `A`: total space `E K(A, 1)`. -/
def Cochain1 (A : AbGrp) (n : Nat) : Type :=
  { c : Fin (n + 1) → Fin (n + 1) → A.Carrier //
      (∀ i, c i i = A.zero) ∧ (∀ i j, c j i = A.neg (c i j)) }

/-- Alternating normalized 2-cocycles on `Δ^n` with coefficients in `A`: base space `K(A, 2)`. -/
def Cocycle2 (A : AbGrp) (n : Nat) : Type :=
  { f : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → A.Carrier //
      (∀ i j, f i i j = A.zero) ∧
      (∀ i j, f i j j = A.zero) ∧
      (∀ i j, f i j i = A.zero) ∧
      (∀ i j k, f j i k = A.neg (f i j k)) ∧
      (∀ i j k, f i k j = A.neg (f i j k)) ∧
      (∀ i j k l,
        A.add (f j k l) (A.add (A.neg (f i k l)) (A.add (f i j l) (A.neg (f i j k)))) = A.zero) }

/-- Simplicial set `E K(A, 1)` of alternating normalized 1-cochains. -/
def EK1SSet (A : AbGrp) : SSet where
  obj n := Cochain1 A n
  face n i c := ⟨fun u v => c.val (deltaMap n i u) (deltaMap n i v),
    fun u => c.property.1 _, fun u v => c.property.2 _ _⟩
  degen n i c := ⟨fun u v => c.val (sigmaMap n i u) (sigmaMap n i v),
    fun u => c.property.1 _, fun u v => c.property.2 _ _⟩
  face_face n i j h c := Subtype.ext (funext fun u => funext fun v => by
    have hdm : ∀ w : Fin (n + 1),
        deltaMap (n + 1) j (deltaMap n i w) =
        deltaMap (n + 1) ⟨i.val, by omega⟩ (deltaMap n ⟨j.val - 1, by omega⟩ w) := fun w => by
      apply Fin.ext
      have hd : ∀ (m : Nat) (a : Fin (m + 2)) (b : Fin (m + 1)),
          (deltaMap m a b).val = if b.val < a.val then b.val else b.val + 1 := fun m a b => by
        dsimp only [deltaMap]; split <;> rfl
      simp only [hd]
      repeat (first | split | omega)
    dsimp only; rw [hdm u, hdm v])
  face_degen_lt k i j h c := by
      apply Subtype.ext; funext u; funext v; dsimp only
      have hsd : ∀ w : Fin (k + 2),
          sigmaMap (k + 1) j (deltaMap (k + 1) i w) =
          deltaMap k ⟨i.val, by omega⟩ (sigmaMap k ⟨j.val - 1, by omega⟩ w) := fun w => by
        apply Fin.ext
        have hd : ∀ (m : Nat) (a : Fin (m + 2)) (b : Fin (m + 1)),
            (deltaMap m a b).val = if b.val < a.val then b.val else b.val + 1 := fun m a b => by
          dsimp only [deltaMap]; split <;> rfl
        have hs : ∀ (m : Nat) (a : Fin (m + 1)) (b : Fin (m + 2)),
            (sigmaMap m a b).val = if b.val ≤ a.val then b.val else b.val - 1 := fun m a b => by
          dsimp only [sigmaMap]; split <;> rfl
        simp only [hd, hs]
        repeat (first | split | omega)
      rw [hsd u, hsd v]
  face_degen_eq n i c := Subtype.ext (funext fun u => funext fun v => by
    have hsd : ∀ w : Fin (n + 1), sigmaMap n i (deltaMap n ⟨i.val, by omega⟩ w) = w := fun w => by
      apply Fin.ext
      have hd : ∀ (m : Nat) (a : Fin (m + 2)) (b : Fin (m + 1)),
          (deltaMap m a b).val = if b.val < a.val then b.val else b.val + 1 := fun m a b => by
        dsimp only [deltaMap]; split <;> rfl
      have hs : ∀ (m : Nat) (a : Fin (m + 1)) (b : Fin (m + 2)),
          (sigmaMap m a b).val = if b.val ≤ a.val then b.val else b.val - 1 := fun m a b => by
        dsimp only [sigmaMap]; split <;> rfl
      simp only [hd, hs]
      repeat (first | split | omega)
    dsimp only; rw [hsd u, hsd v])
  face_degen_succ n i c := Subtype.ext (funext fun u => funext fun v => by
    have hsd : ∀ w : Fin (n + 1), sigmaMap n i (deltaMap n ⟨i.val + 1, by omega⟩ w) = w := fun w => by
      apply Fin.ext
      have hd : ∀ (m : Nat) (a : Fin (m + 2)) (b : Fin (m + 1)),
          (deltaMap m a b).val = if b.val < a.val then b.val else b.val + 1 := fun m a b => by
        dsimp only [deltaMap]; split <;> rfl
      have hs : ∀ (m : Nat) (a : Fin (m + 1)) (b : Fin (m + 2)),
          (sigmaMap m a b).val = if b.val ≤ a.val then b.val else b.val - 1 := fun m a b => by
        dsimp only [sigmaMap]; split <;> rfl
      simp only [hd, hs]
      repeat (first | split | omega)
    dsimp only; rw [hsd u, hsd v])
  face_degen_gt k i j h c := by
      apply Subtype.ext; funext u; funext v; dsimp only
      have hsd : ∀ w : Fin (k + 2),
          sigmaMap (k + 1) j (deltaMap (k + 1) i w) =
          deltaMap k ⟨i.val - 1, by omega⟩ (sigmaMap k ⟨j.val, by omega⟩ w) := fun w => by
        apply Fin.ext
        have hd : ∀ (m : Nat) (a : Fin (m + 2)) (b : Fin (m + 1)),
            (deltaMap m a b).val = if b.val < a.val then b.val else b.val + 1 := fun m a b => by
          dsimp only [deltaMap]; split <;> rfl
        have hs : ∀ (m : Nat) (a : Fin (m + 1)) (b : Fin (m + 2)),
            (sigmaMap m a b).val = if b.val ≤ a.val then b.val else b.val - 1 := fun m a b => by
          dsimp only [sigmaMap]; split <;> rfl
        simp only [hd, hs]
        repeat (first | split | omega)
      rw [hsd u, hsd v]
  degen_degen n i j h c := Subtype.ext (funext fun u => funext fun v => by
    have hss : ∀ w : Fin (n + 3),
        sigmaMap n j (sigmaMap (n + 1) ⟨i.val, by omega⟩ w) =
        sigmaMap n i (sigmaMap (n + 1) ⟨j.val + 1, by omega⟩ w) := fun w => by
      apply Fin.ext
      have hs : ∀ (m : Nat) (a : Fin (m + 1)) (b : Fin (m + 2)),
          (sigmaMap m a b).val = if b.val ≤ a.val then b.val else b.val - 1 := fun m a b => by
        dsimp only [sigmaMap]; split <;> rfl
      simp only [hs]
      repeat (first | split | omega)
    dsimp only; rw [hss u, hss v])

/-- Simplicial set `K(A, 2)` of alternating normalized 2-cocycles. -/
def K2SSet (A : AbGrp) : SSet where
  obj n := Cocycle2 A n
  face n i f := ⟨fun u v w => f.val (deltaMap n i u) (deltaMap n i v) (deltaMap n i w),
    fun u v => f.property.1 _ _,
    fun u v => f.property.2.1 _ _,
    fun u v => f.property.2.2.1 _ _,
    fun u v w => f.property.2.2.2.1 _ _ _,
    fun u v w => f.property.2.2.2.2.1 _ _ _,
    fun a b c d => f.property.2.2.2.2.2 _ _ _ _⟩
  degen n i f := ⟨fun u v w => f.val (sigmaMap n i u) (sigmaMap n i v) (sigmaMap n i w),
    fun u v => f.property.1 _ _,
    fun u v => f.property.2.1 _ _,
    fun u v => f.property.2.2.1 _ _,
    fun u v w => f.property.2.2.2.1 _ _ _,
    fun u v w => f.property.2.2.2.2.1 _ _ _,
    fun a b c d => f.property.2.2.2.2.2 _ _ _ _⟩
  face_face n i j h f := Subtype.ext (funext fun u => funext fun v => funext fun w => by
    have hdm : ∀ r : Fin (n + 1),
        deltaMap (n + 1) j (deltaMap n i r) =
        deltaMap (n + 1) ⟨i.val, by omega⟩ (deltaMap n ⟨j.val - 1, by omega⟩ r) := fun r => by
      apply Fin.ext
      have hd : ∀ (m : Nat) (a : Fin (m + 2)) (b : Fin (m + 1)),
          (deltaMap m a b).val = if b.val < a.val then b.val else b.val + 1 := fun m a b => by
        dsimp only [deltaMap]; split <;> rfl
      simp only [hd]
      repeat (first | split | omega)
    dsimp only; rw [hdm u, hdm v, hdm w])
  face_degen_lt k i j h f := by
      apply Subtype.ext; funext u; funext v; funext w; dsimp only
      have hsd : ∀ r : Fin (k + 2),
          sigmaMap (k + 1) j (deltaMap (k + 1) i r) =
          deltaMap k ⟨i.val, by omega⟩ (sigmaMap k ⟨j.val - 1, by omega⟩ r) := fun r => by
        apply Fin.ext
        have hd : ∀ (m : Nat) (a : Fin (m + 2)) (b : Fin (m + 1)),
            (deltaMap m a b).val = if b.val < a.val then b.val else b.val + 1 := fun m a b => by
          dsimp only [deltaMap]; split <;> rfl
        have hs : ∀ (m : Nat) (a : Fin (m + 1)) (b : Fin (m + 2)),
            (sigmaMap m a b).val = if b.val ≤ a.val then b.val else b.val - 1 := fun m a b => by
          dsimp only [sigmaMap]; split <;> rfl
        simp only [hd, hs]
        repeat (first | split | omega)
      rw [hsd u, hsd v, hsd w]
  face_degen_eq n i f := Subtype.ext (funext fun u => funext fun v => funext fun w => by
    have hsd : ∀ r : Fin (n + 1), sigmaMap n i (deltaMap n ⟨i.val, by omega⟩ r) = r := fun r => by
      apply Fin.ext
      have hd : ∀ (m : Nat) (a : Fin (m + 2)) (b : Fin (m + 1)),
          (deltaMap m a b).val = if b.val < a.val then b.val else b.val + 1 := fun m a b => by
        dsimp only [deltaMap]; split <;> rfl
      have hs : ∀ (m : Nat) (a : Fin (m + 1)) (b : Fin (m + 2)),
          (sigmaMap m a b).val = if b.val ≤ a.val then b.val else b.val - 1 := fun m a b => by
        dsimp only [sigmaMap]; split <;> rfl
      simp only [hd, hs]
      repeat (first | split | omega)
    dsimp only; rw [hsd u, hsd v, hsd w])
  face_degen_succ n i f := Subtype.ext (funext fun u => funext fun v => funext fun w => by
    have hsd : ∀ r : Fin (n + 1), sigmaMap n i (deltaMap n ⟨i.val + 1, by omega⟩ r) = r := fun r => by
      apply Fin.ext
      have hd : ∀ (m : Nat) (a : Fin (m + 2)) (b : Fin (m + 1)),
          (deltaMap m a b).val = if b.val < a.val then b.val else b.val + 1 := fun m a b => by
        dsimp only [deltaMap]; split <;> rfl
      have hs : ∀ (m : Nat) (a : Fin (m + 1)) (b : Fin (m + 2)),
          (sigmaMap m a b).val = if b.val ≤ a.val then b.val else b.val - 1 := fun m a b => by
        dsimp only [sigmaMap]; split <;> rfl
      simp only [hd, hs]
      repeat (first | split | omega)
    dsimp only; rw [hsd u, hsd v, hsd w])
  face_degen_gt k i j h f := by
      apply Subtype.ext; funext u; funext v; funext w; dsimp only
      have hsd : ∀ r : Fin (k + 2),
          sigmaMap (k + 1) j (deltaMap (k + 1) i r) =
          deltaMap k ⟨i.val - 1, by omega⟩ (sigmaMap k ⟨j.val, by omega⟩ r) := fun r => by
        apply Fin.ext
        have hd : ∀ (m : Nat) (a : Fin (m + 2)) (b : Fin (m + 1)),
            (deltaMap m a b).val = if b.val < a.val then b.val else b.val + 1 := fun m a b => by
          dsimp only [deltaMap]; split <;> rfl
        have hs : ∀ (m : Nat) (a : Fin (m + 1)) (b : Fin (m + 2)),
            (sigmaMap m a b).val = if b.val ≤ a.val then b.val else b.val - 1 := fun m a b => by
          dsimp only [sigmaMap]; split <;> rfl
        simp only [hd, hs]
        repeat (first | split | omega)
      rw [hsd u, hsd v, hsd w]
  degen_degen n i j h f := Subtype.ext (funext fun u => funext fun v => funext fun w => by
    have hss : ∀ r : Fin (n + 3),
        sigmaMap n j (sigmaMap (n + 1) ⟨i.val, by omega⟩ r) =
        sigmaMap n i (sigmaMap (n + 1) ⟨j.val + 1, by omega⟩ r) := fun r => by
      apply Fin.ext
      have hs : ∀ (m : Nat) (a : Fin (m + 1)) (b : Fin (m + 2)),
          (sigmaMap m a b).val = if b.val ≤ a.val then b.val else b.val - 1 := fun m a b => by
        dsimp only [sigmaMap]; split <;> rfl
      simp only [hs]
      repeat (first | split | omega)
    dsimp only; rw [hss u, hss v, hss w])

/-- Pointed total space `E K(A, 1)`. -/
def EK1Pointed (A : AbGrp) : PointedSSet where
  sset := EK1SSet A
  pt := ⟨fun _ _ => A.zero, fun _ => rfl, fun _ _ => by
    have h := A.add_left_neg A.zero
    rw [A.add_comm, A.zero_add] at h; exact h.symm⟩

/-- Pointed base space `K(A, 2)`. -/
def K2Pointed (A : AbGrp) : PointedSSet where
  sset := K2SSet A
  pt := ⟨fun _ _ _ => A.zero,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => by
      have h := A.add_left_neg A.zero
      rw [A.add_comm, A.zero_add] at h; exact h.symm,
    fun _ _ _ => by
      have h := A.add_left_neg A.zero
      rw [A.add_comm, A.zero_add] at h; exact h.symm,
    fun _ _ _ _ => by
      have hneg0 : A.neg A.zero = A.zero := by
        have h := A.add_left_neg A.zero
        rw [A.add_comm, A.zero_add] at h; exact h
      rw [hneg0, A.zero_add, A.zero_add, A.zero_add]⟩

/-- Coboundary fibration `p_A : E K(A, 1) → K(A, 2)`, `(δc)(u, v, w) = c(v, w) - c(u, w) + c(u, v)`. -/
def coboundaryMap (A : AbGrp) : PointedSSetMap (EK1Pointed A) (K2Pointed A) where
  map _ c :=
    let add_zero : ∀ x, A.add x A.zero = x := fun x => by
      rw [A.add_comm, A.zero_add]
    let add_right_neg : ∀ x, A.add x (A.neg x) = A.zero := fun x => by
      rw [A.add_comm, A.add_left_neg]
    let neg_zero : A.neg A.zero = A.zero := by
      have h := A.add_left_neg A.zero; rw [add_zero] at h; exact h
    let neg_add : ∀ x y, A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := fun x y => by
      have h1 : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
        rw [A.add_assoc, ← A.add_assoc (A.neg y) x y, A.add_comm (A.neg y) x,
          A.add_assoc x (A.neg y) y, A.add_left_neg, add_zero, A.add_left_neg]
      have h2 := congrArg (fun z => A.add z (A.neg (A.add x y))) h1
      rw [A.add_assoc, add_right_neg, add_zero, A.zero_add] at h2
      exact h2.symm
    let neg_neg : ∀ x, A.neg (A.neg x) = x := fun x => by
      have h := congrArg (A.add (A.neg (A.neg x))) (A.add_left_neg x)
      rw [← A.add_assoc, A.add_left_neg, A.zero_add, add_zero] at h
      exact h.symm
    ⟨fun u v w => A.add (c.val v w) (A.add (A.neg (c.val u w)) (c.val u v)),
      fun u v => by
        dsimp only
        rw [c.property.1 u, add_zero, add_right_neg],
      fun u v => by
        dsimp only
        rw [c.property.1 v, A.zero_add, A.add_left_neg],
      fun u v => by
        dsimp only
        rw [c.property.1 u, neg_zero, A.zero_add, c.property.2 u v, A.add_left_neg],
      fun u v w => by
        dsimp only
        rw [neg_add, neg_add, neg_neg, c.property.2 u v,
          A.add_comm (A.neg (c.val v w)) (A.add (c.val u w) (A.neg (c.val u v))),
          A.add_assoc, A.add_comm (A.neg (c.val u v)) (A.neg (c.val v w)), ← A.add_assoc,
          A.add_comm (c.val u w) (A.neg (c.val v w))],
      fun u v w => by
        dsimp only
        rw [neg_add, neg_add, neg_neg, c.property.2 v w, A.add_comm (c.val u w) (A.neg (c.val u v))],
      fun i j k l => by
        dsimp only
        rw [neg_add, neg_add, neg_neg, neg_add, neg_add, neg_neg]
        have h12 : ∀ a b c d, A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := fun a b c d => by
          rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]
        have cancel6 : ∀ x1 x2 x3 x4 x5 x6 : A.Carrier,
            A.add (A.add x1 (A.add (A.neg x2) x3))
              (A.add (A.add (A.neg x1) (A.add x4 (A.neg x5)))
                (A.add (A.add x2 (A.add (A.neg x4) x6))
                  (A.add (A.neg x3) (A.add x5 (A.neg x6))))) = A.zero := by
          intro x1 x2 x3 x4 x5 x6
          rw [← A.add_assoc (A.add x1 (A.add (A.neg x2) x3)) (A.add (A.neg x1) (A.add x4 (A.neg x5)))]
          rw [h12 x1 _ (A.neg x1) _, add_right_neg, A.zero_add]
          rw [h12 (A.neg x2) x3 x4 (A.neg x5)]
          rw [h12 x2 (A.add (A.neg x4) x6) (A.neg x3) (A.add x5 (A.neg x6))]
          rw [h12 (A.add (A.neg x2) x4) (A.add x3 (A.neg x5)) (A.add x2 (A.neg x3))
              (A.add (A.add (A.neg x4) x6) (A.add x5 (A.neg x6)))]
          rw [h12 (A.neg x2) x4 x2 (A.neg x3), A.add_left_neg, A.zero_add]
          rw [h12 (A.neg x4) x6 x5 (A.neg x6), add_right_neg, add_zero]
          rw [h12 x3 (A.neg x5) (A.neg x4) x5, A.add_left_neg, add_zero]
          rw [A.add_comm x3 (A.neg x4), h12 x4 (A.neg x3) (A.neg x4) x3,
            add_right_neg, A.add_left_neg, A.zero_add]
        exact cancel6 (c.val k l) (c.val j l) (c.val j k) (c.val i l) (c.val i k) (c.val i j)⟩
  map_face _ _ _ := Subtype.ext (funext fun _ => funext fun _ => funext fun _ => rfl)
  map_degen _ _ _ := Subtype.ext (funext fun _ => funext fun _ => funext fun _ => rfl)
  map_pt := Subtype.ext (funext fun _ => funext fun _ => funext fun _ => by
    show A.add A.zero (A.add (A.neg A.zero) A.zero) = A.zero
    have hneg0 : A.neg A.zero = A.zero := by
      have h := A.add_left_neg A.zero
      rw [A.add_comm, A.zero_add] at h; exact h
    rw [hneg0, A.zero_add, A.zero_add])

/-- Positive integers ordered by divisibility (`m | n` as `le n m`), the cofiltered index
for profinite completions in Artin–Mazur étale homotopy theory. -/
def profiniteIdx : CofilteredIdx where
  Idx := { m : Nat // 0 < m }
  le a b := ∃ k : Nat, a.val = b.val * k
  le_refl a := ⟨1, (Nat.mul_one a.val).symm⟩
  le_trans := fun ⟨k1, h1⟩ ⟨k2, h2⟩ => ⟨k2 * k1, by rw [h1, h2, Nat.mul_assoc]⟩
  cofiltered a b := ⟨⟨a.val * b.val, Nat.mul_pos a.property b.property⟩,
    ⟨b.val, rfl⟩, ⟨a.val, Nat.mul_comm a.val b.val⟩⟩

/--
Main theorem for `mo-83554` (*pi_1 of algebraic varieties and long exact sequence of a fibration*):
1. **General Kan fibration theory**: For every pointed Kan fibration `p : E → B` over a Kan
   complex `B`, the simplicial fiber `F = PointedFiber p` is a Kan complex and `p` admits a
   complete homotopy long exact sequence
   `π_2(E) → π_2(B) --d2--> π_1(F) → π_1(E) → π_1(B) --d1--> π_0(F) → π_0(E)`
   with exactness at all five middle terms.
2. **Pro-Kan (Artin–Mazur étale homotopy) theory**: Every cofiltered pro-Kan fibration
   `{F_i → E_i → B_i}_{i ∈ I}` induces a levelwise homotopy long exact sequence at every
   index `i ∈ I`, and there exists an explicit profinite Artin–Mazur pro-Kan fibration
   over `profiniteIdx` whose level `m` is `K(ℤ/mℤ, 1) → E K(ℤ/mℤ, 1) → K(ℤ/mℤ, 2)`.
3. **Concrete non-trivial algebraic example (`G_m → A² \ {0} → P¹`)**: For every abelian
   group `A` (in particular `A = ℤ` and `A = ℤ/mℤ` for every `m ≥ 1`), the coboundary map
   `p_A : E K(A, 1) → K(A, 2)` is a Kan fibration over the Kan complex `K(A, 2)` such that
   `π_2(K(A, 2)) ≃ A`, `π_1(PointedFiber p_A) ≃ A`, `π_1(E K(A, 1)) = 1`, `π_1(K(A, 2)) = 1`,
   `π_0(PointedFiber p_A) = *`, and the connecting homomorphism
   `d2 : π_2(K(A, 2)) → π_1(PointedFiber p_A)` is a bijection (hence strictly non-trivial
   whenever `A` has a nonzero element, e.g. `A = ℤ` and `A = ℤ/mℤ` for all `m ≥ 2`).
-/
theorem main :
    (∀ {E B : PointedSSet} (p : PointedSSetMap E B),
      IsKanFibration p.toSSetMap → IsKanComplex B.sset →
      IsKanComplex (PointedFiber p).sset ∧ HasHomotopyLES p) ∧
    (∀ {I : CofilteredIdx} (P : ProKanFibration I) (i : I.Idx),
      IsKanComplex (PointedFiber (P.p i)).sset ∧ HasHomotopyLES (P.p i)) ∧
    (∃ (transE : ∀ {i j : profiniteIdx.Idx}, profiniteIdx.le i j →
          PointedSSetMap (EK1Pointed (zmodAbGrp i.val i.property))
                         (EK1Pointed (zmodAbGrp j.val j.property)))
       (transB : ∀ {i j : profiniteIdx.Idx}, profiniteIdx.le i j →
          PointedSSetMap (K2Pointed (zmodAbGrp i.val i.property))
                         (K2Pointed (zmodAbGrp j.val j.property))),
      ∀ {i j : profiniteIdx.Idx} (h : profiniteIdx.le i j) (n : Nat)
        (x : (EK1Pointed (zmodAbGrp i.val i.property)).sset.obj n),
        (coboundaryMap (zmodAbGrp j.val j.property)).map n ((transE h).map n x) =
        (transB h).map n ((coboundaryMap (zmodAbGrp i.val i.property)).map n x)) ∧
    (∀ A : AbGrp,
      IsKanFibration (coboundaryMap A).toSSetMap ∧
      IsKanComplex (K2SSet A) ∧
      (∀ x : Pi2 (EK1Pointed A), x = pi2One (EK1Pointed A)) ∧
      (∀ x : Pi1 (EK1Pointed A), x = pi1One (EK1Pointed A)) ∧
      (∀ x : Pi1 (K2Pointed A), x = pi1One (K2Pointed A)) ∧
      (∀ x : Pi0 (PointedFiber (coboundaryMap A)).sset,
        x = pi0Mk (PointedFiber (coboundaryMap A)).pt) ∧
      ∃ (d2 : Pi2 (K2Pointed A) → Pi1 (PointedFiber (coboundaryMap A)))
        (d1 : Pi1 (K2Pointed A) → Pi0 (PointedFiber (coboundaryMap A)).sset)
        (eB : Pi2 (K2Pointed A) → A.Carrier)
        (eB_inv : A.Carrier → Pi2 (K2Pointed A))
        (eF : Pi1 (PointedFiber (coboundaryMap A)) → A.Carrier)
        (eF_inv : A.Carrier → Pi1 (PointedFiber (coboundaryMap A))),
        IsPointedExact (pi1One (PointedFiber (coboundaryMap A)))
          (pi2Map (coboundaryMap A)) d2 ∧
        IsPointedExact (pi1One (EK1Pointed A))
          d2 (pi1Map (fiberIncl (coboundaryMap A))) ∧
        IsPointedExact (pi1One (K2Pointed A))
          (pi1Map (fiberIncl (coboundaryMap A))) (pi1Map (coboundaryMap A)) ∧
        IsPointedExact (pi0Mk (PointedFiber (coboundaryMap A)).pt)
          (pi1Map (coboundaryMap A)) d1 ∧
        IsPointedExact (pi0Mk (EK1Pointed A).pt)
          d1 (pi0Map (fiberIncl (coboundaryMap A)).toSSetMap) ∧
        (∀ x, eB_inv (eB x) = x) ∧ (∀ a, eB (eB_inv a) = a) ∧
        (∀ y, eF_inv (eF y) = y) ∧ (∀ a, eF (eF_inv a) = a) ∧
        (∀ a : A.Carrier, eF (d2 (eB_inv a)) = a)) ∧
    (∃ (a : intAbGrp.Carrier), a ≠ intAbGrp.zero) ∧
    (∀ (m : Nat) (hm : 2 ≤ m), ∃ (a : (zmodAbGrp m (by omega)).Carrier),
      a ≠ (zmodAbGrp m (by omega)).zero) := by
  sorry

end OMA.S_mo_83554
