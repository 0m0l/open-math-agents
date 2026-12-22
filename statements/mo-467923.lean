import Mathlib.Init

/-!
# Coherence of the Graphical Language for Pivotal Categories (MO 467923)

Formalization of Selinger's Theorem 4.14 (*A Survey of Graphical Languages for
Monoidal Categories*, Section 4.2): coherence of the planar graphical language
for pivotal categories, including:

1. **Free Strict Pivotal Category** `PivTerm O S u v` modulo the algebraic
   pivotal congruence `PivEq` (category, strict monoidal, left/right snake
   identities, and pivotal $180^\circ$ box-rotation axiom `leftMate = rightMate`).
2. **Planar Graphical Semantics** `PlanarForest O` capturing exact planar isotopy
   in $\mathbb{R}^2$: an oriented non-crossing planar matching together with
   per-face multisets of nested oriented Jordan curves (`ClosedLoop O`, up to
   multiset equivalence `ForestEq`), equipped with a purely combinatorial
   evaluation `evalPlanar` and geometric realization `partnerIdx : Nat → Nat`.
3. **Theorem `main`**:
   - **Soundness & Completeness** (`PivEq t₁ t₂ ↔ ForestEq (evalPlanar t₁) (evalPlanar t₂)`)
     for pure pivotal diagrams over any object alphabet `O : Type`.
   - **Non-Crossing Geometric Faithfulness**: `partnerIdx` maps every `PlanarForest O`
     to a fixed-point-free, color-preserving, polarity-reversing, strictly
     non-crossing involution on `0 .. f.boundary.length - 1`, uniquely determining
     the underlying open-wire matching (`eraseLoops`).
   - **Planar Isotopy Separations**:
     (a) CW vs. CCW loop separation (`¬ PivEq (cwLoop a) (ccwLoop a)` — planar vs. spherical),
     (b) Planar face separation (a closed loop on the left of a wire is not equal to
         one on the right of the wire),
     (c) Jordan nesting separation (a loop nested inside another loop is not equal to
         two disjoint loops side by side).
   - **General Signature Box-Rotation Coherence & Universal Property**: for any
     signature `S` of morphism boxes, `leftMate f ≈ rightMate f`,
     `leftMate (leftMate f) ≈ f`, contravariant functoriality on composition and
     tensor, and universal interpretation into any strict pivotal category
     `StrictPivotalCat`.
-/

namespace OMA.S_mo_467923

/-- Wire orientation (polarity): `pos` represents `A`, `neg` represents `A*`. -/
inductive Pol where
  | pos : Pol
  | neg : Pol
  deriving DecidableEq, Repr

/-- Flip wire orientation (`A ↔ A*`). -/
def Pol.flip : Pol → Pol
  | .pos => .neg
  | .neg => .pos

/-- Dual of a single polarized wire. -/
def dualWire {O : Type} (x : O × Pol) : O × Pol :=
  (x.1, x.2.flip)

/-- Dual of a word of polarized wires: `(u ⊗ v)* = v* ⊗ u*`, `I* = I`, `w** = w`. -/
def dualWord {O : Type} (w : List (O × Pol)) : List (O × Pol) :=
  (w.map dualWire).reverse

/-- A signature of morphism boxes over an object alphabet `O`. -/
structure BoxSig (O : Type) where
  Box : Type
  dom : Box → List (O × Pol)
  cod : Box → List (O × Pol)

/-- The empty signature (no morphism boxes; pure pivotal string diagrams). -/
def EmptySig (O : Type) : BoxSig O where
  Box := Empty
  dom := Empty.elim
  cod := Empty.elim

/-- Syntax of morphisms in the free strict pivotal category over `(O, S)`. -/
inductive PivTerm (O : Type) (S : BoxSig O) : List (O × Pol) → List (O × Pol) → Type where
  | id (w : List (O × Pol)) : PivTerm O S w w
  | box (b : S.Box) : PivTerm O S (S.dom b) (S.cod b)
  | rew {u₁ u₂ v₁ v₂ : List (O × Pol)} (hu : u₁ = u₂) (hv : v₁ = v₂)
      (f : PivTerm O S u₁ v₁) : PivTerm O S u₂ v₂
  | comp {u v w : List (O × Pol)} (g : PivTerm O S v w) (f : PivTerm O S u v) :
      PivTerm O S u w
  | tens {u₁ v₁ u₂ v₂ : List (O × Pol)} (f : PivTerm O S u₁ v₁) (g : PivTerm O S u₂ v₂) :
      PivTerm O S (u₁ ++ u₂) (v₁ ++ v₂)
  | cup (x : O × Pol) : PivTerm O S [] [dualWire x, x]
  | cap (x : O × Pol) : PivTerm O S [x, dualWire x] []

/-- Word-level cup `η_w : [] → dualWord w ++ w`. -/
def cupW {O : Type} {S : BoxSig O} : (w : List (O × Pol)) → PivTerm O S [] (dualWord w ++ w)
  | [] => .id []
  | x :: xs =>
      have hdom : dualWord xs ++ ([] ++ xs) = dualWord xs ++ xs := by simp
      have hcod : dualWord xs ++ ([dualWire x, x] ++ xs) = dualWord (x :: xs) ++ (x :: xs) := by
        simp [dualWord]
      .comp
        (.rew hdom hcod (.tens (.id (dualWord xs)) (.tens (.cup x) (.id xs))))
        (cupW xs)

/-- Word-level cap `ε_w : w ++ dualWord w → []`. -/
def capW {O : Type} {S : BoxSig O} : (w : List (O × Pol)) → PivTerm O S (w ++ dualWord w) []
  | [] => .id []
  | x :: xs =>
      have hdom : [x] ++ ((xs ++ dualWord xs) ++ [dualWire x]) = (x :: xs) ++ dualWord (x :: xs) := by
        simp [dualWord]
      have hcod : [x] ++ ([] ++ [dualWire x]) = [x, dualWire x] := by simp
      .comp
        (.cap x)
        (.rew hdom hcod (.tens (.id [x]) (.tens (capW xs) (.id [dualWire x]))))

/-- Left mate ($180^\circ$ counterclockwise rotation) `f*_L : dualWord v → dualWord u`. -/
def leftMate {O : Type} {S : BoxSig O} {u v : List (O × Pol)}
    (f : PivTerm O S u v) : PivTerm O S (dualWord v) (dualWord u) :=
  have h1 : [] ++ dualWord v = dualWord v := rfl
  have h2 : (dualWord u ++ u) ++ dualWord v = dualWord u ++ (u ++ dualWord v) := List.append_assoc _ _ _
  have h3 : dualWord u ++ (v ++ dualWord v) = dualWord u ++ (v ++ dualWord v) := rfl
  have h4 : dualWord u ++ [] = dualWord u := List.append_nil _
  .comp
    (.rew h3 h4 (.tens (.id (dualWord u)) (capW v)))
    (.comp
      (.tens (.id (dualWord u)) (.tens f (.id (dualWord v))))
      (.rew h1 h2 (.tens (cupW u) (.id (dualWord v)))))

/-- Right mate ($180^\circ$ clockwise rotation) `f*_R : dualWord v → dualWord u`. -/
def rightMate {O : Type} {S : BoxSig O} {u v : List (O × Pol)}
    (f : PivTerm O S u v) : PivTerm O S (dualWord v) (dualWord u) :=
  have hdd : ∀ w : List (O × Pol), dualWord (dualWord w) = w := fun w => by
    unfold dualWord
    rw [List.map_reverse, List.reverse_reverse, List.map_map]
    have h : (dualWire ∘ dualWire : O × Pol → O × Pol) = id := by
      funext x; cases x with | mk a p => cases p <;> rfl
    rw [h, List.map_id]
  have h1 : dualWord v ++ [] = dualWord v := List.append_nil _
  have h2 : dualWord v ++ (dualWord (dualWord u) ++ dualWord u) =
      (dualWord v ++ u) ++ dualWord u := by
    rw [hdd u, List.append_assoc]
  have h3 : (dualWord v ++ dualWord (dualWord v)) ++ dualWord u =
      (dualWord v ++ v) ++ dualWord u := by
    rw [hdd v]
  have h4 : [] ++ dualWord u = dualWord u := rfl
  .comp
    (.rew h3 h4 (.tens (capW (dualWord v)) (.id (dualWord u))))
    (.comp
      (.tens (.tens (.id (dualWord v)) f) (.id (dualWord u)))
      (.rew h1 h2 (.tens (.id (dualWord v)) (cupW (dualWord u)))))

/-- Clockwise closed loop on object `a : O`: `ε_{a*} ∘ η_a : [] → []`. -/
def cwLoop {O : Type} {S : BoxSig O} (a : O) : PivTerm O S [] [] :=
  .comp (.cap (a, .neg)) (.cup (a, .pos))

/-- Counterclockwise closed loop on object `a : O`: `ε_a ∘ η_{a*} : [] → []`. -/
def ccwLoop {O : Type} {S : BoxSig O} (a : O) : PivTerm O S [] [] :=
  .comp (.cap (a, .pos)) (.cup (a, .neg))

/-- Nested clockwise loop: `cwLoop a` enclosed inside `cwLoop b`. -/
def nestedCwLoop {O : Type} {S : BoxSig O} (b a : O) : PivTerm O S [] [] :=
  have h1 : [(b, .neg)] ++ ([] ++ [(b, .pos)]) = [dualWire (b, .pos), (b, .pos)] := rfl
  .comp (.cap (b, .neg))
    (.comp
      (.rew h1 h1 (.tens (.id [(b, .neg)]) (.tens (cwLoop a) (.id [(b, .pos)]))))
      (.cup (b, .pos)))

/-- Algebraic pivotal category congruence `PivEq` on `PivTerm O S u v`. -/
inductive PivEq {O : Type} {S : BoxSig O} :
    {u v : List (O × Pol)} → PivTerm O S u v → PivTerm O S u v → Prop where
  | refl {u v} (f : PivTerm O S u v) : PivEq f f
  | symm {u v} {f g : PivTerm O S u v} : PivEq f g → PivEq g f
  | trans {u v} {f g h : PivTerm O S u v} : PivEq f g → PivEq g h → PivEq f h
  | comp_congr {u v w} {g₁ g₂ : PivTerm O S v w} {f₁ f₂ : PivTerm O S u v} :
      PivEq g₁ g₂ → PivEq f₁ f₂ → PivEq (.comp g₁ f₁) (.comp g₂ f₂)
  | tens_congr {u₁ v₁ u₂ v₂} {f₁ f₂ : PivTerm O S u₁ v₁} {g₁ g₂ : PivTerm O S u₂ v₂} :
      PivEq f₁ f₂ → PivEq g₁ g₂ → PivEq (.tens f₁ g₁) (.tens f₂ g₂)
  | rew_congr {u₁ u₂ v₁ v₂} (hu : u₁ = u₂) (hv : v₁ = v₂) {f g : PivTerm O S u₁ v₁} :
      PivEq f g → PivEq (.rew hu hv f) (.rew hu hv g)
  -- Cast / transport laws (proof-irrelevant list equalities)
  | rew_rfl {u v} (f : PivTerm O S u v) : PivEq (.rew rfl rfl f) f
  | rew_rew {u₁ u₂ u₃ v₁ v₂ v₃} (hu₁ : u₁ = u₂) (hv₁ : v₁ = v₂)
      (hu₂ : u₂ = u₃) (hv₂ : v₂ = v₃) (f : PivTerm O S u₁ v₁) :
      PivEq (.rew hu₂ hv₂ (.rew hu₁ hv₁ f)) (.rew (hu₁.trans hu₂) (hv₁.trans hv₂) f)
  | rew_comp {u₁ u₂ v₁ v₂ w₁ w₂} (hu : u₁ = u₂) (hv : v₁ = v₂) (hw : w₁ = w₂)
      (g : PivTerm O S v₁ w₁) (f : PivTerm O S u₁ v₁) :
      PivEq (.comp (.rew hv hw g) (.rew hu hv f)) (.rew hu hw (.comp g f))
  | rew_tens {u₁ u₁' v₁ v₁' u₂ u₂' v₂ v₂'}
      (hu₁ : u₁ = u₁') (hv₁ : v₁ = v₁') (hu₂ : u₂ = u₂') (hv₂ : v₂ = v₂')
      (f : PivTerm O S u₁ v₁) (g : PivTerm O S u₂ v₂) :
      PivEq (.tens (.rew hu₁ hv₁ f) (.rew hu₂ hv₂ g))
        (.rew (by rw [hu₁, hu₂]) (by rw [hv₁, hv₂]) (.tens f g))
  -- Category axioms
  | comp_assoc {u v w z} (h : PivTerm O S w z) (g : PivTerm O S v w) (f : PivTerm O S u v) :
      PivEq (.comp (.comp h g) f) (.comp h (.comp g f))
  | id_comp {u v} (f : PivTerm O S u v) : PivEq (.comp (.id v) f) f
  | comp_id {u v} (f : PivTerm O S u v) : PivEq (.comp f (.id u)) f
  -- Strict monoidal axioms
  | tens_id (u v : List (O × Pol)) : PivEq (.tens (.id u) (.id v)) (.id (u ++ v))
  | interchange {u₁ v₁ w₁ u₂ v₂ w₂}
      (g₁ : PivTerm O S v₁ w₁) (f₁ : PivTerm O S u₁ v₁)
      (g₂ : PivTerm O S v₂ w₂) (f₂ : PivTerm O S u₂ v₂) :
      PivEq (.comp (.tens g₁ g₂) (.tens f₁ f₂)) (.tens (.comp g₁ f₁) (.comp g₂ f₂))
  | tens_assoc {u₁ v₁ u₂ v₂ u₃ v₃}
      (f : PivTerm O S u₁ v₁) (g : PivTerm O S u₂ v₂) (h : PivTerm O S u₃ v₃) :
      PivEq (.rew (List.append_assoc u₁ u₂ u₃) (List.append_assoc v₁ v₂ v₃)
        (.tens (.tens f g) h)) (.tens f (.tens g h))
  | tens_unit_left {u v} (f : PivTerm O S u v) :
      PivEq (.rew (List.nil_append u) (List.nil_append v) (.tens (.id []) f)) f
  | tens_unit_right {u v} (f : PivTerm O S u v) :
      PivEq (.rew (List.append_nil u) (List.append_nil v) (.tens f (.id []))) f
  -- Snake (zig-zag) identities for rigidity
  | snake_left (x : O × Pol) :
      PivEq
        (.comp
          (.rew (show [x, dualWire x] ++ [x] = [x] ++ [dualWire x, x] from rfl) rfl
            (.tens (.cap x) (.id [x])))
          (.rew (List.append_nil [x]) rfl (.tens (.id [x]) (.cup x))))
        (.id [x])
  | snake_right (x : O × Pol) :
      PivEq
        (.comp
          (.rew (show [x] ++ [dualWire x, dualWire (dualWire x)] = [x, dualWire x] ++ [x] by
              cases x with | mk a p => cases p <;> rfl)
            (List.append_nil [x])
            (.tens (.id [x]) (.cap (dualWire x))))
          (.rew rfl
            (show [dualWire (dualWire x), dualWire x] ++ [x] = [x, dualWire x] ++ [x] by
              cases x with | mk a p => cases p <;> rfl)
            (.tens (.cup (dualWire x)) (.id [x]))))
        (.id [x])
  -- Pivotal axiom on generator boxes: left mate = right mate (180° CW = CCW rotation)
  | piv_box (b : S.Box) : PivEq (leftMate (.box b)) (rightMate (.box b))

/-! ### Planar Graphical Language: Oriented Non-Crossing Forests & Nested Jordan Curves -/

/-- A closed oriented Jordan curve `(a, p)` (`pos` = CW, `neg` = CCW) together with the
    finite unordered collection (represented as a list modulo permutation) of closed
    Jordan curves nested strictly inside it. -/
inductive ClosedLoop (O : Type) where
  | mk (a : O) (p : Pol) (inner : List (ClosedLoop O)) : ClosedLoop O

mutual
  /-- Planar isotopy equivalence on a single nested `ClosedLoop O`. -/
  inductive LoopEq {O : Type} : ClosedLoop O → ClosedLoop O → Prop where
    | mk (a : O) (p : Pol) {l₁ l₂ : List (ClosedLoop O)} :
        BagEq l₁ l₂ → LoopEq (.mk a p l₁) (.mk a p l₂)

  inductive BagEq {O : Type} : List (ClosedLoop O) → List (ClosedLoop O) → Prop where
    | nil : BagEq [] []
    | cons {x y : ClosedLoop O} {l₁ l₂ : List (ClosedLoop O)} :
        LoopEq x y → BagEq l₁ l₂ → BagEq (x :: l₁) (y :: l₂)
    | swap (x y : ClosedLoop O) (l : List (ClosedLoop O)) :
        BagEq (x :: y :: l) (y :: x :: l)
    | trans {l₁ l₂ l₃ : List (ClosedLoop O)} :
        BagEq l₁ l₂ → BagEq l₂ l₃ → BagEq l₁ l₃
end

/-- Canonical Dyck-forest representation of a planar pivotal diagram in $\mathbb{R}^2$:
    each planar face (the ambient outer face and the interior of each arch) carries
    its own bag of floating nested oriented Jordan curves. -/
inductive PlanarForest (O : Type) where
  | empty (loops : List (ClosedLoop O)) : PlanarForest O
  | arch (a : O) (p : Pol) (inside : PlanarForest O) (after : PlanarForest O) : PlanarForest O

/-- Planar isotopy equivalence on `PlanarForest O`: identical open-wire arch tree
    and multiset-equivalent nested loop bags in every planar face. -/
inductive ForestEq {O : Type} : PlanarForest O → PlanarForest O → Prop where
  | empty {l₁ l₂ : List (ClosedLoop O)} : BagEq l₁ l₂ → ForestEq (.empty l₁) (.empty l₂)
  | arch (a : O) (p : Pol) {m1 n1 m2 n2 : PlanarForest O} :
      ForestEq m1 n1 → ForestEq m2 n2 → ForestEq (.arch a p m1 m2) (.arch a p n1 n2)

/-- Boundary word of a planar forest (ordered left-to-right). -/
def PlanarForest.boundary {O : Type} : PlanarForest O → List (O × Pol)
  | .empty _ => []
  | .arch a p m1 m2 => (a, p.flip) :: (m1.boundary ++ (a, p) :: m2.boundary)

/-- Add a bag of closed loops into the ambient (outermost) face of a planar forest. -/
def PlanarForest.addLoops {O : Type} (lps : List (ClosedLoop O)) : PlanarForest O → PlanarForest O
  | .empty l => .empty (lps ++ l)
  | .arch a p m1 m2 => .arch a p m1 (m2.addLoops lps)

/-- Horizontal juxtaposition of two planar forests (merging their shared ambient outer face). -/
def PlanarForest.append {O : Type} : PlanarForest O → PlanarForest O → PlanarForest O
  | .empty l, m2 => m2.addLoops l
  | .arch a p m1 m1', m2 => .arch a p m1 (m1'.append m2)

/-- Peel off the rightmost top-level arch of a non-empty planar forest, returning
    `(prefix, a, p, inside, outerLoops)`. -/
def PlanarForest.peelLast {O : Type} :
    PlanarForest O → Option (PlanarForest O × O × Pol × PlanarForest O × List (ClosedLoop O))
  | .empty _ => none
  | .arch a p m1 (.empty l) => some (.empty [], a, p, m1, l)
  | .arch a p m1 m2 =>
      match m2.peelLast with
      | none => none
      | some (pref, b, q, inner, tl) => some (.arch a p m1 pref, b, q, inner, tl)

/-- Erase all closed loops from a planar forest, leaving the underlying open-wire matching. -/
def PlanarForest.eraseLoops {O : Type} : PlanarForest O → PlanarForest O
  | .empty _ => .empty []
  | .arch a p m1 m2 => .arch a p m1.eraseLoops m2.eraseLoops

/-- Insert a new atomic cup `(a, p.flip) -- (a, p)` at boundary offset `k`. -/
def insertCupAt {O : Type} : Nat → O → Pol → PlanarForest O → PlanarForest O
  | 0, a, p, f => .arch a p (.empty []) f
  | _ + 1, a, p, .empty l => .arch a p (.empty []) (.empty l)
  | k + 1, a, p, .arch b q m1 m2 =>
      if k ≤ m1.boundary.length then
        .arch b q (insertCupAt k a p m1) m2
      else
        .arch b q m1 (insertCupAt (k - m1.boundary.length - 1) a p m2)

/-- Apply an atomic cap to adjacent boundary ports `k` and `k + 1` in a planar forest. -/
def applyCapAt {O : Type} : Nat → PlanarForest O → PlanarForest O
  | _, .empty l => .empty l
  | 0, .arch b q (.empty lIn) m2 => m2.addLoops [.mk b q lIn]
  | 0, .arch b q (.arch _ _ m1a m1b) m2 => m1a.append (.arch b q m1b m2)
  | k + 1, .arch b q m1 m2 =>
      let len1 := m1.boundary.length
      if k + 1 < len1 then
        .arch b q (applyCapAt k m1) m2
      else if k + 1 = len1 then
        match m1.peelLast with
        | none => .arch b q m1 m2
        | some (pref, _, _, inner, tl) => .arch b q (pref.addLoops tl) (inner.append m2)
      else if k = len1 then
        match m2 with
        | .empty l => .arch b q m1 (.empty l)
        | .arch _ _ m2a m2b => .arch b q (m1.append m2a) m2b
      else
        .arch b q m1 (applyCapAt (k - len1 - 1) m2)

/-- Canonical bent-identity forest for a word `u`, with boundary `dualWord u ++ u`. -/
def idForest {O : Type} : List (O × Pol) → PlanarForest O
  | [] => .empty []
  | (a, p) :: xs => insertCupAt xs.length a p (idForest xs)

/-- Action of a box-free pivotal term at boundary offset `k` on a `PlanarForest O`. -/
def actTerm {O : Type} :
    Nat → {u v : List (O × Pol)} → PivTerm O (EmptySig O) u v →
    PlanarForest O → PlanarForest O
  | _, _, _, .id _ => fun f => f
  | _, _, _, .box b => Empty.elim b
  | k, _, _, .rew _ _ t => actTerm k t
  | k, _, _, .comp g f => fun d => actTerm k g (actTerm k f d)
  | k, _, _, @PivTerm.tens _ _ _ v₁ _ _ f g => fun d => actTerm (k + v₁.length) g (actTerm k f d)
  | k, _, _, .cup (a, p) => fun d => insertCupAt k a p d
  | k, _, _, .cap _ => fun d => applyCapAt k d

/-- Evaluate a box-free pivotal term `t : u → v` to its planar diagram on `dualWord u ++ v`. -/
def evalPlanar {O : Type} {u v : List (O × Pol)}
    (t : PivTerm O (EmptySig O) u v) : PlanarForest O :=
  actTerm u.length t (idForest u)

/-- Geometric partner index of port `idx` in `f.boundary` (0-based `Nat`). -/
def partnerIdx {O : Type} : PlanarForest O → Nat → Nat
  | .empty _, i => i
  | .arch _ _ m1 m2, i =>
      let len1 := m1.boundary.length
      if i = 0 then
        len1 + 1
      else if i ≤ len1 then
        1 + partnerIdx m1 (i - 1)
      else if i = len1 + 1 then
        0
      else
        len1 + 2 + partnerIdx m2 (i - len1 - 2)

/-- Predicate asserting that `p : Nat → Nat` is a fixed-point-free, color-preserving,
    polarity-reversing, strictly non-crossing involution on `0 .. w.length - 1`. -/
def IsNonCrossingMatching {O : Type} (w : List (O × Pol)) (p : Nat → Nat) : Prop :=
  (∀ i, i < w.length → p i < w.length) ∧
  (∀ i, i < w.length → p (p i) = i) ∧
  (∀ i, i < w.length → p i ≠ i) ∧
  (∀ i (hi : i < w.length) (hpi : p i < w.length), w[p i]'hpi = dualWire (w[i]'hi)) ∧
  (∀ i j, i < j → j < p i → p i < w.length → i < p j ∧ p j < p i)

/-! ### Strict Pivotal Categories & Universal Property -/

/-- A strict pivotal category (following Selinger Section 4.2 & Ng–Schauenburg). -/
structure StrictPivotalCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (A : Obj) → Hom A A
  comp : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  unit : Obj
  tensObj : Obj → Obj → Obj
  tensHom : {A₁ B₁ A₂ B₂ : Obj} → Hom A₁ B₁ → Hom A₂ B₂ → Hom (tensObj A₁ A₂) (tensObj B₁ B₂)
  dual : Obj → Obj
  cup : (A : Obj) → Hom unit (tensObj (dual A) A)
  cap : (A : Obj) → Hom (tensObj A (dual A)) unit
  -- Strict monoidal object laws
  tensObj_assoc : ∀ A B C, tensObj (tensObj A B) C = tensObj A (tensObj B C)
  tensObj_unit_left : ∀ A, tensObj unit A = A
  tensObj_unit_right : ∀ A, tensObj A unit = A
  dual_unit : dual unit = unit
  dual_tens : ∀ A B, dual (tensObj A B) = tensObj (dual B) (dual A)
  dual_dual : ∀ A, dual (dual A) = A
  -- Category laws
  comp_assoc : ∀ {A B C D} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp (comp h g) f = comp h (comp g f)
  id_comp : ∀ {A B} (f : Hom A B), comp (id B) f = f
  comp_id : ∀ {A B} (f : Hom A B), comp f (id A) = f
  -- Strict monoidal morphism laws
  tensHom_id : ∀ A B, tensHom (id A) (id B) = id (tensObj A B)
  interchange : ∀ {A₁ B₁ C₁ A₂ B₂ C₂}
    (g₁ : Hom B₁ C₁) (f₁ : Hom A₁ B₁) (g₂ : Hom B₂ C₂) (f₂ : Hom A₂ B₂),
    comp (tensHom g₁ g₂) (tensHom f₁ f₂) = tensHom (comp g₁ f₁) (comp g₂ f₂)
  tensHom_assoc : ∀ {A₁ B₁ A₂ B₂ A₃ B₃}
    (f : Hom A₁ B₁) (g : Hom A₂ B₂) (h : Hom A₃ B₃),
    HEq (tensHom (tensHom f g) h) (tensHom f (tensHom g h))
  tensHom_unit_left : ∀ {A B} (f : Hom A B), HEq (tensHom (id unit) f) f
  tensHom_unit_right : ∀ {A B} (f : Hom A B), HEq (tensHom f (id unit)) f
  -- Strict pivotal dual-structure laws
  snake_left : ∀ A,
    HEq (comp
          (Eq.mp (congrArg (fun X => Hom X (tensObj unit A)) (tensObj_assoc A (dual A) A))
            (tensHom (cap A) (id A)))
          (tensHom (id A) (cup A)))
      (id A)
  snake_right : ∀ A,
    HEq (comp
          (Eq.mp (congrArg (fun X => Hom X (tensObj A unit)) (tensObj_assoc A (dual A) A).symm)
            (tensHom (id A)
              (Eq.mp (congrArg (fun X => Hom (tensObj (dual A) X) unit) (dual_dual A))
                (cap (dual A)))))
          (Eq.mp (congrArg (fun X => Hom (tensObj unit A) (tensObj (tensObj X (dual A)) A)) (dual_dual A))
            (tensHom (cup (dual A)) (id A))))
      (id A)
  cup_unit : HEq (cup unit) (id unit)
  cap_unit : HEq (cap unit) (id unit)
  cup_tens : ∀ A B,
    HEq (cup (tensObj A B))
      (comp (tensHom (id (dual B)) (tensHom (cup A) (id B)))
        (Eq.mp (congrArg (fun X => Hom unit X)
            (congrArg (tensObj (dual B)) (tensObj_unit_left B).symm))
          (cup B)))
  cap_tens : ∀ A B,
    HEq (cap (tensObj A B))
      (comp (cap A)
        (Eq.mp (congrArg (fun X => Hom (tensObj A (tensObj (tensObj B (dual B)) (dual A))) (tensObj A X))
            (tensObj_unit_left (dual A)))
          (tensHom (id A) (tensHom (cap B) (id (dual A))))))
  -- Pivotal axiom: left mate equals right mate for every morphism
  pivotal : ∀ {A B} (f : Hom A B),
    HEq
      (comp (tensHom (id (dual A)) (cap B))
        (comp (tensHom (id (dual A)) (tensHom f (id (dual B))))
          (Eq.mp (congrArg (fun X => Hom (tensObj unit (dual B)) X) (tensObj_assoc (dual A) A (dual B)))
            (tensHom (cup A) (id (dual B))))))
      (comp (Eq.mp (congrArg (fun X => Hom (tensObj (tensObj (dual B) X) (dual A)) (tensObj unit (dual A)))
              (dual_dual B))
            (tensHom (cap (dual B)) (id (dual A))))
        (comp (tensHom (tensHom (id (dual B)) f) (id (dual A)))
          (Eq.mp (congrArg (fun X => Hom (tensObj (dual B) unit) (tensObj (tensObj (dual B) X) (dual A)))
              (dual_dual A))
            (Eq.mp (congrArg (fun X => Hom (tensObj (dual B) unit) X)
                (tensObj_assoc (dual B) (dual (dual A)) (dual A)).symm)
              (tensHom (id (dual B)) (cup (dual A)))))))

/-- Interpret a word `w : List (O × Pol)` into a strict pivotal category `C`. -/
def interpObj {O : Type} (C : StrictPivotalCat) (objVal : O → C.Obj) :
    List (O × Pol) → C.Obj
  | [] => C.unit
  | (a, .pos) :: xs => C.tensObj (objVal a) (interpObj C objVal xs)
  | (a, .neg) :: xs => C.tensObj (C.dual (objVal a)) (interpObj C objVal xs)

/-- An interpretation of `(O, S)` into a strict pivotal category `C`. -/
structure PivInterp (O : Type) (S : BoxSig O) (C : StrictPivotalCat) where
  objVal : O → C.Obj
  boxVal : (b : S.Box) → C.Hom (interpObj C objVal (S.dom b)) (interpObj C objVal (S.cod b))

/-- Main Theorem (MO 467923 / Selinger Theorem 4.14):
    Coherence of the Graphical Language for Pivotal Categories. -/
theorem main :
    -- (1) Soundness & Completeness of the planar graphical language (exact planar isotopy
    --     of non-crossing matchings + per-face nested oriented Jordan curves):
    (∀ (O : Type) {u v : List (O × Pol)}
      (t₁ t₂ : PivTerm O (EmptySig O) u v),
      PivEq t₁ t₂ ↔ ForestEq (evalPlanar t₁) (evalPlanar t₂)) ∧
    -- (2) Geometric faithfulness: every `PlanarForest O` induces a fixed-point-free,
    --     color-preserving, polarity-reversing, strictly non-crossing involution
    --     on `0 .. f.boundary.length - 1`, uniquely determining the open-wire matching:
    (∀ (O : Type) (f : PlanarForest O), IsNonCrossingMatching f.boundary (partnerIdx f)) ∧
    (∀ (O : Type) (f₁ f₂ : PlanarForest O),
      f₁.boundary = f₂.boundary →
      (∀ i, i < f₁.boundary.length → partnerIdx f₁ i = partnerIdx f₂ i) →
      f₁.eraseLoops = f₂.eraseLoops) ∧
    -- (3) Planar Isotopy Separations:
    --     (a) Planar vs. Spherical: CW and CCW loops are distinct in a pivotal category;
    --     (b) Face separation: a closed loop on the left of a wire ≠ one on the right;
    --     (c) Jordan nesting: a loop inside another loop ≠ two loops side by side:
    (∀ (O : Type) (a : O),
      ¬ PivEq (cwLoop (S := EmptySig O) a) (ccwLoop (S := EmptySig O) a)) ∧
    (∀ (O : Type) (a b : O),
      ¬ PivEq
        (.rew (List.nil_append [(b, Pol.pos)]) (List.nil_append [(b, Pol.pos)])
          (.tens (cwLoop (S := EmptySig O) a) (.id [(b, .pos)])))
        (.rew (List.append_nil [(b, Pol.pos)]) (List.append_nil [(b, Pol.pos)])
          (.tens (.id [(b, .pos)]) (cwLoop (S := EmptySig O) a)))) ∧
    (∀ (O : Type) (a b : O),
      ¬ PivEq (nestedCwLoop (S := EmptySig O) b a)
        (.comp (cwLoop (S := EmptySig O) a) (cwLoop (S := EmptySig O) b))) ∧
    -- (4) General Signature Box-Rotation Coherence (arbitrary signature S of rotatable boxes):
    (∀ (O : Type) (S : BoxSig O) {u v : List (O × Pol)} (f : PivTerm O S u v),
      PivEq (leftMate f) (rightMate f) ∧
      ∃ (hu : u = dualWord (dualWord u)) (hv : v = dualWord (dualWord v)),
        PivEq (leftMate (leftMate f)) (.rew hu hv f)) ∧
    -- (5) Contravariant functoriality of 180° box rotation on composition and tensor:
    (∀ (O : Type) (S : BoxSig O) {u v w : List (O × Pol)}
      (g : PivTerm O S v w) (f : PivTerm O S u v),
      PivEq (leftMate (.comp g f)) (.comp (leftMate f) (leftMate g))) ∧
    (∀ (O : Type) (S : BoxSig O) {u₁ v₁ u₂ v₂ : List (O × Pol)}
      (f : PivTerm O S u₁ v₁) (g : PivTerm O S u₂ v₂),
      ∃ (hv : dualWord v₂ ++ dualWord v₁ = dualWord (v₁ ++ v₂))
        (hu : dualWord u₂ ++ dualWord u₁ = dualWord (u₁ ++ u₂)),
        PivEq (leftMate (.tens f g)) (.rew hv hu (.tens (leftMate g) (leftMate f)))) ∧
    -- (6) Universal Property: every interpretation in any strict pivotal category C
    --     extends to a strict pivotal functor respecting `PivEq`:
    (∀ (O : Type) (S : BoxSig O) (C : StrictPivotalCat) (I : PivInterp O S C),
      ∃ F : ∀ {u v : List (O × Pol)},
          PivTerm O S u v → C.Hom (interpObj C I.objVal u) (interpObj C I.objVal v),
        (∀ w, F (.id w) = C.id (interpObj C I.objVal w)) ∧
        (∀ b, F (.box b) = I.boxVal b) ∧
        (∀ {u v w} (g : PivTerm O S v w) (f : PivTerm O S u v),
          F (.comp g f) = C.comp (F g) (F f)) ∧
        (∀ {u v} {f g : PivTerm O S u v}, PivEq f g → F f = F g)) := by
  sorry

end OMA.S_mo_467923
