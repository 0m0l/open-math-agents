import Mathlib.Init

/-!
# MO 488125: Thickening a 2-Complex to a 3-Manifold

This file formalizes the combinatorial-topological theory of thickening a finite
2-complex $X$ to a compact 3-manifold with boundary (Neuwirth's algorithm,
Casler–Skopenkov–Matveev criterion), directly answering MathOverflow 488125:

1. **Graphs Always Thicken**: Every finite 1-complex (a 2-complex with no 2-cells)
   admits an orientable 3-thickening (a handlebody).
2. **Neuwirth–Skopenkov–Matveev Thickening Criterion & Orientability**:
   A 3-thickening of a finite combinatorial 2-complex $X$ consists of:
   - a planar (genus-0) rotation system $\sigma_v$ on every vertex link $\mathrm{Lk}(v, X)$
     (characterizing an embedding of $\mathrm{Lk}(v, X)$ into $\partial B^3_v \cong S^2$
     via Euler's formula $V_{\mathrm{act}} + F_{\mathrm{rot}} = E + 2 C_{\mathrm{act}}$),
   - a $\mathbb{Z}/2\mathbb{Z}$-valued orientation 1-cocycle $w : E(X) \to \{\pm 1\}$
     satisfying $\prod_{e \in \partial f} w(e) = +1$ for every 2-cell $f$
     (ensuring every 2-handle attaching circle is two-sided in $\partial H_1$),
   - Neuwirth's edge-compatibility condition along every edge $e$: the cyclic
     order of incident 2-cell sheets at $\mathrm{tgt}(e)$ is the inverse of the
     cyclic order at $\mathrm{src}(e)$ when $w(e) = +1$ (orientation-preserving
     1-handle) and identical to it when $w(e) = -1$ (orientation-reversing 1-handle).
   Vertex orientation flips $\varepsilon : V(X) \to \{\pm 1\}$ act on 3-thickenings
   by inverting $\sigma_v$ where $\varepsilon(v) = -1$ and twisting $w$ by the
   coboundary $\delta \varepsilon$; a thickening is orientable (coboundary $w$) iff
   it is gauge-equivalent to one with $w \equiv +1$.
3. **Necessity of Planar Vertex Links**:
   Every connected simple graph with minimum degree $\ge 2$ admitting a planar
   rotation system satisfies Euler's bound $E + 6 \le 3 V$. Consequently, $K_5$
   admits no planar rotation system, and the explicit finite 2-complex `coneK5`
   (whose apex vertex link is $K_5$) admits no 3-thickening.
4. **Insufficiency of Planar Vertex Links & Explicit $K_4$-Link Obstructions**:
   By Whitney's uniqueness for $K_4$, $K_4$ has exactly two planar rotation
   systems (mutual mirrors). We exhibit three explicit finite 2-complexes all
   having vertex link $K_4$ (planar and 3-connected):
   - `complexObs`: has planar vertex link $K_4$, yet admits **no 3-thickening**
     (compatibility forces $w(e_0) = -1$ on both planar embeddings of $K_4$,
     contradicting the 1-gon 2-cell cocycle condition $w(e_0) = +1$).
   - `complexOri`: has planar vertex link $K_4$ and admits an **orientable
     3-thickening**.
   - `complexNonOri`: has planar vertex link $K_4$, admits a **non-orientable
     3-thickening**, yet admits **no orientable 3-thickening**.
-/

namespace OMA.S_mo_488125

/-- Multiplicative signs representing `ℤ/2ℤ = {+1, -1}`. -/
inductive Sign where
  | pos : Sign
  | neg : Sign
  deriving DecidableEq

/-- Multiplication in `{+1, -1}`. -/
def Sign.mul : Sign → Sign → Sign
  | .pos, s => s
  | .neg, .pos => .neg
  | .neg, .neg => .pos

/-- Negation / flip in `{+1, -1}`. -/
def Sign.flip : Sign → Sign
  | .pos => .neg
  | .neg => .pos

/-- Bijection (permutation) on `Fin n`. -/
structure FinPerm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x : Fin n, invFun (toFun x) = x
  right_inv : ∀ x : Fin n, toFun (invFun x) = x

/-- Composition `(π₁ ∘ π₂)` of permutations on `Fin n`. -/
def FinPerm.comp {n : Nat} (π₁ π₂ : FinPerm n) : FinPerm n where
  toFun := fun x => π₁.toFun (π₂.toFun x)
  invFun := fun x => π₂.invFun (π₁.invFun x)
  left_inv := fun x => by rw [π₁.left_inv, π₂.left_inv]
  right_inv := fun x => by rw [π₂.right_inv, π₁.right_inv]

/-- `k`-fold iteration of a function `f : α → α`. -/
def iterateN {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterateN f k x)

/-- Returns `true` iff `x` has the minimum index in its `f`-orbit (within `n` steps). -/
def isOrbitMin {n : Nat} (f : Fin n → Fin n) (x : Fin n) : Bool :=
  (List.finRange n).all fun k => decide (x.val ≤ (iterateN f k.val x).val)

/-- Number of cycles (orbits) of a finite permutation `f : Fin n → Fin n`. -/
def cycleCount {n : Nat} (f : Fin n → Fin n) : Nat :=
  ((List.finRange n).filter (isOrbitMin f)).length

/-- A finite graph represented by vertices and `2 * numEdges` oriented darts
    with a fixed-point-free edge-reversal involution `alpha`. -/
structure FinGraph where
  numVerts : Nat
  numEdges : Nat
  alpha : FinPerm (2 * numEdges)
  alpha_invol : ∀ d : Fin (2 * numEdges), alpha.toFun (alpha.toFun d) = d
  alpha_no_fixed : ∀ d : Fin (2 * numEdges), alpha.toFun d ≠ d
  src : Fin (2 * numEdges) → Fin numVerts

/-- Target vertex of a dart `d` in a finite graph `G`. -/
def FinGraph.tgt (G : FinGraph) (d : Fin (2 * G.numEdges)) : Fin G.numVerts :=
  G.src (G.alpha.toFun d)

/-- Whether vertex `u` is incident to at least one dart (non-isolated). -/
def FinGraph.isActive (G : FinGraph) (u : Fin G.numVerts) : Bool :=
  (List.finRange (2 * G.numEdges)).any fun d => decide (G.src d = u)

/-- Number of non-isolated vertices of `G`. -/
def FinGraph.numActiveVerts (G : FinGraph) : Nat :=
  ((List.finRange G.numVerts).filter G.isActive).length

/-- Single-step adjacency between vertices of `G` (reflexive). -/
def FinGraph.adjStep (G : FinGraph) (u v : Fin G.numVerts) : Bool :=
  decide (u = v) ||
    (List.finRange (2 * G.numEdges)).any fun d =>
      decide (G.src d = u ∧ G.tgt d = v)

/-- Bounded `k`-step reachability between vertices of `G`. -/
def FinGraph.reachIn (G : FinGraph) : Nat → Fin G.numVerts → Fin G.numVerts → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v =>
    (List.finRange G.numVerts).any fun w =>
      G.reachIn k u w && G.adjStep w v

/-- Reachability between vertices of `G`. -/
def FinGraph.reachable (G : FinGraph) (u v : Fin G.numVerts) : Bool :=
  G.reachIn G.numVerts u v

/-- Whether `u` is the minimum-index vertex in its connected component among active vertices. -/
def FinGraph.isActiveCompMin (G : FinGraph) (u : Fin G.numVerts) : Bool :=
  G.isActive u &&
    (List.finRange G.numVerts).all fun v =>
      !G.reachable u v || decide (u.val ≤ v.val)

/-- Number of connected components of the non-isolated subgraph of `G`. -/
def FinGraph.numActiveComps (G : FinGraph) : Nat :=
  ((List.finRange G.numVerts).filter G.isActiveCompMin).length

/-- A graph `G` is simple if it has no self-loops and no parallel edges. -/
def FinGraph.IsSimple (G : FinGraph) : Prop :=
  (∀ d : Fin (2 * G.numEdges), G.src d ≠ G.tgt d) ∧
  (∀ d₁ d₂ : Fin (2 * G.numEdges),
    G.src d₁ = G.src d₂ → G.tgt d₁ = G.tgt d₂ → d₁ = d₂)

/-- A graph `G` is connected if it has at least one vertex and every pair of vertices is reachable. -/
def FinGraph.IsConnected (G : FinGraph) : Prop :=
  0 < G.numVerts ∧ ∀ u v : Fin G.numVerts, G.reachable u v = true

/-- A rotation system on a finite graph `G`: a permutation `rot` of darts
    preserving `G.src` and acting transitively on each vertex star. -/
structure RotationSystem (G : FinGraph) where
  rot : FinPerm (2 * G.numEdges)
  preserves_src : ∀ d : Fin (2 * G.numEdges), G.src (rot.toFun d) = G.src d
  star_transitive : ∀ d₁ d₂ : Fin (2 * G.numEdges),
    G.src d₁ = G.src d₂ → ∃ k : Nat, iterateN rot.toFun k d₁ = d₂

/-- Face permutation `φ = rot ∘ alpha` of a rotation system on `G`. -/
def RotationSystem.facePerm {G : FinGraph} (ρ : RotationSystem G) : FinPerm (2 * G.numEdges) :=
  ρ.rot.comp G.alpha

/-- Number of faces of the cellular embedding defined by `ρ`. -/
def RotationSystem.numFaces {G : FinGraph} (ρ : RotationSystem G) : Nat :=
  cycleCount ρ.facePerm.toFun

/-- A planar (genus-0) rotation system on `G`, satisfying Euler's formula
    `V_act + F = E + 2 * C_act`. -/
structure PlanarRotationSystem (G : FinGraph) extends RotationSystem G where
  euler_planar : G.numActiveVerts + toRotationSystem.numFaces = G.numEdges + 2 * G.numActiveComps

/-- Endpoint vertex of an edge `e` at end `dir` (`.pos` = source, `.neg` = target). -/
def edgeEnd {V E : Nat} (src tgt : Fin E → Fin V) (e : Fin E) : Sign → Fin V
  | .pos => src e
  | .neg => tgt e

/-- A finite combinatorial 2-complex with vertices, oriented edges, and 2-cells
    attached along non-empty closed edge-walks. -/
structure CombinatorialTwoComplex where
  numVerts : Nat
  numEdges : Nat
  src : Fin numEdges → Fin numVerts
  tgt : Fin numEdges → Fin numVerts
  numFaces : Nat
  faceSteps : Fin numFaces → List (Fin numEdges × Sign)
  face_nonempty : ∀ f : Fin numFaces, 0 < (faceSteps f).length
  face_closed : ∀ (f : Fin numFaces) (k : Fin (faceSteps f).length),
    let s₁ := (faceSteps f)[k.val]'(k.isLt)
    let kNext := (k.val + 1) % (faceSteps f).length
    let s₂ := (faceSteps f)[kNext]'(Nat.mod_lt _ (face_nonempty f))
    edgeEnd src tgt s₁.1 s₁.2.flip = edgeEnd src tgt s₂.1 s₂.2

/-- A step along the boundary of some 2-cell of `X`. -/
structure FaceStepIdx (X : CombinatorialTwoComplex) where
  face : Fin X.numFaces
  pos : Fin (X.faceSteps face).length
  deriving DecidableEq

/-- The oriented edge `(e, s)` traversed at `step`. -/
def FaceStepIdx.entry {X : CombinatorialTwoComplex} (step : FaceStepIdx X) : Fin X.numEdges × Sign :=
  (X.faceSteps step.face)[step.pos.val]'(step.pos.isLt)

/-- The next step cyclically along the same 2-cell boundary. -/
def FaceStepIdx.next {X : CombinatorialTwoComplex} (step : FaceStepIdx X) : FaceStepIdx X :=
  ⟨step.face, ⟨(step.pos.val + 1) % (X.faceSteps step.face).length,
    Nat.mod_lt _ (X.face_nonempty step.face)⟩⟩

/-- Every step `(f, k)` contributes two half-edge incidences: `.pos` at `src e` and `.neg` at `tgt e`. -/
structure LinkDart (X : CombinatorialTwoComplex) where
  step : FaceStepIdx X
  dir : Sign
  deriving DecidableEq

/-- The half-edge `(e, dir)` of `X` to which a link dart is attached. -/
def LinkDart.halfEdge {X : CombinatorialTwoComplex} (d : LinkDart X) : Fin X.numEdges × Sign :=
  (d.step.entry.1, d.dir)

/-- Explicit enumeration of all steps in all 2-cell boundaries of `X`. -/
def allFaceSteps (X : CombinatorialTwoComplex) : List (FaceStepIdx X) :=
  (List.finRange X.numFaces).flatMap fun f =>
    (List.finRange (X.faceSteps f).length).map fun k => ⟨f, k⟩

/-- All link darts of `X` incident to a given vertex `v` (each corner at `v` appears
    as a pair of darts `(outgoing from prev step, incoming to next step)`). -/
def vertexCorners (X : CombinatorialTwoComplex) (v : Fin X.numVerts) : List (FaceStepIdx X) :=
  (allFaceSteps X).filter fun st =>
    decide (edgeEnd X.src X.tgt st.entry.1 st.entry.2.flip = v)

/-- The half-edges of `X` incident to vertex `v`. -/
def vertexHalfEdges (X : CombinatorialTwoComplex) (v : Fin X.numVerts) : List (Fin X.numEdges × Sign) :=
  ((List.finRange X.numEdges).flatMap fun e => [(e, Sign.pos), (e, Sign.neg)]).filter fun he =>
    decide (edgeEnd X.src X.tgt he.1 he.2 = v)

/-- Index of an element in a list (returns `0` if absent). -/
def listIndexOf {α : Type} [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | x :: xs => if x = a then 0 else listIndexOf a xs + 1

/-- The dart index `d : Fin (2 * m)` in the vertex link of `v` represents:
    - for `d.val < m`: the exit dart `(c, c.entry.2.flip)` of corner `c = corners[d.val]`,
    - for `m ≤ d.val`: the entry dart `(c.next, c.next.entry.2)` of corner `c = corners[d.val - m]`. -/
def linkDartOfFin (X : CombinatorialTwoComplex) (v : Fin X.numVerts)
    (d : Fin (2 * (vertexCorners X v).length)) : LinkDart X :=
  if h : d.val < (vertexCorners X v).length then
    let c := (vertexCorners X v)[d.val]'h
    ⟨c, c.entry.2.flip⟩
  else
    let c := (vertexCorners X v)[d.val - (vertexCorners X v).length]'(by have := d.isLt; omega)
    ⟨c.next, c.next.entry.2⟩

/-- Half-edge index of a dart in `vertexHalfEdges X v` (bounded by `max 1 len` if needed,
    here exact when `he ∈ vertexHalfEdges X v`). -/
def vertexLinkSrc (X : CombinatorialTwoComplex) (v : Fin X.numVerts)
    (d : Fin (2 * (vertexCorners X v).length)) : Fin (vertexHalfEdges X v).length :=
  let ld := linkDartOfFin X v d
  let idx := listIndexOf ld.halfEdge (vertexHalfEdges X v)
  if h : idx < (vertexHalfEdges X v).length then ⟨idx, h⟩
  else
    ⟨0, by
      have hd := d.isLt
      have hpos : 0 < (vertexCorners X v).length := by omega
      have hne : (vertexCorners X v) ≠ [] := by
        intro heq; rw [heq] at hpos; cases hpos
      cases hcs : vertexCorners X v with
      | nil => exact False.elim (hne hcs)
      | cons c _ =>
        have hmem_c : c ∈ vertexCorners X v := by rw [hcs]; exact List.Mem.head _
        have hv : edgeEnd X.src X.tgt c.entry.1 c.entry.2.flip = v := by
          unfold vertexCorners at hmem_c
          exact of_decide_eq_true (List.mem_filter.mp hmem_c).2
        have hmem_he : (c.entry.1, c.entry.2.flip) ∈ vertexHalfEdges X v := by
          apply List.mem_filter.mpr
          refine ⟨?_, decide_eq_true hv⟩
          apply List.mem_flatMap.mpr
          refine ⟨c.entry.1, List.mem_finRange _, ?_⟩
          cases c.entry.2.flip
          · exact List.Mem.head _
          · exact List.Mem.tail _ (List.Mem.head _)
        cases hhs : vertexHalfEdges X v with
        | nil => rw [hhs] at hmem_he; cases hmem_he
        | cons _ _ => exact Nat.zero_lt_succ _⟩

/-- Canonical fixed-point-free involution swapping the two halves of `Fin (2 * m)`. -/
def swapHalfPerm (m : Nat) : FinPerm (2 * m) where
  toFun := fun d => if h : d.val < m then ⟨d.val + m, by omega⟩ else ⟨d.val - m, by omega⟩
  invFun := fun d => if h : d.val < m then ⟨d.val + m, by omega⟩ else ⟨d.val - m, by omega⟩
  left_inv := fun d => by
    have hd := d.isLt
    split
    · next h =>
      have h2 : ¬ (d.val + m < m) := by omega
      rw [dif_neg h2]; apply Fin.ext; dsimp only; omega
    · next h =>
      have h2 : d.val - m < m := by omega
      rw [dif_pos h2]; apply Fin.ext; dsimp only; omega
  right_inv := fun d => by
    have hd := d.isLt
    split
    · next h =>
      have h2 : ¬ (d.val + m < m) := by omega
      rw [dif_neg h2]; apply Fin.ext; dsimp only; omega
    · next h =>
      have h2 : d.val - m < m := by omega
      rw [dif_pos h2]; apply Fin.ext; dsimp only; omega

/-- The vertex link graph `Lk(v, X)` of a finite combinatorial 2-complex `X` at vertex `v`. -/
def vertexLink (X : CombinatorialTwoComplex) (v : Fin X.numVerts) : FinGraph where
  numVerts := (vertexHalfEdges X v).length
  numEdges := (vertexCorners X v).length
  alpha := swapHalfPerm (vertexCorners X v).length
  alpha_invol := fun d => (swapHalfPerm (vertexCorners X v).length).left_inv d
  alpha_no_fixed := fun d heq => by
    have hd := d.isLt
    have hval := congrArg Fin.val heq
    unfold swapHalfPerm at hval
    dsimp only at hval
    split at hval <;> (dsimp only at hval; omega)
  src := vertexLinkSrc X v

/-- Product of the orientation signs `w(e)` along the boundary of a 2-cell `f`. -/
def faceSignProd (X : CombinatorialTwoComplex) (w : Fin X.numEdges → Sign)
    (f : Fin X.numFaces) : Sign :=
  (X.faceSteps f).foldl (fun acc st => acc.mul (w st.1)) .pos

/-- A 3-manifold thickening structure on a finite combinatorial 2-complex `X`
    (Neuwirth–Skopenkov–Matveev combinatorial criterion):
    1. A planar rotation system `vertRot v` on every vertex link `Lk(v, X)`.
    2. An orientation 1-cocycle `edgeSign : E(X) → {±1}` whose product around
       every 2-cell boundary is `+1` (ensuring two-sided 2-handle attachments).
    3. Neuwirth's edge-compatibility condition along every edge `e`:
       if `edgeSign e = .pos`, the cyclic order of incident sheets at `tgt e` is
       the exact inverse of the cyclic order at `src e`; if `edgeSign e = .neg`,
       the two cyclic orders coincide. -/
structure ThreeThickening (X : CombinatorialTwoComplex) where
  vertRot : ∀ v : Fin X.numVerts, PlanarRotationSystem (vertexLink X v)
  edgeSign : Fin X.numEdges → Sign
  cocycle : ∀ f : Fin X.numFaces, faceSignProd X edgeSign f = .pos
  edge_compat : ∀ (e : Fin X.numEdges)
      (d₁ d₂ : Fin (2 * (vertexCorners X (X.src e)).length))
      (t₁ t₂ : Fin (2 * (vertexCorners X (X.tgt e)).length)),
      linkDartOfFin X (X.src e) d₁ = ⟨(linkDartOfFin X (X.tgt e) t₁).step, .pos⟩ →
      linkDartOfFin X (X.tgt e) t₁ = ⟨(linkDartOfFin X (X.tgt e) t₁).step, .neg⟩ →
      (linkDartOfFin X (X.tgt e) t₁).step.entry.1 = e →
      linkDartOfFin X (X.src e) d₂ = ⟨(linkDartOfFin X (X.tgt e) t₂).step, .pos⟩ →
      linkDartOfFin X (X.tgt e) t₂ = ⟨(linkDartOfFin X (X.tgt e) t₂).step, .neg⟩ →
      (linkDartOfFin X (X.tgt e) t₂).step.entry.1 = e →
      (vertRot (X.src e)).rot.toFun d₁ = d₂ →
      match edgeSign e with
      | .pos => (vertRot (X.tgt e)).rot.toFun t₂ = t₁
      | .neg => (vertRot (X.tgt e)).rot.toFun t₁ = t₂

/-- A 3-thickening `T` is orientable if its orientation 1-cocycle `T.edgeSign` is a
    1-coboundary (representing `0 ∈ H^1(X; ℤ/2ℤ)`). -/
def IsOrientableThickening {X : CombinatorialTwoComplex} (T : ThreeThickening X) : Prop :=
  ∃ ε : Fin X.numVerts → Sign,
    ∀ e : Fin X.numEdges, T.edgeSign e = (ε (X.src e)).mul (ε (X.tgt e))

/-- Two 3-thickenings of `X` are gauge-equivalent if one is obtained from the other
    by flipping vertex orientations `ε : V(X) → {±1}` (reversing `vertRot v` where
    `ε v = .neg` and twisting `edgeSign e` by `ε(src e) * ε(tgt e)`). -/
def GaugeEquivalent {X : CombinatorialTwoComplex} (T₁ T₂ : ThreeThickening X) : Prop :=
  ∃ ε : Fin X.numVerts → Sign,
    (∀ e : Fin X.numEdges,
      T₂.edgeSign e = ((ε (X.src e)).mul (T₁.edgeSign e)).mul (ε (X.tgt e))) ∧
    (∀ v : Fin X.numVerts,
      (T₂.vertRot v).rot.toFun =
        match ε v with
        | .pos => (T₁.vertRot v).rot.toFun
        | .neg => (T₁.vertRot v).rot.invFun)

/-! ### Explicit Graph `K_5` and Cone `coneK5` -/

/-- The 10 unordered pairs `(i, j)` with `0 ≤ i < j < 5` forming the edges of `K_5`. -/
def k5Pair : Fin 10 → Fin 5 × Fin 5
  | ⟨0, _⟩ => (⟨0, by omega⟩, ⟨1, by omega⟩)
  | ⟨1, _⟩ => (⟨0, by omega⟩, ⟨2, by omega⟩)
  | ⟨2, _⟩ => (⟨0, by omega⟩, ⟨3, by omega⟩)
  | ⟨3, _⟩ => (⟨0, by omega⟩, ⟨4, by omega⟩)
  | ⟨4, _⟩ => (⟨1, by omega⟩, ⟨2, by omega⟩)
  | ⟨5, _⟩ => (⟨1, by omega⟩, ⟨3, by omega⟩)
  | ⟨6, _⟩ => (⟨1, by omega⟩, ⟨4, by omega⟩)
  | ⟨7, _⟩ => (⟨2, by omega⟩, ⟨3, by omega⟩)
  | ⟨8, _⟩ => (⟨2, by omega⟩, ⟨4, by omega⟩)
  | ⟨9, _⟩ => (⟨3, by omega⟩, ⟨4, by omega⟩)

/-- The complete graph `K_5` as a `FinGraph` (`5` vertices, `10` edges, `20` darts). -/
def graphK5 : FinGraph where
  numVerts := 5
  numEdges := 10
  alpha := swapHalfPerm 10
  alpha_invol := fun d => (swapHalfPerm 10).left_inv d
  alpha_no_fixed := fun d heq => by
    have hd := d.isLt
    have hval := congrArg Fin.val heq
    unfold swapHalfPerm at hval
    dsimp only at hval
    split at hval <;> (dsimp only at hval; omega)
  src := fun d =>
    if h : d.val < 10 then (k5Pair ⟨d.val, h⟩).1
    else (k5Pair ⟨d.val - 10, by omega⟩).2

/-- The cone 2-complex `C(K_5)`: 6 vertices (`0..4` for `K_5`, `5` for the apex),
    15 edges (`0..9` for `K_5` edges, `10..14` for spokes from apex `5`), and
    10 triangular 2-cells. The link of apex `5` is `K_5`. -/
def coneK5 : CombinatorialTwoComplex where
  numVerts := 6
  numEdges := 15
  src := fun e =>
    if h : e.val < 10 then ⟨(k5Pair ⟨e.val, h⟩).1.val, by omega⟩
    else ⟨5, by omega⟩
  tgt := fun e =>
    if h : e.val < 10 then ⟨(k5Pair ⟨e.val, h⟩).2.val, by omega⟩
    else ⟨e.val - 10, by omega⟩
  numFaces := 10
  faceSteps := fun f =>
    let p := k5Pair f
    [ (⟨10 + p.1.val, by omega⟩, .pos),
      (⟨f.val, by omega⟩, .pos),
      (⟨10 + p.2.val, by omega⟩, .neg) ]
  face_nonempty := fun _ => Nat.zero_lt_succ 2
  face_closed := by decide

/-! ### Explicit Graph `K_4` and Three `K_4`-Link 2-Complexes -/

/-- The 6 unordered pairs `(i, j)` with `0 ≤ i < j < 4` forming the edges of `K_4`. -/
def k4Pair : Fin 6 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (⟨0, by omega⟩, ⟨1, by omega⟩)
  | ⟨1, _⟩ => (⟨0, by omega⟩, ⟨2, by omega⟩)
  | ⟨2, _⟩ => (⟨0, by omega⟩, ⟨3, by omega⟩)
  | ⟨3, _⟩ => (⟨1, by omega⟩, ⟨2, by omega⟩)
  | ⟨4, _⟩ => (⟨1, by omega⟩, ⟨3, by omega⟩)
  | ⟨5, _⟩ => (⟨2, by omega⟩, ⟨3, by omega⟩)

/-- The complete graph `K_4` as a `FinGraph` (`4` vertices, `6` edges, `12` darts). -/
def graphK4 : FinGraph where
  numVerts := 4
  numEdges := 6
  alpha := swapHalfPerm 6
  alpha_invol := fun d => (swapHalfPerm 6).left_inv d
  alpha_no_fixed := fun d heq => by
    have hd := d.isLt
    have hval := congrArg Fin.val heq
    unfold swapHalfPerm at hval
    dsimp only at hval
    split at hval <;> (dsimp only at hval; omega)
  src := fun d =>
    if h : d.val < 6 then (k4Pair ⟨d.val, h⟩).1
    else (k4Pair ⟨d.val - 6, by omega⟩).2

/-- The positive planar rotation function on `graphK4`:
    at `0`: `(0→1→2)`, at `1`: `(6→4→3)`, at `2`: `(7→9→5)`, at `3`: `(8→11→10)`. -/
def k4RotPosFun : Fin 12 → Fin 12
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨0, by omega⟩
  | ⟨6, _⟩ => ⟨4, by omega⟩
  | ⟨4, _⟩ => ⟨3, by omega⟩
  | ⟨3, _⟩ => ⟨6, by omega⟩
  | ⟨7, _⟩ => ⟨9, by omega⟩
  | ⟨9, _⟩ => ⟨5, by omega⟩
  | ⟨5, _⟩ => ⟨7, by omega⟩
  | ⟨8, _⟩ => ⟨11, by omega⟩
  | ⟨11, _⟩ => ⟨10, by omega⟩
  | ⟨10, _⟩ => ⟨8, by omega⟩

/-- The mirror (negative) planar rotation function on `graphK4`. -/
def k4RotNegFun : Fin 12 → Fin 12
  | ⟨0, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨6, _⟩ => ⟨3, by omega⟩
  | ⟨3, _⟩ => ⟨4, by omega⟩
  | ⟨4, _⟩ => ⟨6, by omega⟩
  | ⟨7, _⟩ => ⟨5, by omega⟩
  | ⟨5, _⟩ => ⟨9, by omega⟩
  | ⟨9, _⟩ => ⟨7, by omega⟩
  | ⟨8, _⟩ => ⟨10, by omega⟩
  | ⟨10, _⟩ => ⟨11, by omega⟩
  | ⟨11, _⟩ => ⟨8, by omega⟩

/-- Explicit 1-vertex, 2-edge, 4-face 2-complex whose vertex link is `K_4` (planar
    and 3-connected), yet admitting **no 3-thickening** due to the edge-compatibility
    vs. 1-gon cocycle obstruction. -/
def complexObs : CombinatorialTwoComplex where
  numVerts := 1
  numEdges := 2
  src := fun _ => ⟨0, by omega⟩
  tgt := fun _ => ⟨0, by omega⟩
  numFaces := 4
  faceSteps := fun f =>
    match f with
    | ⟨0, _⟩ => [(⟨0, by omega⟩, .pos)]
    | ⟨1, _⟩ => [(⟨1, by omega⟩, .pos)]
    | ⟨2, _⟩ => [(⟨0, by omega⟩, .pos), (⟨1, by omega⟩, .neg)]
    | ⟨3, _⟩ => [(⟨0, by omega⟩, .pos), (⟨1, by omega⟩, .pos)]
  face_nonempty := by decide
  face_closed := by decide

/-- Explicit 1-vertex, 2-edge, 3-face 2-complex whose vertex link is `K_4` and
    which admits an **orientable 3-thickening**. -/
def complexOri : CombinatorialTwoComplex where
  numVerts := 1
  numEdges := 2
  src := fun _ => ⟨0, by omega⟩
  tgt := fun _ => ⟨0, by omega⟩
  numFaces := 3
  faceSteps := fun f =>
    match f with
    | ⟨0, _⟩ => [(⟨0, by omega⟩, .pos)]
    | ⟨1, _⟩ => [(⟨1, by omega⟩, .pos)]
    | ⟨2, _⟩ =>
      [ (⟨0, by omega⟩, .pos), (⟨1, by omega⟩, .pos),
        (⟨0, by omega⟩, .neg), (⟨1, by omega⟩, .neg) ]
  face_nonempty := by decide
  face_closed := by decide

/-- Explicit 1-vertex, 2-edge, 1-face (length 6) 2-complex whose vertex link is `K_4`,
    which admits a **non-orientable 3-thickening** but **no orientable 3-thickening**. -/
def complexNonOri : CombinatorialTwoComplex where
  numVerts := 1
  numEdges := 2
  src := fun _ => ⟨0, by omega⟩
  tgt := fun _ => ⟨0, by omega⟩
  numFaces := 1
  faceSteps := fun _ =>
    [ (⟨0, by omega⟩, .neg), (⟨1, by omega⟩, .pos), (⟨0, by omega⟩, .pos),
      (⟨1, by omega⟩, .neg), (⟨1, by omega⟩, .neg), (⟨0, by omega⟩, .neg) ]
  face_nonempty := by decide
  face_closed := by decide

/-- Main theorem answering MO 488125:
    1. Every finite graph (1-complex with no 2-cells) admits an orientable 3-thickening.
    2. Vertex-orientation gauge flips preserve 3-thickenings, and a 3-thickening is
       orientable iff it is gauge-equivalent to one with all 1-handles orientation-preserving.
    3. Euler's bound `E + 6 ≤ 3 * V` holds for every connected simple graph with
       minimum degree ≥ 2 admitting a planar rotation system; hence `K_5` admits no
       planar rotation system and `coneK5` admits no 3-thickening (planarity of vertex
       links is necessary).
    4. `K_4` admits exactly two planar rotation systems (`k4RotPosFun` and `k4RotNegFun`);
       moreover, among 2-complexes with planar 3-connected vertex link `K_4`:
       - `complexObs` has planar vertex link yet admits **no 3-thickening** (planarity
         of vertex links is not sufficient without edge-compatibility + cocycle),
       - `complexOri` admits an **orientable 3-thickening**,
       - `complexNonOri` admits a **3-thickening** yet **no orientable 3-thickening**. -/
theorem main :
    -- (1) Every finite graph (no 2-cells) admits an orientable 3-thickening
    (∀ X : CombinatorialTwoComplex, X.numFaces = 0 →
      ∃ T : ThreeThickening X, IsOrientableThickening T) ∧
    -- (2) Gauge transformations preserve 3-thickenings and characterize orientability
    (∀ (X : CombinatorialTwoComplex) (T : ThreeThickening X) (ε : Fin X.numVerts → Sign),
      ∃ T' : ThreeThickening X,
        (∀ e, T'.edgeSign e = ((ε (X.src e)).mul (T.edgeSign e)).mul (ε (X.tgt e))) ∧
        (∀ v, (T'.vertRot v).rot.toFun =
          match ε v with
          | .pos => (T.vertRot v).rot.toFun
          | .neg => (T.vertRot v).rot.invFun)) ∧
    (∀ (X : CombinatorialTwoComplex) (T : ThreeThickening X),
      IsOrientableThickening T ↔
        ∃ T' : ThreeThickening X, GaugeEquivalent T T' ∧ ∀ e, T'.edgeSign e = .pos) ∧
    -- (3) Necessity of planar vertex links: Euler bound, non-planarity of K_5, coneK5
    (∀ (G : FinGraph) (ρ : PlanarRotationSystem G),
      G.IsSimple → G.IsConnected → 0 < G.numEdges → (∀ d, ρ.rot.toFun d ≠ d) →
      G.numEdges + 6 ≤ 3 * G.numVerts) ∧
    (¬ Nonempty (PlanarRotationSystem graphK5)) ∧
    (¬ Nonempty (ThreeThickening coneK5)) ∧
    -- (4) Whitney uniqueness of K_4 and the three K_4-link 2-complexes
    (∃ ρ₁ ρ₂ : PlanarRotationSystem graphK4,
      ρ₁.rot.toFun = k4RotPosFun ∧ ρ₂.rot.toFun = k4RotNegFun ∧
      ∀ ρ : PlanarRotationSystem graphK4,
        ρ.rot.toFun = k4RotPosFun ∨ ρ.rot.toFun = k4RotNegFun) ∧
    (Nonempty (PlanarRotationSystem (vertexLink complexObs ⟨0, Nat.zero_lt_one⟩)) ∧
      ¬ Nonempty (ThreeThickening complexObs)) ∧
    (∃ T : ThreeThickening complexOri, IsOrientableThickening T) ∧
    (Nonempty (ThreeThickening complexNonOri) ∧
      ∀ T : ThreeThickening complexNonOri, ¬ IsOrientableThickening T) := by
  sorry

end OMA.S_mo_488125
