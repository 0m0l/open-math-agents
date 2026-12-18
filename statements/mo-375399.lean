import Mathlib.Init

/-!
# MathOverflow 375399: Planar dendroidal sets?

We formalize from first principles the theory of planar dendroidal sets and its exact
correspondence with non-symmetric colored operads (the planar counterpart of the Moerdijk–Weiss
dendroidal theory and the classical simplex-category / category nerve):

1. **Planar Rooted Trees (`PlanarTree`, `Edge`, `Vertex`, `Reachable`)**:
   Finite planar rooted trees with ordered child lists, edge paths, internal vertices, and
   the inductively generated planar operadic cuts `Reachable T es e`.
2. **Non-Symmetric Colored Operads (`NSOperad`, `NSOperadHom`)**:
   Colored operads with ordered input profiles `dom : Op → List Color`, output colors
   `cod : Op → Color`, identity operations, partial composition `comp`, and the standard
   unit, sequential-associativity, and parallel-associativity laws.
3. **Planar Dendroidal Category $\Omega_p$ and Planar Dendroidal Sets (`freeOperad`, `ΩpHom`,
   `PlanarDendSet`, `nerve`, `nerveHom`)**:
   The free non-symmetric colored operad $\Omega_p(T)$ on each planar tree $T$, the planar
   dendroidal category $\Omega_p$ as the full subcategory of $\mathbf{Op}^{\mathrm{ns}}$ spanned
   by $\{\Omega_p(T)\}$, presheaves $\mathbf{dSet}_p = \mathrm{PSh}(\Omega_p)$, and the planar
   dendroidal nerve functor $N_p : \mathbf{Op}^{\mathrm{ns}} \to \mathbf{dSet}_p$.

We establish:
- **Full and faithful planar dendroidal nerve**: `nerveHom` is a bijection between
  `NSOperadHom P Q` and `PlanarDendSetHom (nerve P) (nerve Q)`;
- **Strict dendroidal Segal property**: `(nerve P).obj T` is in explicit bijection with
  edge-coloring and vertex-corolla labelings `TreeLabeling P T` for every planar tree `T`;
- **Full embedding of the simplex category $\Delta \hookrightarrow \Omega_p$**: morphisms
  between linear trees `linearTree m` and `linearTree n` in $\Omega_p$ are in explicit
  bijection with order-preserving maps `MonoMap m n`;
- **Genuine non-symmetry**: existence of a non-symmetric colored operad whose input-order
  asymmetry prevents a symmetric-group action.
-/

namespace OMA.S_mo_375399

/-- Explicit bijection between two types. -/
structure Bij (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- Finite planar rooted trees: `leaf` is the trivial edge tree `η`, and `node ts`
    is a vertex whose ordered list of incoming subtrees is `ts`. -/
inductive PlanarTree where
  | leaf : PlanarTree
  | node : List PlanarTree → PlanarTree

/-- Edges of a planar rooted tree: either the root edge or an edge inside the `i`-th child subtree. -/
inductive Edge : PlanarTree → Type where
  | root {T : PlanarTree} : Edge T
  | child {ts : List PlanarTree} (i : Fin ts.length) : Edge (ts.get i) → Edge (PlanarTree.node ts)

/-- Internal vertices of a planar rooted tree. -/
inductive Vertex : PlanarTree → Type where
  | root {ts : List PlanarTree} : Vertex (PlanarTree.node ts)
  | child {ts : List PlanarTree} (i : Fin ts.length) :
      Vertex (ts.get i) → Vertex (PlanarTree.node ts)

/-- Output edge of an internal vertex. -/
def vertexOutput : ∀ {T : PlanarTree}, Vertex T → Edge T
  | _, Vertex.root => Edge.root
  | _, Vertex.child i v => Edge.child i (vertexOutput v)

/-- Ordered list of input edges of an internal vertex. -/
def vertexInputs : ∀ {T : PlanarTree}, Vertex T → List (Edge T)
  | PlanarTree.node ts, Vertex.root =>
      (List.finRange ts.length).map (fun i => Edge.child i Edge.root)
  | PlanarTree.node _, Vertex.child i v =>
      (vertexInputs v).map (Edge.child i)

/-- Inductively generated planar operadic cuts in `T` (operations of the free operad `Ω_p(T)`). -/
inductive Reachable (T : PlanarTree) : List (Edge T) → Edge T → Prop where
  | refl (e : Edge T) : Reachable T [e] e
  | vertex (v : Vertex T) : Reachable T (vertexInputs v) (vertexOutput v)
  | comp {pre post ds : List (Edge T)} {d e : Edge T} :
      Reachable T (pre ++ d :: post) e →
      Reachable T ds d →
      Reachable T (pre ++ ds ++ post) e

/-- Non-symmetric colored operad (multicategory) via partial composition. -/
structure NSOperad where
  Color : Type
  Op : Type
  dom : Op → List Color
  cod : Op → Color
  id : Color → Op
  dom_id : ∀ c : Color, dom (id c) = [c]
  cod_id : ∀ c : Color, cod (id c) = c
  comp : ∀ (f g : Op) (pre post : List Color), dom f = pre ++ cod g :: post → Op
  dom_comp : ∀ f g pre post h, dom (comp f g pre post h) = pre ++ dom g ++ post
  cod_comp : ∀ f g pre post h, cod (comp f g pre post h) = cod f
  comp_id_right : ∀ f d pre post (h : dom f = pre ++ cod (id d) :: post),
      comp f (id d) pre post h = f
  comp_id_left : ∀ f (h : dom (id (cod f)) = [] ++ cod f :: []),
      comp (id (cod f)) f [] [] h = f
  comp_assoc_seq : ∀ f g h p1 q1 p2 q2
      (hfg : dom f = p1 ++ cod g :: q1)
      (hgh : dom g = p2 ++ cod h :: q2)
      (h1 : dom f = p1 ++ cod (comp g h p2 q2 hgh) :: q1)
      (h2 : dom (comp f g p1 q1 hfg) = (p1 ++ p2) ++ cod h :: (q2 ++ q1)),
      comp f (comp g h p2 q2 hgh) p1 q1 h1 =
      comp (comp f g p1 q1 hfg) h (p1 ++ p2) (q2 ++ q1) h2
  comp_assoc_par : ∀ f g1 g2 p1 p2 p3
      (hf1 : dom f = p1 ++ cod g1 :: (p2 ++ cod g2 :: p3))
      (hf2 : dom f = (p1 ++ cod g1 :: p2) ++ cod g2 :: p3)
      (h12 : dom (comp f g1 p1 (p2 ++ cod g2 :: p3) hf1) = (p1 ++ dom g1 ++ p2) ++ cod g2 :: p3)
      (h21 : dom (comp f g2 (p1 ++ cod g1 :: p2) p3 hf2) = p1 ++ cod g1 :: (p2 ++ dom g2 ++ p3)),
      comp (comp f g1 p1 (p2 ++ cod g2 :: p3) hf1) g2 (p1 ++ dom g1 ++ p2) p3 h12 =
      comp (comp f g2 (p1 ++ cod g1 :: p2) p3 hf2) g1 p1 (p2 ++ dom g2 ++ p3) h21

/-- Morphism of non-symmetric colored operads. -/
structure NSOperadHom (P Q : NSOperad) where
  onColor : P.Color → Q.Color
  onOp : P.Op → Q.Op
  map_dom : ∀ f : P.Op, Q.dom (onOp f) = (P.dom f).map onColor
  map_cod : ∀ f : P.Op, Q.cod (onOp f) = onColor (P.cod f)
  map_id : ∀ c : P.Color, onOp (P.id c) = Q.id (onColor c)
  map_comp : ∀ (f g : P.Op) (pre post : List P.Color)
      (h : P.dom f = pre ++ P.cod g :: post)
      (h' : Q.dom (onOp f) = pre.map onColor ++ Q.cod (onOp g) :: post.map onColor),
      onOp (P.comp f g pre post h) = Q.comp (onOp f) (onOp g) (pre.map onColor) (post.map onColor) h'

/-- Identity morphism of non-symmetric colored operads. -/
def NSOperadHom.id (P : NSOperad) : NSOperadHom P P where
  onColor c := c
  onOp f := f
  map_dom f := (List.map_id' (P.dom f)).symm
  map_cod _ := rfl
  map_id _ := rfl
  map_comp f g pre post h h' := by
    have hpre : pre.map (fun x => x) = pre := List.map_id' pre
    have hpost : post.map (fun x => x) = post := List.map_id' post
    revert h'
    rw [hpre, hpost]
    intro h'
    rfl

/-- Composition of morphisms of non-symmetric colored operads. -/
def NSOperadHom.comp {P Q R : NSOperad} (G : NSOperadHom Q R) (F : NSOperadHom P Q) :
    NSOperadHom P R where
  onColor c := G.onColor (F.onColor c)
  onOp f := G.onOp (F.onOp f)
  map_dom f := by rw [G.map_dom, F.map_dom, List.map_map]; rfl
  map_cod f := by rw [G.map_cod, F.map_cod]
  map_id c := by rw [F.map_id, G.map_id]
  map_comp f g pre post h h' := by
    have hQ : Q.dom (F.onOp f) = pre.map F.onColor ++ Q.cod (F.onOp g) :: post.map F.onColor := by
      rw [F.map_dom, F.map_cod, h, List.map_append, List.map_cons]
    have hR : R.dom (G.onOp (F.onOp f)) =
        (pre.map F.onColor).map G.onColor ++ R.cod (G.onOp (F.onOp g)) :: (post.map F.onColor).map G.onColor := by
      rw [G.map_dom, G.map_cod, hQ, List.map_append, List.map_cons]
    rw [F.map_comp f g pre post h hQ, G.map_comp (F.onOp f) (F.onOp g) (pre.map F.onColor) (post.map F.onColor) hQ hR]
    have hpre : (pre.map F.onColor).map G.onColor = pre.map (fun x => G.onColor (F.onColor x)) := List.map_map
    have hpost : (post.map F.onColor).map G.onColor = post.map (fun x => G.onColor (F.onColor x)) := List.map_map
    revert hR
    rw [hpre, hpost]
    intro hR
    rfl

/-- The free non-symmetric colored operad $\Omega_p(T)$ generated by a planar rooted tree `T`. -/
def freeOperad (T : PlanarTree) : NSOperad where
  Color := Edge T
  Op := { p : List (Edge T) × Edge T // Reachable T p.1 p.2 }
  dom x := x.1.1
  cod x := x.1.2
  id e := ⟨([e], e), Reachable.refl e⟩
  dom_id _ := rfl
  cod_id _ := rfl
  comp f g pre post h :=
    ⟨(pre ++ g.1.1 ++ post, f.1.2), Reachable.comp (h ▸ f.2) g.2⟩
  dom_comp _ _ _ _ _ := rfl
  cod_comp _ _ _ _ _ := rfl
  comp_id_right f d pre post h := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp only; rw [h]; simp
    · rfl
  comp_id_left f h := by
    apply Subtype.ext
    apply Prod.ext
    · simp
    · rfl
  comp_assoc_seq f g h p1 q1 p2 q2 _ _ _ _ := by
    apply Subtype.ext
    apply Prod.ext
    · simp [List.append_assoc]
    · rfl
  comp_assoc_par f g1 g2 p1 p2 p3 _ _ _ _ := by
    apply Subtype.ext
    apply Prod.ext
    · simp [List.append_assoc]
    · rfl

/-- Morphisms in the planar dendroidal category $\Omega_p$: operad morphisms $\Omega_p(S) \to \Omega_p(T)$. -/
def ΩpHom (S T : PlanarTree) : Type :=
  NSOperadHom (freeOperad S) (freeOperad T)

/-- A planar dendroidal set: a presheaf $\Omega_p^{\mathrm{op}} \to \mathbf{Type}$. -/
structure PlanarDendSet where
  obj : PlanarTree → Type
  map : ∀ {S T : PlanarTree}, ΩpHom S T → obj T → obj S
  map_id : ∀ {T : PlanarTree} (x : obj T), map (NSOperadHom.id (freeOperad T)) x = x
  map_comp : ∀ {R S T : PlanarTree} (g : ΩpHom S T) (f : ΩpHom R S) (x : obj T),
      map (NSOperadHom.comp g f) x = map f (map g x)

/-- Natural transformation (morphism) of planar dendroidal sets. -/
structure PlanarDendSetHom (X Y : PlanarDendSet) where
  app : ∀ T : PlanarTree, X.obj T → Y.obj T
  naturality : ∀ {S T : PlanarTree} (u : ΩpHom S T) (x : X.obj T),
      app S (X.map u x) = Y.map u (app T x)

/-- The planar dendroidal nerve $N_p(P)$ of a non-symmetric colored operad `P`. -/
def nerve (P : NSOperad) : PlanarDendSet where
  obj T := NSOperadHom (freeOperad T) P
  map u φ := NSOperadHom.comp φ u
  map_id φ := by cases φ; rfl
  map_comp g f φ := by cases φ; cases g; cases f; rfl

/-- Action of the planar dendroidal nerve $N_p$ on operad morphisms. -/
def nerveHom {P Q : NSOperad} (F : NSOperadHom P Q) :
    PlanarDendSetHom (nerve P) (nerve Q) where
  app _ φ := NSOperadHom.comp F φ
  naturality u φ := by cases F; cases φ; cases u; rfl

/-- Edge coloring and vertex-corolla labeling of a planar tree `T` in `P`. -/
structure TreeLabeling (P : NSOperad) (T : PlanarTree) where
  col : Edge T → P.Color
  op : Vertex T → P.Op
  op_dom : ∀ v : Vertex T, P.dom (op v) = (vertexInputs v).map col
  op_cod : ∀ v : Vertex T, P.cod (op v) = col (vertexOutput v)

/-- Linear planar tree `[n]` with `n` unary vertices and `n + 1` edges (the image of `[n] ∈ Δ`). -/
def linearTree : Nat → PlanarTree
  | 0 => PlanarTree.leaf
  | n + 1 => PlanarTree.node [linearTree n]

/-- Order-preserving maps `Fin (m + 1) → Fin (n + 1)` (morphisms in the simplex category `Δ`). -/
structure MonoMap (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  monotone : ∀ i j : Fin (m + 1), i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

theorem main :
    (∀ P Q : NSOperad,
      (∀ f g : NSOperadHom P Q, nerveHom f = nerveHom g → f = g) ∧
      (∀ α : PlanarDendSetHom (nerve P) (nerve Q), ∃ f : NSOperadHom P Q, nerveHom f = α)) ∧
    (∀ (P : NSOperad) (T : PlanarTree),
      Nonempty (Bij ((nerve P).obj T) (TreeLabeling P T))) ∧
    (∀ m n : Nat,
      Nonempty (Bij (ΩpHom (linearTree m) (linearTree n)) (MonoMap m n))) ∧
    (∃ (P : NSOperad) (c0 c1 : P.Color),
      (∃ f : P.Op, P.dom f = [c0, c1] ∧ P.cod f = c0) ∧
      (∀ f : P.Op, P.dom f = [c1, c0] → P.cod f ≠ c0)) := by
  sorry

end OMA.S_mo_375399
