import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation

namespace OMA.S_mo_508999

/-!
# Pachner Theory for Semi-Simplicial Sets ($\Delta$-Sets) vs. Simplicial Complexes

We formalize the combinatorial topology of 1-dimensional and 2-dimensional finite
semi-simplicial sets ($\Delta$-sets) and compare them with finite abstract simplicial
complexes:
1. Strict succinctness: closed 1-manifold simplicial complexes require at least 3 vertices
   and 3 edges (and closed 2-manifold simplicial complexes require at least 4 vertices and
   4 triangles), whereas $\Delta$-sets realize $S^1$ with 1 vertex and 1 edge and $S^2$
   with 3 vertices, 3 edges, and 2 triangles (all with exact Euler characteristics).
2. Generalized 1D Pachner completeness for $\Delta$-sets: every connected oriented closed
   1-manifold $\Delta$-set has $\chi = 0$, and any two such $\Delta$-sets are equivalent
   under 1-2 / 2-1 $\Delta$-set Pachner moves and $\Delta$-set isomorphisms.
3. Barycentric subdivision bridge: for every connected oriented closed 1-manifold
   $\Delta$-set $X$, its second barycentric subdivision $\mathrm{Sd}^2(X)$ is a simple
   (simplicial-complex) connected oriented closed 1-manifold $\Delta$-set that is
   Pachner-equivalent to $X$.
4. Generalized 2D Pachner moves on $\Delta$-sets: both the 1-3 stellar subdivision and
   the 2-2 bistellar flip preserve all three simplicial identities and strictly preserve
   the Euler characteristic $\chi = |V| - |E| + |F|$, with a concrete 1-3 subdivision
   of the 2-triangle $\Delta$-set sphere $S^2$.
-/

/-- A finite nonempty closed 1-manifold abstract simplicial complex: every edge has
cardinality 2 and every vertex is incident to exactly 2 edges. -/
structure SimplicialComplex1D where
  V : Type
  instFintypeV : Fintype V
  instDecEqV : DecidableEq V
  E : Finset (Finset V)
  edge_card : ∀ e ∈ E, e.card = 2
  vertex_deg : ∀ v : V, (E.filter (fun e => v ∈ e)).card = 2
  nonempty : Nonempty V

instance (K : SimplicialComplex1D) : Fintype K.V := K.instFintypeV
instance (K : SimplicialComplex1D) : DecidableEq K.V := K.instDecEqV

/-- A finite nonempty closed 2-pseudomanifold abstract simplicial complex: every 2-simplex
has cardinality 3 and every 2-element edge lies in either 0 or 2 triangles. -/
structure SimplicialComplex2D where
  V : Type
  instFintypeV : Fintype V
  instDecEqV : DecidableEq V
  F : Finset (Finset V)
  face_card : ∀ t ∈ F, t.card = 3
  edge_link : ∀ e : Finset V, e.card = 2 →
    (F.filter (fun t => e ⊆ t)).card = 0 ∨ (F.filter (fun t => e ⊆ t)).card = 2
  nonempty : F.Nonempty

instance (K : SimplicialComplex2D) : Fintype K.V := K.instFintypeV
instance (K : SimplicialComplex2D) : DecidableEq K.V := K.instDecEqV

/-- A finite 1-dimensional semi-simplicial set ($\Delta$-set) with face maps
`d₀, d₁ : E → V` (target and source of each 1-simplex). -/
structure DeltaSet1D where
  V : Type
  instFintypeV : Fintype V
  instDecEqV : DecidableEq V
  E : Type
  instFintypeE : Fintype E
  instDecEqE : DecidableEq E
  d₀ : E → V
  d₁ : E → V

instance (X : DeltaSet1D) : Fintype X.V := X.instFintypeV
instance (X : DeltaSet1D) : DecidableEq X.V := X.instDecEqV
instance (X : DeltaSet1D) : Fintype X.E := X.instFintypeE
instance (X : DeltaSet1D) : DecidableEq X.E := X.instDecEqE

/-- Euler characteristic of a finite 1-dimensional $\Delta$-set. -/
def eulerChar1D (X : DeltaSet1D) : ℤ :=
  (Fintype.card X.V : ℤ) - (Fintype.card X.E : ℤ)

/-- Directed adjacency along 1-simplices of a 1D $\Delta$-set. -/
def step1D (X : DeltaSet1D) (a b : X.V) : Prop :=
  ∃ e : X.E, X.d₁ e = a ∧ X.d₀ e = b

/-- A 1D $\Delta$-set is a connected oriented closed 1-manifold if `d₀` and `d₁` are
bijections (every vertex has in-degree 1 and out-degree 1) and the directed edge
relation is strongly connected on a nonempty vertex set. -/
def IsConnectedOriented1Manifold (X : DeltaSet1D) : Prop :=
  Function.Bijective X.d₀ ∧ Function.Bijective X.d₁ ∧ Nonempty X.V ∧
    ∀ u v : X.V, Relation.ReflTransGen (step1D X) u v

/-- A 1D $\Delta$-set is simple (comes from an abstract simplicial complex) if it has no
self-loops and no parallel or antiparallel distinct 1-simplices. -/
def IsSimple1D (X : DeltaSet1D) : Prop :=
  (∀ e : X.E, X.d₀ e ≠ X.d₁ e) ∧
    ∀ e₁ e₂ : X.E,
      ((X.d₀ e₁ = X.d₀ e₂ ∧ X.d₁ e₁ = X.d₁ e₂) ∨
        (X.d₀ e₁ = X.d₁ e₂ ∧ X.d₁ e₁ = X.d₀ e₂)) → e₁ = e₂

/-- Isomorphism of 1D $\Delta$-sets. -/
def DeltaSet1DIso (X Y : DeltaSet1D) : Prop :=
  ∃ (eV : X.V ≃ Y.V) (eE : X.E ≃ Y.E),
    (∀ e : X.E, eV (X.d₀ e) = Y.d₀ (eE e)) ∧
    (∀ e : X.E, eV (X.d₁ e) = Y.d₁ (eE e))

/-- 1-2 Pachner subdivision of a 1D $\Delta$-set along a 1-simplex `e₀`: splits `e₀`
(with source `d₁ e₀` and target `d₀ e₀`) by inserting a new vertex `none` and replacing
`e₀` by two 1-simplices `some e₀ : d₁ e₀ → none` and `none : none → d₀ e₀`. -/
def subdivide1D (X : DeltaSet1D) (e₀ : X.E) : DeltaSet1D where
  V := Option X.V
  instFintypeV := inferInstance
  instDecEqV := inferInstance
  E := Option X.E
  instFintypeE := inferInstance
  instDecEqE := inferInstance
  d₀ := fun e => match e with
    | none => some (X.d₀ e₀)
    | some e' => if e' = e₀ then none else some (X.d₀ e')
  d₁ := fun e => match e with
    | none => none
    | some e' => some (X.d₁ e')

/-- Elementary 1D Pachner relation: $\Delta$-set isomorphism or 1-2 subdivision. -/
def Pachner1DRel (X Y : DeltaSet1D) : Prop :=
  DeltaSet1DIso X Y ∨ ∃ e₀ : X.E, Y = subdivide1D X e₀

/-- 1D Pachner equivalence on $\Delta$-sets: the equivalence relation generated by
$\Delta$-set isomorphisms, 1-2 subdivisions, and their inverse 2-1 merges. -/
def Pachner1DEquiv : DeltaSet1D → DeltaSet1D → Prop :=
  Relation.EqvGen Pachner1DRel

/-- First barycentric subdivision of a 1D $\Delta$-set: adds one barycenter per 1-simplex
and splits each 1-simplex into two directed halves. -/
def sd1D (X : DeltaSet1D) : DeltaSet1D where
  V := X.V ⊕ X.E
  instFintypeV := inferInstance
  instDecEqV := inferInstance
  E := X.E × Bool
  instFintypeE := inferInstance
  instDecEqE := inferInstance
  d₀ := fun p => if p.2 then Sum.inl (X.d₀ p.1) else Sum.inr p.1
  d₁ := fun p => if p.2 then Sum.inr p.1 else Sum.inl (X.d₁ p.1)

/-- The standard oriented $n$-cycle 1D $\Delta$-set ($n \ge 1$). For $n = 1$ this is the
minimal 1-simplex $\Delta$-set model of $S^1$; for $n = 3$ it is $\partial \Delta^2$. -/
def stdCycle (n : ℕ) (hn : 0 < n) : DeltaSet1D where
  V := Fin n
  instFintypeV := inferInstance
  instDecEqV := inferInstance
  E := Fin n
  instFintypeE := inferInstance
  instDecEqE := inferInstance
  d₀ := fun e => ⟨(e.val + 1) % n, Nat.mod_lt _ hn⟩
  d₁ := fun e => e

/-- A finite 2-dimensional semi-simplicial set ($\Delta$-set) with face maps
`d₀E, d₁E : E → V` and `d₀F, d₁F, d₂F : F → E` satisfying all three simplicial
identities $d_i \circ d_j = d_{j-1} \circ d_i$ ($0 \le i < j \le 2$). -/
structure DeltaSet2D where
  V : Type
  instFintypeV : Fintype V
  instDecEqV : DecidableEq V
  E : Type
  instFintypeE : Fintype E
  instDecEqE : DecidableEq E
  F : Type
  instFintypeF : Fintype F
  instDecEqF : DecidableEq F
  d₀E : E → V
  d₁E : E → V
  d₀F : F → E
  d₁F : F → E
  d₂F : F → E
  simplicial_01 : ∀ t : F, d₀E (d₁F t) = d₀E (d₀F t)
  simplicial_02 : ∀ t : F, d₀E (d₂F t) = d₁E (d₀F t)
  simplicial_12 : ∀ t : F, d₁E (d₂F t) = d₁E (d₁F t)

instance (X : DeltaSet2D) : Fintype X.V := X.instFintypeV
instance (X : DeltaSet2D) : DecidableEq X.V := X.instDecEqV
instance (X : DeltaSet2D) : Fintype X.E := X.instFintypeE
instance (X : DeltaSet2D) : DecidableEq X.E := X.instDecEqE
instance (X : DeltaSet2D) : Fintype X.F := X.instFintypeF
instance (X : DeltaSet2D) : DecidableEq X.F := X.instDecEqF

/-- Euler characteristic of a finite 2-dimensional $\Delta$-set. -/
def eulerChar2D (X : DeltaSet2D) : ℤ :=
  (Fintype.card X.V : ℤ) - (Fintype.card X.E : ℤ) + (Fintype.card X.F : ℤ)

/-- Edge incidence multiplicity in a 2D $\Delta$-set: total number of triangle boundary
faces mapping to a given 1-simplex `e`. -/
def edgeIncidence2D (X : DeltaSet2D) (e : X.E) : ℕ :=
  (Finset.univ.filter (fun t : X.F => X.d₀F t = e)).card +
  (Finset.univ.filter (fun t : X.F => X.d₁F t = e)).card +
  (Finset.univ.filter (fun t : X.F => X.d₂F t = e)).card

/-- 2D 1-3 Pachner move (stellar subdivision of a 2-simplex `t₀`): adds 1 interior vertex,
3 interior edges from the 3 vertices of `t₀` to the new vertex, and replaces `t₀` by 3
new 2-simplices. -/
def pachner2D_1to3 (X : DeltaSet2D) (t₀ : X.F) : DeltaSet2D where
  V := Option X.V
  instFintypeV := inferInstance
  instDecEqV := inferInstance
  E := X.E ⊕ Fin 3
  instFintypeE := inferInstance
  instDecEqE := inferInstance
  F := { t : X.F // t ≠ t₀ } ⊕ Fin 3
  instFintypeF := inferInstance
  instDecEqF := inferInstance
  d₀E := fun e => match e with
    | Sum.inl e' => some (X.d₀E e')
    | Sum.inr _ => none
  d₁E := fun e => match e with
    | Sum.inl e' => some (X.d₁E e')
    | Sum.inr i => match i with
      | ⟨0, _⟩ => some (X.d₁E (X.d₁F t₀))
      | ⟨1, _⟩ => some (X.d₁E (X.d₀F t₀))
      | ⟨2, _⟩ => some (X.d₀E (X.d₀F t₀))
  d₀F := fun t => match t with
    | Sum.inl t' => Sum.inl (X.d₀F t'.val)
    | Sum.inr i => match i with
      | ⟨0, _⟩ => Sum.inr ⟨2, by decide⟩
      | ⟨1, _⟩ => Sum.inr ⟨2, by decide⟩
      | ⟨2, _⟩ => Sum.inr ⟨1, by decide⟩
  d₁F := fun t => match t with
    | Sum.inl t' => Sum.inl (X.d₁F t'.val)
    | Sum.inr i => match i with
      | ⟨0, _⟩ => Sum.inr ⟨1, by decide⟩
      | ⟨1, _⟩ => Sum.inr ⟨0, by decide⟩
      | ⟨2, _⟩ => Sum.inr ⟨0, by decide⟩
  d₂F := fun t => match t with
    | Sum.inl t' => Sum.inl (X.d₂F t'.val)
    | Sum.inr i => match i with
      | ⟨0, _⟩ => Sum.inl (X.d₀F t₀)
      | ⟨1, _⟩ => Sum.inl (X.d₁F t₀)
      | ⟨2, _⟩ => Sum.inl (X.d₂F t₀)
  simplicial_01 := fun t => by
    cases t with
    | inl t' => exact congrArg some (X.simplicial_01 t'.val)
    | inr i =>
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
  simplicial_02 := fun t => by
    cases t with
    | inl t' => exact congrArg some (X.simplicial_02 t'.val)
    | inr i =>
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ => exact congrArg some (X.simplicial_01 t₀)
      | 2, _ => exact congrArg some (X.simplicial_02 t₀)
  simplicial_12 := fun t => by
    cases t with
    | inl t' => exact congrArg some (X.simplicial_12 t'.val)
    | inr i =>
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => exact congrArg some (X.simplicial_12 t₀)

/-- 2D 2-2 Pachner bistellar flip across an interior diagonal edge `e₀` shared as `d₂F`
by two distinct 2-simplices `t₁ ≠ t₂` (and unused by all other 2-simplices and all other
boundary edges of `t₁, t₂`): replaces `e₀` by the opposite diagonal connecting the two
opposite vertices and replaces `t₁, t₂` by the two flipped triangles. -/
def pachner2D_2to2 (X : DeltaSet2D) (e₀ : X.E) (t₁ t₂ : X.F)
    (ht₁ : X.d₂F t₁ = e₀) (ht₂ : X.d₂F t₂ = e₀)
    (ha₁ : X.d₀F t₁ ≠ e₀) (hb₁ : X.d₁F t₁ ≠ e₀)
    (ha₂ : X.d₀F t₂ ≠ e₀) (hb₂ : X.d₁F t₂ ≠ e₀)
    (hrest : ∀ t : X.F, t ≠ t₁ → t ≠ t₂ →
      X.d₀F t ≠ e₀ ∧ X.d₁F t ≠ e₀ ∧ X.d₂F t ≠ e₀) : DeltaSet2D where
  V := X.V
  instFintypeV := inferInstance
  instDecEqV := inferInstance
  E := { e : X.E // e ≠ e₀ } ⊕ Unit
  instFintypeE := inferInstance
  instDecEqE := inferInstance
  F := { t : X.F // t ≠ t₁ ∧ t ≠ t₂ } ⊕ Bool
  instFintypeF := inferInstance
  instDecEqF := inferInstance
  d₀E := fun e => match e with
    | Sum.inl e' => X.d₀E e'.val
    | Sum.inr () => X.d₀E (X.d₀F t₂)
  d₁E := fun e => match e with
    | Sum.inl e' => X.d₁E e'.val
    | Sum.inr () => X.d₀E (X.d₀F t₁)
  d₀F := fun t => match t with
    | Sum.inl t' => Sum.inl ⟨X.d₀F t'.val, (hrest t'.val t'.property.1 t'.property.2).1⟩
    | Sum.inr _ => Sum.inr ()
  d₁F := fun t => match t with
    | Sum.inl t' => Sum.inl ⟨X.d₁F t'.val, (hrest t'.val t'.property.1 t'.property.2).2.1⟩
    | Sum.inr false => Sum.inl ⟨X.d₀F t₂, ha₂⟩
    | Sum.inr true => Sum.inl ⟨X.d₁F t₂, hb₂⟩
  d₂F := fun t => match t with
    | Sum.inl t' => Sum.inl ⟨X.d₂F t'.val, (hrest t'.val t'.property.1 t'.property.2).2.2⟩
    | Sum.inr false => Sum.inl ⟨X.d₀F t₁, ha₁⟩
    | Sum.inr true => Sum.inl ⟨X.d₁F t₁, hb₁⟩
  simplicial_01 := fun t => by
    cases t with
    | inl t' => exact X.simplicial_01 t'.val
    | inr b =>
      cases b
      · rfl
      · exact X.simplicial_01 t₂
  simplicial_02 := fun t => by
    cases t with
    | inl t' => exact X.simplicial_02 t'.val
    | inr b =>
      cases b
      · rfl
      · exact X.simplicial_01 t₁
  simplicial_12 := fun t => by
    cases t with
    | inl t' => exact X.simplicial_12 t'.val
    | inr b =>
      cases b
      · calc X.d₁E (X.d₀F t₁) = X.d₀E (X.d₂F t₁) := (X.simplicial_02 t₁).symm
          _ = X.d₀E (X.d₂F t₂) := by rw [ht₁, ht₂]
          _ = X.d₁E (X.d₀F t₂) := X.simplicial_02 t₂
      · calc X.d₁E (X.d₁F t₁) = X.d₁E (X.d₂F t₁) := (X.simplicial_12 t₁).symm
          _ = X.d₁E (X.d₂F t₂) := by rw [ht₁, ht₂]
          _ = X.d₁E (X.d₁F t₂) := X.simplicial_12 t₂

/-- Concrete minimal 2-triangle $\Delta$-set model of the 2-sphere $S^2$: two 2-simplices
glued along their common 3-cycle boundary (3 vertices, 3 edges, 2 triangles, $\chi = 2$). -/
def sphere2DeltaSet : DeltaSet2D where
  V := Fin 3
  instFintypeV := inferInstance
  instDecEqV := inferInstance
  E := Fin 3
  instFintypeE := inferInstance
  instDecEqE := inferInstance
  F := Fin 2
  instFintypeF := inferInstance
  instDecEqF := inferInstance
  d₀E := fun e => match e with
    | ⟨0, _⟩ => ⟨2, by decide⟩
    | ⟨1, _⟩ => ⟨2, by decide⟩
    | ⟨2, _⟩ => ⟨1, by decide⟩
  d₁E := fun e => match e with
    | ⟨0, _⟩ => ⟨1, by decide⟩
    | ⟨1, _⟩ => ⟨0, by decide⟩
    | ⟨2, _⟩ => ⟨0, by decide⟩
  d₀F := fun _ => ⟨0, by decide⟩
  d₁F := fun _ => ⟨1, by decide⟩
  d₂F := fun _ => ⟨2, by decide⟩
  simplicial_01 := fun _ => rfl
  simplicial_02 := fun _ => rfl
  simplicial_12 := fun _ => rfl

/--
Main theorem for `mo-508999`: Pachner theory for semi-simplicial sets ($\Delta$-sets)
versus abstract simplicial complexes.

1. **Strict succinctness**: Every closed 1-manifold simplicial complex has at least 3
   vertices and 3 edges, and every closed 2-pseudomanifold simplicial complex has at least
   4 vertices and 4 triangles; in contrast, `stdCycle 1` realizes $S^1$ as a connected
   closed 1-manifold $\Delta$-set with 1 vertex and 1 edge, and `sphere2DeltaSet` realizes
   $S^2$ as a closed 2-manifold $\Delta$-set (every edge incident to 2 triangles, $\chi = 2$)
   with only 3 vertices, 3 edges, and 2 triangles.
2. **1D generalized Pachner completeness**: Every connected oriented closed 1-manifold
   $\Delta$-set has $\chi = 0$, and any two such $\Delta$-sets are `Pachner1DEquiv` (in
   particular, `stdCycle 1` is Pachner-equivalent to `stdCycle 3`).
3. **Second barycentric subdivision bridge**: For every connected oriented closed
   1-manifold $\Delta$-set $X$, $\mathrm{Sd}^2(X)$ is a simple (simplicial-complex)
   connected oriented closed 1-manifold $\Delta$-set that is `Pachner1DEquiv` to $X$.
4. **2D Pachner moves and Euler characteristic invariance**: Both 1-3 stellar subdivision
   and 2-2 bistellar flips preserve `eulerChar2D`, and applying `pachner2D_1to3` to
   `sphere2DeltaSet` produces a 2-manifold $\Delta$-set with 4 vertices, 6 edges, 4
   triangles, and $\chi = 2$.
-/
theorem main :
    (∀ K : SimplicialComplex1D, 3 ≤ Fintype.card K.V ∧ 3 ≤ K.E.card) ∧
    (∀ K : SimplicialComplex2D, 4 ≤ Fintype.card K.V ∧ 4 ≤ K.F.card) ∧
    (IsConnectedOriented1Manifold (stdCycle 1 (by decide)) ∧
      Fintype.card (stdCycle 1 (by decide)).V = 1 ∧
      Fintype.card (stdCycle 1 (by decide)).E = 1 ∧
      ¬ IsSimple1D (stdCycle 1 (by decide))) ∧
    (Fintype.card sphere2DeltaSet.V = 3 ∧
      Fintype.card sphere2DeltaSet.E = 3 ∧
      Fintype.card sphere2DeltaSet.F = 2 ∧
      eulerChar2D sphere2DeltaSet = 2 ∧
      ∀ e : sphere2DeltaSet.E, edgeIncidence2D sphere2DeltaSet e = 2) ∧
    (∀ X : DeltaSet1D, IsConnectedOriented1Manifold X → eulerChar1D X = 0) ∧
    (∀ X Y : DeltaSet1D, IsConnectedOriented1Manifold X → IsConnectedOriented1Manifold Y →
      Pachner1DEquiv X Y) ∧
    (∀ X : DeltaSet1D, IsConnectedOriented1Manifold X →
      IsConnectedOriented1Manifold (sd1D (sd1D X)) ∧
      IsSimple1D (sd1D (sd1D X)) ∧
      Pachner1DEquiv X (sd1D (sd1D X))) ∧
    (∀ (X : DeltaSet2D) (t₀ : X.F),
      eulerChar2D (pachner2D_1to3 X t₀) = eulerChar2D X) ∧
    (∀ (X : DeltaSet2D) (e₀ : X.E) (t₁ t₂ : X.F)
      (hne : t₁ ≠ t₂)
      (ht₁ : X.d₂F t₁ = e₀) (ht₂ : X.d₂F t₂ = e₀)
      (ha₁ : X.d₀F t₁ ≠ e₀) (hb₁ : X.d₁F t₁ ≠ e₀)
      (ha₂ : X.d₀F t₂ ≠ e₀) (hb₂ : X.d₁F t₂ ≠ e₀)
      (hrest : ∀ t : X.F, t ≠ t₁ → t ≠ t₂ →
        X.d₀F t ≠ e₀ ∧ X.d₁F t ≠ e₀ ∧ X.d₂F t ≠ e₀),
      eulerChar2D (pachner2D_2to2 X e₀ t₁ t₂ ht₁ ht₂ ha₁ hb₁ ha₂ hb₂ hrest) =
        eulerChar2D X) ∧
    (let S' := pachner2D_1to3 sphere2DeltaSet ⟨0, by decide⟩;
      Fintype.card S'.V = 4 ∧ Fintype.card S'.E = 6 ∧ Fintype.card S'.F = 4 ∧
      eulerChar2D S' = 2 ∧ ∀ e : S'.E, edgeIncidence2D S' e = 2) := by
  sorry

end OMA.S_mo_508999
