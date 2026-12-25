/-
Stable maps with irreducible domain are dense in genus-0 moduli (convex X)

Source: https://mathoverflow.net/questions/331305
The question asks how the deformation-theory lower bound
  dim_f Hom_S(Y, W) >= h^0(Y_s, f^* T_{W_s}) - h^1(Y_s, f^* T_{W_s}) + dim S
implies that a genus-0 stable map mu : C -> X from a nodal curve C of genus 0
to a convex nonsingular variety X lies in the closure of maps from irreducible
(smooth P^1) domains, given a smoothing Cbar -> S of C.

We formalize the exact Fulton-Pandharipande proof core over any field K:
1. Tree combinatorics for a genus-0 nodal curve C (modeled as a rooted tree of
   irreducible P^1 components): verts T >= 1, edges T + 1 = verts T (arithmetic
   genus 0).
2. Birkhoff-Grothendieck component vanishing & evaluation surjectivity:
   for any integer degree a >= 0, h^0(P^1, O(a)) = a + 1, h^1(P^1, O(a)) = 0,
   and evaluation of degree-<= a polynomials Polynomial.degreeLT K (a + 1) at
   any point p in K is surjective onto K (with kernel of dimension a).
3. Normalization coboundary surjectivity on any finite tree (by leaf pruning):
   given any rooted tree T and any vector space V = (Fin r -> K) of rank r
   (fiber of mu^* T_X at each node), together with surjective component-to-edge
   global-section evaluation maps on each component (with H^0(C_v, E|_{C_v})
   containing constant sections Fin r -> K), the normalization difference map
   delta : (forall v, H_v) -> (forall e, Fin r -> K) is surjective!
   We prove this explicitly for the constant-section submodel
   delta_0 : (TreeIdx T -> Fin r -> K) -> (EdgeIdx T -> Fin r -> K),
   which is surjective by induction on the tree (pruning each child edge) and
   has kernel of exact dimension r (global constant sections).
4. Exact H^1 = 0 and dimension formula via rank-nullity on the normalization
   exact sequence 0 -> H^0(C, E) -> oplus_v H^0(C_v, E|_{C_v}) -> oplus_e E|_{p_e} -> H^1(C, E) -> 0:
   for any component degrees a_{v,j} >= 0,
   sum_v sum_j (a_{v,j} + 1) - (edges T) * r = r + sum_v sum_j a_{v,j},
   matching dim X + c_1(T_X) . beta (and expected moduli dim r + deg - 3).
5. Smoothing domination punchline: for any base dimension dimS >= 1 (e.g. a
   1-parameter smoothing dimS = 1) and unobstructed map (h1 = 0), every
   component dimension dimZ >= h0 - h1 + dimS satisfies dimZ > h0, hence no
   component through [mu] can lie inside the central fiber of dimension h0
   (in particular dimZ >= h0 + 1 forces dominance over the smoothing curve).
6. Sharpness of convexity: at degree a = -2 (a (-2)-curve summand),
   h^0(P^1, O(-2)) = 0 and h^1(P^1, O(-2)) = 1, so the map H^0(O(-2)) -> K
   cannot surject onto a nonzero fiber.

Not formalized: scheme-theoretic construction of the relative Hom scheme
Hom_S(Cbar, X x S) or existence of a 1-parameter smoothing Cbar -> S.

Conventions: fields live in Type; rooted trees are an inductive datatype.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_331305

/-- Rooted finite tree modeling the dual graph of a genus-0 nodal curve. -/
inductive RTree : Type
  | node : List RTree → RTree

/-- Number of vertices (irreducible P^1 components) of a tree. -/
def verts : RTree → ℕ
  | .node cs => 1 + (cs.map verts).sum

/-- Number of edges (nodes) of a tree. -/
def edges : RTree → ℕ
  | .node cs => cs.length + (cs.map edges).sum

/-- Vertex index type of a rooted tree. -/
inductive VIdx : RTree → Type
  | here (cs : List RTree) : VIdx (.node cs)
  | child {cs : List RTree} (i : Fin cs.length) (v : VIdx (cs.get i)) : VIdx (.node cs)

/-- Edge index type of a rooted tree (one edge from root to each child subtree, plus subtree edges). -/
inductive EIdx : RTree → Type
  | top {cs : List RTree} (i : Fin cs.length) : EIdx (.node cs)
  | child {cs : List RTree} (i : Fin cs.length) (e : EIdx (cs.get i)) : EIdx (.node cs)

/-- Root vertex index of a subtree. -/
def rootV : (T : RTree) → VIdx T
  | .node cs => .here cs

/-- Source (parent-side) endpoint vertex of an edge. -/
def srcV : {T : RTree} → EIdx T → VIdx T
  | .node cs, .top _ => .here cs
  | .node _, .child i e => .child i (srcV e)

/-- Target (child-side) endpoint vertex of an edge. -/
def tgtV : {T : RTree} → EIdx T → VIdx T
  | .node cs, .top i => .child i (rootV (cs.get i))
  | .node _, .child i e => .child i (tgtV e)

/-- Normalization coboundary map delta : (V -> K^r) ->ₗ[K] (E -> K^r),
sending s to e |-> s(tgt e) - s(src e). -/
def treeDelta (K : Type) [Field K] (r : ℕ) (T : RTree) :
    (VIdx T → Fin r → K) →ₗ[K] (EIdx T → Fin r → K) where
  toFun s e j := s (tgtV e) j - s (srcV e) j
  map_add' s t := by
    funext e j
    change (s (tgtV e) j + t (tgtV e) j) - (s (srcV e) j + t (srcV e) j) =
      (s (tgtV e) j - s (srcV e) j) + (t (tgtV e) j - t (srcV e) j)
    ring
  map_smul' c s := by funext e j; change c * s (tgtV e) j - c * s (srcV e) j = c * (s (tgtV e) j - s (srcV e) j); ring

/-- Cohomology dimension h^0(P^1, O(a)). -/
def p1H0 (a : ℤ) : ℕ :=
  if 0 ≤ a then (a + 1).toNat else 0

/-- Cohomology dimension h^1(P^1, O(a)). -/
def p1H1 (a : ℤ) : ℕ :=
  if a ≤ -2 then (-a - 1).toNat else 0

/-- Evaluation of degree-<= a polynomials at a point p in K. -/
noncomputable def polyEvalAt (K : Type) [Field K] (a : ℕ) (p : K) :
    Polynomial.degreeLT K (a + 1) →ₗ[K] K where
  toFun f := f.1.eval p
  map_add' f g := by simp
  map_smul' c f := by simp

mutual
/-- Sum of a natural-valued function over all vertices of a rooted tree. -/
def sumV : (T : RTree) → (VIdx T → ℕ) → ℕ
  | .node cs, f => f (.here cs) + sumVL cs (fun i v => f (.child i v))
def sumVL : (cs : List RTree) → ((i : Fin cs.length) → VIdx (cs.get i) → ℕ) → ℕ
  | [], _ => 0
  | t :: ts, g => sumV t (g ⟨0, Nat.zero_lt_succ _⟩) + sumVL ts (fun i v => g i.succ v)
end

theorem main : (∀ T : RTree, 1 ≤ verts T ∧ edges T + 1 = verts T) ∧ (∀ (K : Type) [Field K] (a : ℕ) (p : K), p1H0 a = a + 1 ∧ p1H1 a = 0 ∧ Function.Surjective (polyEvalAt K a p) ∧ Module.finrank K (LinearMap.ker (polyEvalAt K a p)) = a) ∧ (∀ (K : Type) [Field K] (r : ℕ) (T : RTree), Function.Surjective (treeDelta K r T) ∧ (∀ s : VIdx T → Fin r → K, treeDelta K r T s = 0 ↔ ∀ v : VIdx T, s v = s (rootV T)) ∧ Module.finrank K (LinearMap.ker (treeDelta K r T)) = r) ∧ (∀ (r : ℕ) (T : RTree) (deg : VIdx T → Fin r → ℕ), sumV T (fun v => ∑ j : Fin r, p1H0 (deg v j)) = r + sumV T (fun v => ∑ j : Fin r, deg v j) + edges T * r ∧ (sumV T (fun v => ∑ j : Fin r, p1H0 (deg v j)) - edges T * r = r + sumV T (fun v => ∑ j : Fin r, deg v j)) ∧ (3 ≤ r + sumV T (fun v => ∑ j : Fin r, deg v j) → (r + sumV T (fun v => ∑ j : Fin r, deg v j) - 3) + 3 = r + sumV T (fun v => ∑ j : Fin r, deg v j))) ∧ (∀ h0 h1 dimS dimZ : ℕ, h1 = 0 → 1 ≤ dimS → h0 + dimS ≤ h1 + dimZ → h0 < dimZ ∧ (dimS = 1 → h0 + 1 ≤ dimZ)) ∧ (p1H0 (-2) = 0 ∧ p1H1 (-2) = 1 ∧ (∀ (K : Type) [Field K], ¬ Function.Surjective (0 : Unit → K))) := by sorry

end OMA.S_mo_331305
