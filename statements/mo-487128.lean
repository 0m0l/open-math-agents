import Mathlib

/-!
MathOverflow 487128, question (2), asks whether a prescribed chain contraction
admits a local fine inner product making its maps adjoint, given an orthogonal
coarse simplex basis. The post explicitly allows a closed manifold and only
requires adjointness in degrees 0 and 1 for that version.

Here the closed manifold is a circle. Its coarse triangulation has three
vertices and its fine triangulation subdivides the edge from coarse vertex 0
to coarse vertex 1 into three edges. Every edge is oriented toward its
successor. The standard coarse inner products have identity Gram matrices.
The degree-zero locality condition is the vanishing of the Gram entry for
vertices with disjoint open stars, equivalently vertices on no common edge.

https://mathoverflow.net/questions/487128/on-simplicial-chain-contractions-compatible-with-local-inner-products
-/

namespace OMA.S_mo_487128

def coarseNext (v : Fin 3) : Fin 3 := v + 1

def fineNext (v : Fin 5) : Fin 5 := v + 1

def oldVertex (v : Fin 3) : Fin 5 :=
  match v.val with
  | 0 => 0
  | 1 => 3
  | _ => 4

def edgePath (e : Fin 3) : List (Fin 5) :=
  match e.val with
  | 0 => [0, 1, 2]
  | 1 => [3]
  | _ => [4]

/-- Boundary of each oriented edge, in the vertex basis. -/
def boundary {n : ℕ} (next : Fin n → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun v e => (if v = next e then 1 else 0) - (if v = e then 1 else 0)

def i0 : Matrix (Fin 5) (Fin 3) ℝ := fun v w => if v = oldVertex w then 1 else 0

def i1 : Matrix (Fin 5) (Fin 3) ℝ := fun e f => if e ∈ edgePath f then 1 else 0

def collapse (v : Fin 5) : Fin 3 :=
  match v.val with
  | 3 => 1
  | 4 => 2
  | _ => 0

def p0 : Matrix (Fin 3) (Fin 5) ℝ := fun w v => if w = collapse v then 1 else 0

def p1 : Matrix (Fin 3) (Fin 5) ℝ := fun f e => if e.val = f.val + 2 then 1 else 0

def homotopy : Matrix (Fin 5) (Fin 5) ℝ :=
  fun e v => if e.val < v.val ∧ v.val ≤ 2 then 1 else 0

def shareOpenStar (v w : Fin 5) : Prop :=
  ∃ e : Fin 5, (v = e ∨ v = fineNext e) ∧ (w = e ∨ w = fineNext e)

def LocalZeroGram (Q : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  ∀ v w, ¬ shareOpenStar v w → Q v w = 0

/-- The prescribed maps give a chain contraction, yet even its degree-zero
adjointness equation is impossible for a local fine Gram matrix. -/
theorem main :
    boundary coarseNext * p1 = p0 * boundary fineNext ∧
    boundary fineNext * i1 = i0 * boundary coarseNext ∧
    p0 * i0 = 1 ∧ p1 * i1 = 1 ∧
    boundary fineNext * homotopy = 1 - i0 * p0 ∧
    homotopy * boundary fineNext = 1 - i1 * p1 ∧
    ¬ ∃ Q, LocalZeroGram Q ∧ i0.transpose * Q = p0 := by
  sorry

end OMA.S_mo_487128
