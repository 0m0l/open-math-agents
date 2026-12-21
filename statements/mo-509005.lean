import Mathlib.Logic.Equiv.Defs

/-!
# Classifying Regular Polyhedra Starting from a Bad Definition
Source: https://mathoverflow.net/questions/509005/classifying-regular-polyhedra-starting-from-a-bad-definition
Formalization of MathOverflow #509005:
1. A convex polyhedron whose faces are congruent regular `p`-gons (`p ≥ 3`) and whose vertices
   all have degree `q ≥ 3` must have Schläfli symbol `(p, q) ∈ {(3,3),(3,4),(3,5),(4,3),(5,3)}`,
   with `(3,5)` forcing `(V, E, F) = (12, 30, 20)`.
2. By Cauchy's sign-change counting theorem on the planar subgraph of edges whose dihedral angle
   differs from the regular reference angle `θ₀` (using Euler's formula, face degree `≥ 3`,
   handshaking, vertex-face corner duality, and Cauchy's spherical polygon lemma giving `≥ 4`
   sign changes at every active vertex), every edge must have dihedral angle `θ₀`.
   In particular, a convex polyhedron with 5 congruent equilateral triangles at each vertex
   has all 30 dihedral angles equal to the regular icosahedron dihedral angle `θ₀`.
-/

namespace OMA.S_mo_509005

/-- Sign of the dihedral angle difference `θ(e) - θ₀` at an edge. -/
inductive Sign where
  | neg
  | zero
  | pos
  deriving DecidableEq

/-- Remove `Sign.zero` entries from a cyclic list of edge signs. -/
def stripZeros : List Sign → List Sign
  | [] => []
  | .zero :: xs => stripZeros xs
  | x :: xs => x :: stripZeros xs

/-- Count adjacent sign changes along a linear list. -/
def linChanges : List Sign → Nat
  | [] => 0
  | [_] => 0
  | x :: y :: xs => (if x = y then 0 else 1) + linChanges (y :: xs)

/-- Number of sign changes around a cyclic list of edge signs (after dropping zeros). -/
def cyclicChanges (L : List Sign) : Nat :=
  match stripZeros L with
  | [] => 0
  | x :: xs =>
    linChanges (x :: xs) + if x = (x :: xs).getLast (List.cons_ne_nil x xs) then 0 else 1

/-- Sum of a `Nat`-valued function on `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => f i.succ)

/-- The five Platonic Schläfli symbols `(p, q)`. -/
def IsPlatonicSchlafli (p q : Nat) : Prop :=
  (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 3 ∧ q = 5) ∨ (p = 4 ∧ q = 3) ∨ (p = 5 ∧ q = 3)

/-- Active-edge planar subgraph obtained by comparing dihedral angles `θ` against a regular
reference angle `θ₀`, together with its combinatorial and Cauchy-Arm properties. -/
structure CauchyPolyhedronModel (E Angle : Type) where
  θ : E → Angle
  θ₀ : Angle
  edgeSign : E → Sign
  zero_iff_eq : ∀ e : E, edgeSign e = .zero ↔ θ e = θ₀
  nv : Nat
  ne : Nat
  nf : Nat
  vSigns : Fin nv → List Sign
  fSigns : Fin nf → List Sign
  nonzero_implies_active : (∃ e : E, edgeSign e ≠ .zero) → 1 ≤ nv
  euler_active : 1 ≤ nv → ne + 2 ≤ nv + nf
  face_deg_ge_three : ∀ f : Fin nf, 3 ≤ (fSigns f).length
  handshaking : sumFin nf (fun f => (fSigns f).length) = 2 * ne
  corner_duality :
    sumFin nv (fun v => cyclicChanges (vSigns v)) =
      sumFin nf (fun f => cyclicChanges (fSigns f))
  cauchy_arm_lemma : ∀ v : Fin nv, 4 ≤ cyclicChanges (vSigns v)

theorem main :
    (∀ p q V E F : Nat,
      3 ≤ p → 3 ≤ q → 1 ≤ E → V + F = E + 2 → p * F = 2 * E → q * V = 2 * E →
        IsPlatonicSchlafli p q ∧ (p = 3 → q = 5 → V = 12 ∧ E = 30 ∧ F = 20)) ∧
    (∀ L : List Sign, L.length ≤ 3 → cyclicChanges L ≤ 2) ∧
    (∀ L : List Sign, 3 ≤ L.length → cyclicChanges L ≤ 2 * (L.length - 2)) ∧
    (∀ (E Angle : Type) (M : CauchyPolyhedronModel E Angle),
      M.nv = 0 ∧ (∀ e : E, M.θ e = M.θ₀) ∧ (∀ e₁ e₂ : E, M.θ e₁ = M.θ e₂)) := by
  sorry

end OMA.S_mo_509005
