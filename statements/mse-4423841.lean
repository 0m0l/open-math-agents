import Mathlib

/-!
LeftToSolve mse-4423841
Source: https://math.stackexchange.com/questions/4423841/
Credit: @asieke

Is the maximum number of distinct four-cycles in a finite simple 3-connected plane
quadrangulation on `n` vertices equal to `6` at `n = 8`, `8` at `n = 10`, and `2 n - 13`
for all `n ≥ 11`?

Plane graphs are encoded in the standard combinatorial way: a connected finite simple graph
together with a rotation system (a cyclic order of the darts leaving each vertex) whose
faces, traced by the usual rule, satisfy Euler's formula `V - E + F = 2` of the sphere.
-/

namespace OMA.S_mse_4423841

open SimpleGraph

/-- A rotation system on a simple graph: a permutation of the darts (oriented edges) which
preserves the initial vertex and permutes the darts leaving any given vertex in one cycle. -/
structure RotationSystem {V : Type*} (G : SimpleGraph V) where
  /-- the next dart around the initial vertex -/
  next : Equiv.Perm G.Dart
  fst_next : ∀ d : G.Dart, (next d).fst = d.fst
  sameCycle_next : ∀ d e : G.Dart, d.fst = e.fst → next.SameCycle d e

/-- Reversal of darts, as a permutation. -/
def dartRev {V : Type*} (G : SimpleGraph V) : Equiv.Perm G.Dart where
  toFun := Dart.symm
  invFun := Dart.symm
  left_inv := Dart.symm_symm
  right_inv := Dart.symm_symm

/-- Face tracing: from the dart `u → v` go on with the dart following `v → u` around `v`.
The orbits of this permutation are the (oriented) boundary walks of the faces. -/
def RotationSystem.faceStep {V : Type*} {G : SimpleGraph V} (R : RotationSystem G) :
    Equiv.Perm G.Dart :=
  (dartRev G).trans R.next

/-- The faces of a rotation system: the orbits of the face tracing permutation. -/
def RotationSystem.Face {V : Type*} {G : SimpleGraph V} (R : RotationSystem G) : Type _ :=
  Quotient (Equiv.Perm.SameCycle.setoid R.faceStep)

/-- A rotation system is plane (spherical) if `V - E + F = 2`.  This is only used for
connected finite graphs. -/
def RotationSystem.IsPlane {V : Type*} {G : SimpleGraph V} (R : RotationSystem G) : Prop :=
  (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (Nat.card R.Face : ℤ) = 2

/-- `G` is (the graph of) a plane quadrangulation: it is connected and has a plane embedding
in which every face, including the outer one, has a boundary walk of length exactly four. -/
def IsPlaneQuadrangulation {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∃ R : RotationSystem G,
    R.IsPlane ∧ ∀ d : G.Dart, Function.minimalPeriod R.faceStep d = 4

/-- `k`-(vertex-)connectivity: more than `k` vertices, and deleting fewer than `k` vertices
always leaves a connected graph. -/
def IsVertexConnected {V : Type*} (k : ℕ) (G : SimpleGraph V) : Prop :=
  k < Nat.card V ∧ ∀ S : Finset V, S.card < k → (G.induce {v | v ∉ S}).Connected

/-- The numbers of distinct four-cycles (subgraphs isomorphic to the cycle graph `C₄`)
occurring in 3-connected plane quadrangulations on `n` vertices. -/
def fourCycleCounts (n : ℕ) : Set ℕ :=
  {m | ∃ G : SimpleGraph (Fin n),
    IsPlaneQuadrangulation G ∧ IsVertexConnected 3 G ∧ G.copyCount (cycleGraph 4) = m}

theorem main :
    IsGreatest (fourCycleCounts 8) 6 ∧ IsGreatest (fourCycleCounts 10) 8 ∧
      ∀ n : ℕ, 11 ≤ n → IsGreatest (fourCycleCounts n) (2 * n - 13) := by
  sorry

end OMA.S_mse_4423841
