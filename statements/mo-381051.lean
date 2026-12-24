import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Tauto

/-!
# A geometric intermediate structure by deleting cubical dual cells
Source: https://mathoverflow.net/questions/381051/structures-between-pl-and-smooth
Credit: @Cameron-Lyons

On a cubulated PL manifold retain a stable real vector bundle
reduction of the tangent PL microbundle away from the dual cells of
codimension at least nine. In a cube this removes precisely the locus
where nine or more coordinates are at their midpoints. Use the same
rule in parameter cubes, counting space and parameter coordinates
together. In particular concordance may have singularities of total
codimension nine. Smooth structures supply such data by restriction.

We verify the geometry of this rule for the reduction fibration,
using standard smoothing theory only for its identification and the
known low groups of PL/O. The proof header gives the bridge to bundles.
A partial lift of an ordinary base cube is a lift continuous on the
retained set. Values elsewhere carry no information. The box test
below includes all cubical horns up to reflections and permutations.
It makes the map to the PL base a Kan fibration. Filling the entire
boundary in dimensions at least nine and comparing concordance of
based cubes gives the asserted K(ℤ/28,7) fiber.
-/

namespace OMA.S_mo_381051

open Filter Function Set Metric Topology
open scoped Classical unitInterval Topology Topology.Homotopy

noncomputable section

abbrev Q (n : ℕ) := Fin n → I
abbrev Prism (n : ℕ) := I × Q n

def centers {n} (x : Q n) := {i | (x i : ℝ) = 1 / 2}
def kept (n : ℕ) := {x : Q n | (centers x).ncard ≤ 8}

/-- The retained subset in dimension n+1, with the first coordinate
distinguished. -/
def good (n : ℕ) : Set (Prism n) :=
  {u | u.2 ∈ kept n ∧ ((u.1 : ℝ) = 1 / 2 → (centers u.2).ncard < 8)}

def walls (n : ℕ) (full : Bool) : Set (Prism n) :=
  {u | u ∈ good n ∧ (u.1 = 0 ∨ u.2 ∈ Cube.boundary (Fin n) ∨ (full = true ∧ u.1 = 1))}

variable {E B F : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]

/-- Usual Hurewicz homotopy lifting, with no stationarity condition. -/
def lifting (p : E → B) : Prop :=
  Continuous p ∧ ∀ (X : Type) [TopologicalSpace X] (H : X × I → B) (g : X → E),
    Continuous H → Continuous g → (∀ x, p (g x) = H (x,0)) →
      ∃ G : X × I → E, Continuous G ∧ (∀ x, G (x,0) = g x) ∧ ∀ z, p (G z) = H z

def fills (p : E → B) (n : ℕ) (full : Bool) : Prop :=
  ∀ (b : Prism n → B) (u : Prism n → E), Continuous b →
    ContinuousOn u (walls n full) → EqOn (p ∘ u) b (walls n full) →
    ∃ v : Prism n → E, ContinuousOn v (good n) ∧ EqOn (p ∘ v) b (good n) ∧
      EqOn v u (walls n full)

def based (x : F) (n : ℕ) (u : Q n → F) : Prop :=
  ContinuousOn u (kept n) ∧ ∀ y ∈ kept n, y ∈ Cube.boundary (Fin n) → u y = x

def concordant (x : F) (n : ℕ) (u v : Q n → F) : Prop :=
  ∃ H : Prism n → F, ContinuousOn H (good n) ∧
    (∀ y ∈ kept n, H (0,y) = u y ∧ H (1,y) = v y) ∧
    ∀ z ∈ good n, z.2 ∈ Cube.boundary (Fin n) → H z = x

abbrev Theta := Multiplicative (ZMod 28)

/-- Based homotopy groups of the cubical fiber. In degree seven all
cubes are ordinary, with composition by the usual concatenation. -/
def typeK (x : F) : Prop :=
  (∀ n, n ≠ 7 → ∀ u v, based x n u → based x n v → concordant x n u v) ∧
  (∀ u, based x 7 u → ∃ a : GenLoop (Fin 7) F x, u = a) ∧
  ∃ label : GenLoop (Fin 7) F x → Theta, Surjective label ∧
    (∀ a b, label (GenLoop.transAt 0 a b) = label a * label b) ∧
      ∀ a b : GenLoop (Fin 7) F x, concordant x 7 a b ↔ label a = label b

theorem main :
    (∀ (n : ℕ) (full : Bool), (full = true → 8 ≤ n) →
      ∃ r : Prism n → Prism n, ContinuousOn r (good n) ∧
        MapsTo r (good n) (walls n full) ∧ EqOn r id (walls n full)) ∧
    (∀ (T S : Type) [TopologicalSpace T] [TopologicalSpace S] (p : T → S),
      lifting p → ∀ n, fills p n false ∧ (8 ≤ n → fills p n true)) ∧
    ∀ (Y : Type) [TopologicalSpace Y] (y : Y),
      (∀ n, n < 7 → Subsingleton (π_ n Y y)) →
      (π_ 7 Y y ≃* Theta) → typeK y := by
  sorry

end

end OMA.S_mo_381051
