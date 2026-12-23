import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Product
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Realizing finite simple groups as fundamental groups with torsion c₁
Source: https://mathoverflow.net/questions/340066/a-calabi-yau-manifold-with-finite-simple-fundamental-group
Credit: @Cameron-Lyons

Use the convention in the question (compact Kähler, c₁ torsion).
We give a construction for every finite group, in particular A₅.
The examples are finite free holomorphic quotients of products of
smooth complete intersections. No irreducible holonomy is required.

Here are the geometric coordinates and the standard bridges.
* For m ≥ 2 intersect r = rows m hypersurfaces of degree m in
  projective space on mr coordinates. Use all prefixes of a Vandermonde
  matrix applied to the coordinate powers. The Jacobian minors below
  are the ordinary homogeneous partial derivatives.
* Every prefix is smooth of the expected dimension by that criterion,
  the final dimension is at least two, and the total degree is mr.
  By adjunction its canonical bundle is trivial. By the Lefschetz
  hyperplane theorem each such complete intersection is simply
  connected. We isolate exactly this last classical input to the
  fundamental group calculation. The construction, nonemptiness,
  smoothness tests, dimension, degrees and quotient covering are
  unconditional.
* Topologically we model projective points by z z* with sup norm of
  z equal to one. This forgets exactly the phase, and compactness and
  Hausdorffness identify this with projective space on the locus.
  The rotation comes from a diagonal projective linear transformation.
* For every nonidentity g use functions f on the group with
  f(xg) = rotation(f(x)). Choosing one representative for each left
  coset of ⟨g⟩ identifies this with a product of the above projective
  loci. The other coordinates are graphs of powers of the rotation,
  so this identification is biholomorphic. Left translation just
  permutes coordinates in the ambient product.
* The quotient thus inherits a Kähler form by averaging and descent.
  Its canonical bundle pulls back to the trivial bundle, so its order
  divides the degree of the finite covering by the norm map.
-/

namespace OMA.S_mo_340066

open Set Function Matrix
open scoped Classical ComplexConjugate BigOperators Matrix Topology

noncomputable section

def rows (m : ℕ) : ℕ := if m = 2 then 4 else if m = 3 then 2 else 1
abbrev Index (m : ℕ) := Fin m × Fin (rows m)
abbrev Coord (m : ℕ) := Index m → ℂ
abbrev ArrayC (m : ℕ) := Index m → Index m → ℂ

variable {m : ℕ}

def node (i : Index m) : ℂ := ((Fintype.equivFin (Index m) i).val : ℂ)

def equations (k : ℕ) (z : Coord m) : Prop :=
  ∀ a : Fin k, ∑ i, node i ^ a.val * z i ^ m = 0

def minor (k : ℕ) (z : Coord m) (s : Fin k ↪ Index m) : Matrix (Fin k) (Fin k) ℂ :=
  .of fun a b => node (s b) ^ a.val * ((m : ℂ) * z (s b) ^ (m-1))

def rankOne (z : Coord m) : ArrayC m := fun i j => z i * conj (z j)

def locus (m : ℕ) : Set (ArrayC m) :=
  {p | ∃ z : Coord m, ‖z‖ = 1 ∧ equations (rows m) z ∧ p = rankOne z}

abbrev Piece (m : ℕ) := ↥(locus m)

def root (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
def weight (i : Index m) := root m ^ i.1.val

def rotate (p : ArrayC m) : ArrayC m := fun i j => weight i * conj (weight j) * p i j

variable (G : Type) [Group G]
abbrev Letter := {g : G // g ≠ 1}
abbrev Grid := (g : Letter G) → G → Piece (orderOf g.val)
abbrev Pieces := (g : Letter G) → (G ⧸ Subgroup.zpowers g.val) → Piece (orderOf g.val)

def totalSet : Set (Grid G) :=
  {f | ∀ g x, (f g (x * g.val)).val = rotate (f g x).val}

abbrev Total := ↥(totalSet G)

instance totalAction : MulAction G (Total G) where
  smul a f := ⟨fun g x => f.val g (a⁻¹ * x),fun g x => by
    simpa only [mul_assoc] using f.property g (a⁻¹ * x)⟩
  one_smul f := Subtype.ext <| funext fun g => funext fun x => by
    change f.val g ((1 : G)⁻¹*x) = f.val g x
    simp
  mul_smul a b f := Subtype.ext <| funext fun g => funext fun x => by
    change f.val g ((a*b)⁻¹*x) = f.val g (b⁻¹*(a⁻¹*x))
    simp [mul_assoc]

abbrev Base := Quotient (MulAction.orbitRel G (Total G))

def projection : Total G → Base G := Quotient.mk _

def construction : Prop :=
  Nonempty (Total G) ∧ CompactSpace (Total G) ∧
  Nonempty (Total G ≃ₜ Pieces G) ∧
  (∀ a : G, ∀ f : Total G, a • f = f → a = 1) ∧
  IsQuotientCoveringMap (projection G) G ∧
  ((∀ m : ℕ, 2 ≤ m → SimplyConnectedSpace (Piece m)) →
    ∀ x : Base G, Nonempty (FundamentalGroup (Base G) x ≃* G))

abbrev A5 := alternatingGroup (Fin 5)

theorem main :
    (∀ m : ℕ, 2 ≤ m →
      3 + rows m ≤ Fintype.card (Index m) ∧
      rows m * m = Fintype.card (Index m) ∧
      Nonempty (Piece m) ∧ CompactSpace (Piece m) ∧
      (∀ k, 1 ≤ k → k ≤ rows m → ∀ z : Coord m, z ≠ 0 → equations k z →
        ∃ s : Fin k ↪ Index m, (minor k z s).det ≠ 0) ∧
      (∀ p ∈ locus m, rotate p ∈ locus m ∧ rotate p ≠ p)) ∧
    IsSimpleGroup A5 ∧ ¬ IsCyclic A5 ∧ construction A5 ∧
    (∀ (D : Type) [Group D] [Finite D], construction D) := by
  sorry

end

end OMA.S_mo_340066
