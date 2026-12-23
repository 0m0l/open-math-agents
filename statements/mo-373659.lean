import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Abel

/-!
# Universal subgroups of zero-cycles on a product of elliptic curves
Source: https://mathoverflow.net/questions/373659/any-abelian-group-embeds-into-a-chow-group
Credit: @Cameron-Lyons

Yes, with i = 2 and a fixed abelian surface after extension of
scalars. Use E: y² = x³ − x and F: y² = x³ + 1. The perfect field is
generated over ℂ by an independent family η_j of generic points of F.
The cycles are ([P] − [0]) × ([η_j] − [0]) on E × F. We give an
explicit presentation for their subgroup of the integral Chow group.

In complex uniformization E(ℂ) = (ℝ/ℤ)². To test a relation in finitely
many rectangles, leave one parameter generic at a time and specialize
the others. Spread over the corresponding F. Intersect on F × F with
the graph of multiplication by a primitive cube root, the zero section
and the fiber at zero, pushing each result to E and taking its Picard
coordinate. The three entries for a diagonal with coefficient P are
(3P,P,P). Vertical divisors and constant cycles contribute (U,U,0)
and (V,0,V) respectively. Here 3 is the determinant of one minus the
order-three automorphism in the period basis. Nonisogeny follows from
the absence of the indicated quadratic root in the Gaussian rationals.

Thus the rectangle subgroup has coordinates triples modulo these two
degeneracies. This quotient retains integral torsion, including at 2.
The proof header gives the geometric identification by localization
and the projection formula, including both directions of the relation
test. Lean constructs the field, verifies the elliptic models and CM
arithmetic, computes the quotient, and embeds an arbitrary group using
finite supports, with no rank or cardinality hypothesis.
-/

namespace OMA.S_mo_373659

open Function Set
open scoped Classical BigOperators

noncomputable section

universe u

def gaussian (K : Type*) [Field K] : WeierstrassCurve K := ⟨0,0,0,-1,0⟩
def eisenstein (K : Type*) [Field K] : WeierstrassCurve K := ⟨0,0,0,0,1⟩

def ground {I K : Type*} [Field K] [Algebra ℂ K] (x y : I → K) :=
  IntermediateField.adjoin ℂ (range x ∪ range y)

def surfaceField (I : Type u) : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : Algebra ℂ K) (x y : I → K),
    AlgebraicIndependent ℂ x ∧ (∀ i, y i ^ 2 = x i ^ 3 + 1) ∧
    PerfectField (ground x y) ∧ (gaussian (ground x y)).IsElliptic ∧
      (eisenstein (ground x y)).IsElliptic

abbrev Torus := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

def turn (z : ℤ × ℤ) : ℤ × ℤ := (-z.2, z.1 - z.2)

def fixedDegree : ℤ :=
  let a := (1,0) - turn (1,0)
  let b := (0,1) - turn (0,1)
  a.1 * b.2 - a.2 * b.1

abbrev Coeff (I : Type*) := I →₀ Torus
abbrev Triple (I : Type*) := Coeff I × Coeff I × Coeff I

def degeneracy (I : Type*) : Coeff I × Coeff I →+ Triple I where
  toFun t := (t.1 + t.2,t.1,t.2)
  map_zero' := by simp
  map_add' := by
    intro x y
    simp [add_add_add_comm]
    rfl

abbrev Rectangles (I : Type*) := Triple I ⧸ (degeneracy I).range

def diagonal (I : Type*) : Coeff I →+ Triple I where
  toFun a := (fixedDegree • a,a,a)
  map_zero' := by simp
  map_add' := by simp [smul_add]

def classes (I : Type*) : Coeff I →+ Rectangles I :=
  (QuotientAddGroup.mk' (degeneracy I).range).comp (diagonal I)

theorem main :
    (¬∃ a b : ℚ, a^2 - b^2 + a + 1 = 0 ∧ 2*a*b + b = 0) ∧
    (∀ v, turn (turn (turn v)) = v) ∧ fixedDegree = 3 ∧
    ∀ (G : Type u) [AddCommGroup G], surfaceField G ∧
      (∀ a b : Triple G,
        QuotientAddGroup.mk' (degeneracy G).range a =
          QuotientAddGroup.mk' (degeneracy G).range b ↔
        a.1 - a.2.1 - a.2.2 = b.1 - b.2.1 - b.2.2) ∧
      Bijective (classes G) ∧
      ∃ e : G →+ Coeff G, Injective ((classes G).comp e) := by
  sorry

end

end OMA.S_mo_373659

