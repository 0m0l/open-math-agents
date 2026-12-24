import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Divisible
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Point counts on a DM stack and on its coarse space
Source: https://mathoverflow.net/questions/194775/groupoid-cardinality-of-dm-stack-and-point-counting-on-coarse-moduli-spaces
Credit: @Cameron-Lyons

We answer fibrewise, over a rational point of the coarse space.
The geometric fibre is a single isomorphism class. If geometric
automorphism groups are finite, each fibre has mass one. Thus the
counts agree, even for an algebraic space and without requiring
the inertia morphism to be finite. This applies, in particular,
with quasi-compact diagonal.

With the Stacks Project convention (Tags 026N and 06FR), finite
type does not require quasi-separatedness. In this generality even
one coarse point can have ANY nonnegative rational mass, with
finitely many rational isomorphism classes and finite rational
automorphism groups. The examples are classifying stacks of
discrete étale groups, and for zero a quotient of the quadratic
extension by the infinite cyclic group acting through parity.

We use the Frobenius description of the groupoid in a geometric
class. Choose an object x and an isomorphism f : F x → x, both
defined over a degree m extension splitting the geometric group A.
Such an extension exists in the finite case and in our examples.
Conjugating Frobenius by f gives σ. The m-fold composite of f
with its translates is z, a possible obstruction to descent.
In particular we do NOT assume that a rational form already exists.

Every identification is a f for a in A. Its m-fold composite is
a σ(a) ... σ^(m−1)(a) z. Finite Galois descent works exactly when
some power of this element is 1, since we may enlarge the extension
by any multiple. Arrows between two descents are the geometric
isomorphisms compatible with the two identifications. This presents
the full rational fibre, including all twists and their stabilizers.
-/

namespace OMA.S_mo_194775

open Function Finset
open scoped Classical BigOperators

noncomputable section

/-- Coordinates of a single Frobenius-stable geometric class. -/
structure Descent (A : Type*) [Group A] where
  m : ℕ
  pos : 0 < m
  σ : A ≃* A
  z : A
  fixes : σ z = z
  period : ∀ g, σ^[m] g = z * g * z⁻¹

variable {A : Type*} [Group A] (D : Descent A)

def descends (a : A) : Prop :=
  IsOfFinOrder (((fun y => a * D.σ y)^[D.m]) 1 * D.z)

/-- Geometric arrows defined over the base with the indicated descents. -/
def Arrows (a b : A) := {g : A // g * a = b * D.σ g}

/-- Exactly one representative of each rational isomorphism class. -/
structure Forms (I : Type*) where
  rep : I → A
  valid : ∀ i, descends D (rep i)
  covers : ∀ a, descends D a → ∃ i, Nonempty (Arrows D (rep i) a)
  unique : ∀ i j, Nonempty (Arrows D (rep i) (rep j)) → i = j

def mass {I : Type*} [Fintype I] (R : Forms D I) : ℚ :=
  ∑ i, (Nat.card (Arrows D (R.rep i) (R.rep i)) : ℚ)⁻¹

theorem main :
    (∀ {A : Type*} [Group A] [Finite A] (D : Descent A),
      (∃ n : ℕ, Nonempty (Forms D (Fin n))) ∧
      ∀ {I : Type*} [Fintype I] (R : Forms D I), mass D R = 1) ∧
    (∀ a b : ℕ, 0 < b → ∃ (G : Type) (_ : CommGroup G) (D : Descent G)
      (R : Forms D (Fin a)), (a ≠ b → Infinite G) ∧
      (∀ i, Nat.card (Arrows D (R.rep i) (R.rep i)) = b) ∧ mass D R = (a : ℚ) / b) := by
  sorry

end

end OMA.S_mo_194775
