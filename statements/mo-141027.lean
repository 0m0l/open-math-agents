import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Set.Card

/-!
# A collision of branch values lowers Temkin's total conductor

Source: https://mathoverflow.net/questions/141027
Definition of the conductor: https://arxiv.org/abs/0904.1592 (Sections 3.2.2 and 3.2.5).

Use the finite family of degree-three maps of projective lines over C given by
[X:Z] ↦ [X³ − 3aXZ² : Z³]. Target points are represented by Option C, where none is
infinity. In the finite target chart, the relative monogenic equation is
T³ − 3aT − y; in the infinity chart it is T³ + 3avT² − v, where v = 1/y.
The corresponding fibre polynomials are obtained by setting y to the target
value or v to zero. Both charts contain every source point above the specified
target point.

For a monic hypersurface equation g the cotangent complex is the two free
rank-one modules with differential ∂g/∂T, so its first dual cohomology with
coefficients in B is B/(∂g/∂T). Its annihilator (the Gabber–Ramero ideal)
is (∂g/∂T), which annihilates the analogous cokernel for every coefficient module.
At a source point above the target point, the orders of the target uniformizer
and of ∂g/∂T are computed by the multiplicities of the fibre polynomial and its
derivative. For the infinity chart, v=T³/(1−3aT²), and the derivative of the
relative equation is 3T²+6avT; these have orders 3 and 2 at the unique source
point T=0. Thus the order inequality in conductorBound is exactly containment
of the pullback of the uniformizer's r-th power in the Gabber–Ramero ideal,
checked at every point of the fibre.

The first conjunct verifies that the local conductors are at most one, so
their sum equals the cardinality of the set on which the bound zero fails.
The remaining conjuncts compute that sum and show that its sublevel at two
contains no Zariski basic open neighbourhood of zero.
-/

open Polynomial

namespace OMA.S_mo_141027

noncomputable def fibre (a : ℂ) : Option ℂ → ℂ[X]
  | some b => X ^ 3 - C (3 * a) * X - C b
  | none => X ^ 3

def conductorBound (a : ℂ) (b : Option ℂ) (r : ℕ) : Prop :=
  ∀ x : ℂ, (fibre a b).IsRoot x →
    (fibre a b).derivative.rootMultiplicity x ≤ r * (fibre a b).rootMultiplicity x

noncomputable def conductorTotal (a : ℂ) : ℕ∞ :=
  {b : Option ℂ | ¬ conductorBound a b 0}.encard

theorem main :
    (∀ a b, conductorBound a b 1) ∧
    conductorTotal 0 = 2 ∧
    (∀ a ≠ 0, conductorTotal a = 3) ∧
    (∀ p : ℂ[X], p.eval 0 ≠ 0 → ∃ a, p.eval a ≠ 0 ∧ 2 < conductorTotal a) := by
  sorry

end OMA.S_mo_141027
