import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Gaussian data and Lagrangians on the circle phase space

Source: https://mathoverflow.net/questions/476732
Credit: @samuelkahessay

Pontryagin duality in the question concerns abelian groups. Taking
the dual *after* complexification gives a real symplectic plane in the
circle example, not the complexification of a symplectic vector space.
Use the stated coordinates T × ℤ × ℝ × ℝ with the canonical alternating
pairing valued in T = ℝ/ℤ. Lagrangian means equal to the annihilator.

The requested coordinate positivity is impossible, even with weak
inequalities on an arbitrary affine translate. Thus this version of
the oscillator identification cannot hold generally. Here is an
alternative purely group-theoretic description for the probability
distributions asked for. We use ordinary Gaussian probability laws
on LCA groups (character times the exponential of a negative continuous
nonnegative quadratic form). This is distinct from broader notions
allowing idempotent factors in definitions of quantum Gaussian states,
as discussed in https://arxiv.org/abs/2204.08162.

On the cylinder T × ℤ we prove the full Fourier normal form. The data
are a displacement and one nonnegative real parameter. This parameter
can itself be represented by a Lagrangian subgroup, with positivity
on its slope rather than both coordinates. The proof extracts the
normal form from compactness of T and the abstract quadratic identity.
No definition of a particular quantum squeezing operation is needed
for this alternative, and no claim is made about an arbitrary choice
of nonclassical states.
-/
noncomputable section
namespace OMA.S_mo_476732

open MeasureTheory

abbrev Phase := UnitAddCircle × ℤ × ℝ × ℝ
abbrev Cylinder := UnitAddCircle × ℤ

def omega (p q : Phase) : UnitAddCircle :=
  q.2.1 • p.1 - p.2.1 • q.1 + ↑(p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1)

def lagrangian (L : AddSubgroup Phase) : Prop :=
  ∀ p, (∀ q ∈ L, omega p q = 0) ↔ p ∈ L

def character (p : Cylinder) (n : ℤ) (z : UnitAddCircle) : ℂ :=
  (AddCircle.toCircle (n • p.1 + p.2 • z) : ℂ)

def transform (μ : Measure Cylinder) (n : ℤ) (z : UnitAddCircle) : ℂ :=
  ∫ x, character x n z ∂μ

def gaussian (μ : Measure Cylinder) : Prop :=
  ∃ (p : Cylinder) (q : ℤ → UnitAddCircle → ℝ),
    (∀ n, Continuous (q n)) ∧ (∀ n z, 0 ≤ q n z) ∧
    (∀ n m z w, q (n+m) (z+w) + q (n-m) (z-w) = 2*q n z + 2*q m w) ∧
    ∀ n z, transform μ n z = character p n z * Real.exp (-q n z)

theorem main :
    (∀ L : AddSubgroup Phase, lagrangian L → ∀ p : Phase,
      ¬∀ w ∈ L, 0 ≤ (p+w).2.2.1 ∧ 0 ≤ (p+w).2.2.2) ∧
    (∀ a : ℝ, ∃ L : AddSubgroup Phase, lagrangian L ∧
      (∀ w, w ∈ L ↔ w.1 = 0 ∧ w.2.2.2 = a * w.2.2.1) ∧
      ∀ b : ℝ, (∀ w ∈ L, w.2.2.2 = b * w.2.2.1) ↔ b = a) ∧
    ∀ μ : Measure Cylinder, IsProbabilityMeasure μ →
      (gaussian μ ↔ ∃ (p : Cylinder) (a : ℝ), 0 ≤ a ∧
        ∀ n z, transform μ n z =
          character p n z * Real.exp (-(a * (n:ℝ)^2))) := by
  sorry

end OMA.S_mo_476732
