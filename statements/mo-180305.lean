import Mathlib

/-!
# Unitary even Clifford elements acting by rotations lie in Spin
Source: https://mathoverflow.net/questions/180305
Let V be a finite-dimensional real inner product space (of positive dimension), with the
Clifford algebra Cl(V) of the quadratic form x ↦ g(x,x) (so x*x = g(x,x), i.e. xy+yx = 2g(x,y)).
The adjoint on Cl(V) is the reversion (x* = x for vectors).
The asker: if u is an even unitary element of Cl(V) such that conjugation x ↦ u x u⁻¹
preserves V and induces an element of SO(V), why is u in Spin(V)?
The claim: then u is a product of an even number of unit vectors, i.e. u ∈ Spin(V).
-/

namespace OMA.S_mo_180305

open CliffordAlgebra Module

/-- The quadratic form `x ↦ ⟪x, x⟫` of a real inner product space. -/
noncomputable def qf (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    QuadraticForm ℝ V :=
  LinearMap.BilinMap.toQuadraticMap (innerₗ V)

theorem main : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (_ : 0 < finrank ℝ V) (u : CliffordAlgebra (qf V)),
    u ∈ CliffordAlgebra.even (qf V) → reverse u * u = 1 → u * reverse u = 1 →
    (∃ φ : V ≃ₗᵢ[ℝ] V, LinearMap.det φ.toLinearEquiv.toLinearMap = 1 ∧
      ∀ x : V, u * ι (qf V) x * reverse u = ι (qf V) (φ x)) →
    ∃ l : List V, Even l.length ∧ (∀ v ∈ l, ‖v‖ = 1) ∧
      u = (l.map (ι (qf V))).prod := by
  sorry

end OMA.S_mo_180305
