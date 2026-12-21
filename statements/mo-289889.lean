import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
MO 289889, first question. Work in an integral basis of the central
torus (period lattice ℤⁿ). The extremal field has coordinates x determined
by the Futaki–Mabuchi system Gx = F, with G the nondegenerate pairing
and F the Futaki functional. The nontrivial closed one-parameter
subgroups of a torus are the circles: equivalently the generator is
nonzero and has a positive period.

This gives a test directly on the two class-dependent inputs G and F:
F must lie on a positive ray through Gm for a nonzero lattice vector m.
Equivalently the coefficients of x must have rational ratios. Both tests
exclude the zero field. We give the ray criterion and construct a common
period from arbitrary individual integer denominators.
-/

namespace OMA.S_mo_289889

def circle {n : ℕ} (x : Fin n → ℝ) : Prop :=
  x ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧ ∀ i, ∃ a : ℤ, t * x i = a

theorem main : ∀ (n : ℕ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (F x : Fin n → ℝ), Function.Injective G →
    (∀ (t : ℝ) (u : Fin n → ℝ), G (fun i => t * u i) = fun i => t * G u i) →
    G x = F →
    (circle x ↔ ∃ (m : Fin n → ℤ) (s : ℝ), m ≠ 0 ∧ 0 < s ∧
        F = fun i => s * G (fun j => (m j : ℝ)) i) ∧
    (circle x ↔ x ≠ 0 ∧ ∃ s : ℝ, 0 < s ∧ ∀ i,
       ∃ (a : ℤ) (b : ℕ), 0 < b ∧ (b : ℝ) * x i = s * a) := by
  sorry

end OMA.S_mo_289889
