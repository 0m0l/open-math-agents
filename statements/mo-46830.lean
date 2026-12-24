import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Real.Basic

/-!
An algebraic version of Hodge theory. Use C 0 = 0, C (i+1) the
compatible smooth i-forms, d the simplexwise exterior derivative,
and b e.g. the sum of the simplex inner products over nondegenerate
simplices. We change the inner products, in general nonlocally.
The construction works for any real cochain complex, even without
finite dimensionality or completeness. No pointwise star is asserted.
-/

namespace OMA.S_mo_46830

structure MetricForm (E : Type) [AddCommGroup E] [Module ℝ E] where
  pair : E → E → ℝ
  sym : ∀ x y, pair x y = pair y x
  add : ∀ x y z, pair (x+y) z = pair x z + pair y z
  scale : ∀ (r : ℝ) x y, pair (r • x) y = r * pair x y
  nn : ∀ x, 0 ≤ pair x x
  definite : ∀ x, pair x x = 0 → x = 0

theorem main : ∀ (C : ℕ → Type) [∀ i, AddCommGroup (C i)] [∀ i, Module ℝ (C i)]
    (d : ∀ i, C i →ₗ[ℝ] C (i+1)),
    (∀ i x, d (i+1) (d i x) = 0) → (∀ i, MetricForm (C i)) →
    ∃ (δ : ∀ i, C (i+1) →ₗ[ℝ] C i) (g : ∀ i, MetricForm (C (i+1))),
    (∀ i x, δ i (δ (i+1) x) = 0) ∧
    (∀ i x y, (g (i+1)).pair (d (i+1) x) y = (g i).pair x (δ (i+1) y)) ∧
    ∀ i, let Δ := fun x => d i (δ i x) + δ (i+1) (d (i+1) x)
         (∀ x, Δ x = 0 ↔ d (i+1) x = 0 ∧ δ i x = 0) ∧
         (∀ x, d (i+1) x = 0 → ∃! h, Δ h = 0 ∧ ∃ y, x - h = d i y) := by
  sorry

end OMA.S_mo_46830
