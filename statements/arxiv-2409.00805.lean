import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

namespace OMA.S_arxiv_2409_00805

/-- The preimage of the scalar orthogonal matrices in the torus presentation of
Proposition 10.1. The first coordinate is the common ratio a_i / b_i, and the
second is the product of the a_i. The normalization gives t² = s^r. -/
def SpinCenter (r : ℕ) : Subgroup (ℂˣ × ℂˣ) where
  carrier := {z | z.1 ^ 2 = 1 ∧ z.2 ^ 2 = z.1 ^ r}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change (x.1 * y.1) ^ 2 = 1 ∧ (x.2 * y.2) ^ 2 = (x.1 * y.1) ^ r
    exact ⟨by rw [mul_pow, hx.1, hy.1, mul_one], by rw [mul_pow, hx.2, hy.2, mul_pow]⟩
  inv_mem' {x} hx := by
    change x.1⁻¹ ^ 2 = 1 ∧ x.2⁻¹ ^ 2 = x.1⁻¹ ^ r
    exact ⟨by rw [inv_pow, hx.1, inv_one], by rw [inv_pow, hx.2, inv_pow]⟩

/-- Kakuhama, Proposition 10.1 in torus coordinates. Swapping one hyperbolic pair
fixes the kernel of the covering and is nontrivial on the preimage of the scalars. -/
theorem main : ∀ r : ℕ, 0 < r →
    ∃ θ : SpinCenter r ≃* SpinCenter r,
      (∀ z : SpinCenter r, (θ z).val = (z.val.1, z.val.2 * z.val.1⁻¹)) ∧
      (∀ z : SpinCenter r, z.val.1 = 1 → θ z = z) ∧
      ∃ z : SpinCenter r, z.val.1 = -1 ∧ θ z ≠ z := by sorry

end OMA.S_arxiv_2409_00805
