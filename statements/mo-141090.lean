import Mathlib

/-! The condition of maximality in branching rules of SO group representations.
Source: https://mathoverflow.net/questions/141090 -/

namespace OMA.S_mo_141090

/-- The interlacing rule on the ray of weights `(t,0,…,0)`. Coordinates are
zero-indexed; the last coordinate of the even orthogonal weight is signed. -/
def branches (n : ℕ) (m : ℕ → ℤ) (t : ℤ) : Prop :=
  let w : ℕ → ℤ := fun i => if i = 0 then t else 0
  (∀ i : ℕ, i + 1 < n → m i ≥ w i ∧ w i ≥ m (i + 1)) ∧
    m (n - 1) ≥ |w (n - 1)|

/-- In ranks at least two, the one-row constituents form an interval if the
ambient weight has no rows after the second, and otherwise are absent.
In that interval `m₂ = s` picks out the *least* rank, not the greatest.
In rank one the signed weights instead range from `-m₁` to `m₁`. -/
theorem main :
    (∀ (n : ℕ) (m : ℕ → ℤ), 2 ≤ n →
      (∀ i < n, 0 ≤ m i) → (∀ i, i + 1 < n → m (i + 1) ≤ m i) →
      (∀ s : ℤ, branches n m s ↔
        m 1 ≤ s ∧ s ≤ m 0 ∧ ∀ i, 2 ≤ i → i < n → m i = 0) ∧
      (∀ s : ℤ, branches n m s →
        ((∀ t : ℤ, branches n m t → s ≤ t) ↔ m 1 = s) ∧
        ((∀ t : ℤ, branches n m t → t ≤ s) ↔ m 0 = s))) ∧
    (∀ (m : ℕ → ℤ) (s : ℤ), branches 1 m s ↔ -m 0 ≤ s ∧ s ≤ m 0) := by sorry

end OMA.S_mo_141090
