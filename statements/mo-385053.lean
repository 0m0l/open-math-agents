import Mathlib

/-! # Improved affine root subgroup bounds for ramified SU₃
https://mathoverflow.net/questions/385053 -/
namespace OMA.S_mo_385053

/-- Lower bound for an additive valuation represented on nonzero elements. -/
def AtLeast {L : Type*} [Field L] (v : L → ℝ) (x : L) (r : ℝ) : Prop := x = 0 ∨ r ≤ v x

/-- The two valuation implications, in the more general setting where the
valuation is conjugation invariant and the trace-minus-one supremum exists. -/
theorem main : ∀ {L : Type*} [Field L] (s : L ≃+* L) (v : L → ℝ),
    (∀ x, s (s x) = x) → (∀ x, v (s x) = v x) →
    (∀ x y, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y) →
    ∀ δ : ℝ, IsLUB {r : ℝ | ∃ z : L, z + s z + 1 = 0 ∧ r = v z} δ →
    ∀ c d : L, s c * c + d + s d = 0 →
    (AtLeast v d (-δ) → AtLeast v c (-δ)) ∧
    (AtLeast v d δ → AtLeast v c 0) := by sorry
end OMA.S_mo_385053
