import Mathlib

namespace OMA.S_mo_232200

theorem main :
    (∀ a : ℝ, 0 < a → a ≤ 1 →
      ∃ f : ℝ → ℝ → ℝ × ℝ × ℝ,
        (∀ r φ, f r (φ + 2 * Real.pi) = f r φ) ∧
        ∀ r φ, ∃ dr dφ : ℝ × ℝ × ℝ,
          HasDerivAt (fun t => (f t φ).1) dr.1 r ∧
          HasDerivAt (fun t => (f t φ).2.1) dr.2.1 r ∧
          HasDerivAt (fun t => (f t φ).2.2) dr.2.2 r ∧
          HasDerivAt (fun t => (f r t).1) dφ.1 φ ∧
          HasDerivAt (fun t => (f r t).2.1) dφ.2.1 φ ∧
          HasDerivAt (fun t => (f r t).2.2) dφ.2.2 φ ∧
          dr.1 * dr.1 + dr.2.1 * dr.2.1 + dr.2.2 * dr.2.2 = 1 ∧
          dr.1 * dφ.1 + dr.2.1 * dφ.2.1 + dr.2.2 * dφ.2.2 = 0 ∧
          dφ.1 * dφ.1 + dφ.2.1 * dφ.2.1 + dφ.2.2 * dφ.2.2 = a ^ 2 * r ^ 2) ∧
    (∀ a c₁ c₂ : ℝ,
      (∀ r φ,
        (c₁ * Real.cos φ) ^ 2 + (c₁ * Real.sin φ) ^ 2 + c₂ ^ 2 = 1 ∧
        (-c₁ * r * Real.sin φ) ^ 2 + (c₁ * r * Real.cos φ) ^ 2 = a ^ 2 * r ^ 2) →
      a ^ 2 ≤ 1) := by
  sorry

end OMA.S_mo_232200
