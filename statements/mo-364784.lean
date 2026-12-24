import Mathlib

/-!
# Integral closure of `ℤ[√5]` in `ℚ(√5)` and the `3 + √5 = 2 · (3 + √5)/2` witness

Source: https://mathoverflow.net/q/364784 (comment [0] and question body).

Comment [0] observes that the ring `R = ℤ[√5]` is not integrally closed because
`α = (3 + √5)/2` lies in the integral closure `S = ℤ[(1 + √5)/2]` of `R` while
`3 + √5 ∈ R` factors as `2 * α` (a product of two Temperley-Lieb-Jones subfactor
indices `4 cos²(π/4) = 2` and `4 cos²(π/5) = (3 + √5)/2`). The question body also notes
the identity `2 * α * (3 - √5) = 4`.

Working inside `ℝ` with `R = Subring.closure {√5}`, `S = Subring.closure {(1 + √5)/2}`,
and `K = Subfield.closure {√5}` (isomorphic to `ℚ(√5)`), we state:
1. `R < S` and `S ≤ K.toSubring` (explicitly describing elements of `R`, `S`, and `K`
   in terms of `ℤ` and `ℚ`).
2. `α := (3 + √5)/2` satisfies `α = 1 + (1 + √5)/2 = ((1 + √5)/2)²`, `α ∈ S`, `α ∉ R`,
   `3 + √5 ∈ R`, `2 ∈ R`, `3 + √5 = 2 * α`, `2 * α * (3 - √5) = 4`,
   `4 * cos(π/4)² = 2`, and `4 * cos(π/5)² = α`.
3. `α` is integral over `R` (root of `X² - 3X + 1`), so `R` is not integrally closed
   in its fraction field `K`.
4. Exact integral closure: for every `z ∈ K`, `IsIntegral R z ↔ z ∈ S` (so `S` is the
   integral closure of `R` in `K`).

What is not stated: `II₁` subfactors, fusion categories, Temperley-Lieb-Jones index
theory, or Bisch's theorem on intermediate subfactors.

Credit: @yhay81
-/

namespace OMA.S_mo_364784

theorem main :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    let α : ℝ := (3 + Real.sqrt 5) / 2
    let R : Subring ℝ := Subring.closure {Real.sqrt 5}
    let S : Subring ℝ := Subring.closure {φ}
    let K : Subfield ℝ := Subfield.closure {Real.sqrt 5}
    (∀ x : ℝ, x ∈ R ↔ ∃ a b : ℤ, x = (a : ℝ) + (b : ℝ) * Real.sqrt 5) ∧
    (∀ x : ℝ, x ∈ S ↔ ∃ a b : ℤ, x = (a : ℝ) + (b : ℝ) * φ) ∧
    (∀ x : ℝ, x ∈ K ↔ ∃ p q : ℚ, x = (p : ℝ) + (q : ℝ) * Real.sqrt 5) ∧
    R < S ∧
    S ≤ K.toSubring ∧
    (3 + Real.sqrt 5 ∈ R ∧ (2 : ℝ) ∈ R ∧ α ∈ S ∧ α ∉ R ∧
      α = 1 + φ ∧ α = φ ^ 2 ∧
      3 + Real.sqrt 5 = 2 * α ∧
      2 * α * (3 - Real.sqrt 5) = 4 ∧
      4 * Real.cos (Real.pi / 4) ^ 2 = 2 ∧
      4 * Real.cos (Real.pi / 5) ^ 2 = α) ∧
    (α ∈ K ∧ IsIntegral ℤ α ∧ α ∉ R) ∧
    (∀ z : ℝ, z ∈ K → (IsIntegral ℤ z ↔ z ∈ S)) ∧
    (∀ z : K, IsIntegral R (z : ℝ) ↔ (z : ℝ) ∈ S) := by
  sorry

end OMA.S_mo_364784
