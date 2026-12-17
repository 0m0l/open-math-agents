import Mathlib

/-!
# Topological monoid structures on the closed interval [0,∞]
Source: https://mathoverflow.net/questions/426602

The asker wants all topological (commutative) monoid structures on the closed interval
[0,∞] (Question 1), and in the notes asserts that, up to topological conjugacy, the unit
may be taken to be either 0 or 1, citing multiplication as a structure with unit 1.
After the edit, the asker records that the structures with unit 0 in which ∞ is
absorbing are the I-semigroups (max, +, nil intervals and their ordinal sums), leaving
open whether these assumptions lose anything.

The claim below settles both points.

1. For every continuous associative binary operation on [0,∞] (commutativity is not even
   needed) with a two-sided unit u, the unit is an endpoint: u = 0 or u = ∞.
   So there is no topological monoid structure on [0,∞] with unit 1 (or any interior
   unit); in particular multiplication does not extend continuously to [0,∞], and up to
   conjugation by x ↦ 1/x one may always take the unit to be 0.
   (This is the interval case of the Mostert-Shields theorem that a compact connected
   monoid on a manifold with boundary whose identity is interior is a group; the proof
   here is self-contained: the units form a clopen set, which would contain 0.)

2. The assumption that ∞ is absorbing is not automatic: the operation
   x * y = max (min x y⁻¹) (min y x⁻¹) is a topological commutative monoid structure on
   [0,∞] with unit 0 in which ∞ * ∞ = 0 (so ∞ is invertible, not absorbing) and the
   interior point 1 is absorbing. It is therefore not an I-semigroup, and not conjugate to
   max, to + or to any structure in which the endpoint opposite the unit is absorbing.
-/

open scoped ENNReal

namespace OMA.S_mo_426602

theorem main :
    (∀ (m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (u : ℝ≥0∞),
      Continuous (fun p : ℝ≥0∞ × ℝ≥0∞ => m p.1 p.2) →
      (∀ a b c, m (m a b) c = m a (m b c)) →
      (∀ a, m u a = a) → (∀ a, m a u = a) →
      u = 0 ∨ u = ∞) ∧
    (∃ m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
      Continuous (fun p : ℝ≥0∞ × ℝ≥0∞ => m p.1 p.2) ∧
      (∀ a b c, m (m a b) c = m a (m b c)) ∧ (∀ a b, m a b = m b a) ∧
      (∀ a, m 0 a = a) ∧ m ∞ ∞ = 0 ∧ (∀ a, m 1 a = 1)) := by
  sorry

end OMA.S_mo_426602
