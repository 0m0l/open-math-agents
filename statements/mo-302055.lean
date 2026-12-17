import Mathlib
/-! # Non-existence of projections in crossed product
Source: https://mathoverflow.net/questions/302055

Counterexample to the proposed nonexistence assertion: take the trivial Lie group
acting on the smooth manifold `ℕ × Circle` (a countable disjoint union of circles).
This action is proper, its orbit space is the manifold itself, and its crossed
product is canonically C₀(X). We exhibit a nonzero self-adjoint idempotent with
compact support, hence an element of C₀(X), while X is noncompact. For the trivial
group the multiplication and involution in the crossed product are pointwise.
-/
namespace OMA.S_mo_302055
 theorem main :
    ¬ IsCompact (Set.univ : Set (ℕ × Circle)) ∧
    ∃ p : C(ℕ × Circle, ℂ),
      HasCompactSupport p ∧ p ≠ 0 ∧ p * p = p ∧ star p = p := by sorry
end OMA.S_mo_302055
