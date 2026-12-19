import Mathlib

/-!
# Max weighted matching where edge weight depends on the matching

Source: https://mathoverflow.net/questions/360747

Use binary edge variables and a standard matching constraint for each
pair of incident edges. A continuous auxiliary variable per ordered
pair of distinct edges records whether both are chosen. Its three
upper and lower constraints, together with nonnegativity, give an
exact linear objective with the original interaction penalties.
-/

namespace OMA.S_mo_360747

open scoped BigOperators

def bit (b : Bool) : ℝ := if b then 1 else 0

theorem main : ∀ {L R : Type*} [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (w : L × R → ℝ) (p : L × R → L × R → ℝ)
    (b : L × R → Bool) (v : ℝ),
    let M := E.filter fun e => b e = true
    ((∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2) ∧
      v = (∑ e ∈ M, w e) + ∑ e ∈ M, ∑ f ∈ M.erase e, p e f) ↔
    ((∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) →
      bit (b e) + bit (b f) ≤ 1) ∧
      ∃ y : (L × R) → (L × R) → ℝ,
        (∀ e ∈ E, ∀ f ∈ E.erase e,
          0 ≤ y e f ∧ y e f ≤ bit (b e) ∧ y e f ≤ bit (b f) ∧
            bit (b e) + bit (b f) - 1 ≤ y e f) ∧
        v = (∑ e ∈ E, w e * bit (b e)) + ∑ e ∈ E, ∑ f ∈ E.erase e, p e f * y e f) := by
  sorry

end OMA.S_mo_360747
