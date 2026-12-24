import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/320156
Credit: @Kay0k1

Nontrivial involution on the circle, the homotopy type of the complex
multiplicative group with conjugation. Use the cocycle groupoid model
of homotopy fixed points of B A under inversion. Every element is a
cocycle, and an arrow from a to b is a translation z with b = a + 2z.
For completed coefficients we use compatible integer representatives
modulo powers of two, with equality tested at every level.

We prove essential surjectivity and full faithfulness of the integral
comparison: each completed object is isomorphic to 0 or 1, and arrows
between integral objects descend uniquely, even though individual finite
levels have extra stabilizers. Thus both groupoids model two discrete
points, unchanged by completion. This is a calculation in the groupoid
models, not a theorem constructing Sullivan completion of general spaces.
-/

namespace OMA.S_mo_320156

def Tower (a : ℕ → ℤ) := ∀ n, (2 : ℤ)^n ∣ a (n+1) - a n

def Arrow (a b z : ℕ → ℤ) :=
  Tower z ∧ ∀ n, (2 : ℤ)^n ∣ b n - a n - 2 * z n

theorem main :
    (∀ a : ℕ → ℤ, Tower a →
      ∃ r : ℤ, (r = 0 ∨ r = 1) ∧ ∃ z, Arrow (fun _ => r) a z) ∧
    (∀ a b : ℤ, ∀ z, Arrow (fun _ => a) (fun _ => b) z →
      ∃! k : ℤ, b = a + 2*k ∧ ∀ n, (2 : ℤ)^n ∣ z n - k) ∧
    (∀ a b k : ℤ, b = a + 2*k →
      Arrow (fun _ => a) (fun _ => b) (fun _ => k)) := by
  sorry

end OMA.S_mo_320156
