import Mathlib

/-!
# Finding minimum weight perfect matchings in sparse bipartite graphs

Source: https://mathoverflow.net/questions/361197

Subtracting vertex potentials changes all perfect matching costs by the
same constant. With nonnegative reduced costs and a perfect matching
among the zero-cost edges, the optimal perfect matchings are precisely
the perfect matchings of that smaller unweighted graph.
-/

namespace OMA.S_mo_361197

open scoped BigOperators

def cost {L R : Type*} [Fintype L] (w : L → R → ℝ) (M : L ≃ R) : ℝ :=
  ∑ l, w l (M l)

def allowed {L R : Type*} (E : L → R → Prop) (M : L ≃ R) : Prop :=
  ∀ l, E l (M l)

def reduced {L R : Type*} (w : L → R → ℝ) (p : L → ℝ) (q : R → ℝ) (l : L) (r : R) : ℝ :=
  w l r - p l - q r

theorem main : ∀ {L R : Type*} [Fintype L] [Fintype R] (E : L → R → Prop)
    (w : L → R → ℝ) (p : L → ℝ) (q : R → ℝ),
    (∀ M : L ≃ R, cost (reduced w p q) M = cost w M - (∑ l, p l) - (∑ r, q r)) ∧
    ((∀ l r, E l r → 0 ≤ reduced w p q l r) →
      (∃ M₀ : L ≃ R, allowed E M₀ ∧ ∀ l, reduced w p q l (M₀ l) = 0) →
      ∀ M : L ≃ R, allowed E M →
        ((∀ N : L ≃ R, allowed E N → cost w M ≤ cost w N) ↔
          ∀ l, reduced w p q l (M l) = 0)) := by
  sorry

end OMA.S_mo_361197
