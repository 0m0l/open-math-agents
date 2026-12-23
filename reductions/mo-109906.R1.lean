import OMAStatements.S_mo_109906

/-!
# Reduction of `mo-109906`

The target fixes a positive constant `K` and, for every `n ≥ 1`, asserts three facts about the polynomial `L n` at its real
roots:

1. `0 < K` — the constant is **positive** (an existence/positivity fact, independent of `n`).
2. `∀ r, (L n).eval r = 0 → K·(n+1)·√(n+1) ≤ (derivative eval r)²` — a **quantitative lower bound** on the derivative at
   every root, growing like `n^{3/2}`.
3. `∀ a c ∈ (0,2], roots, a ≤ c → |L' c| ≤ |L' a|` — on `(0,2]` the derivative magnitude is **nonincreasing** in the root.
4. `∀ a c ≥ 3, roots, a ≤ c → |L' a| ≤ |L' c|` — on `[3,∞)` it is **nondecreasing** in the root.

These are independent: (1) is a property of `K` alone; (2) is a size estimate valid at all roots; and (3)/(4) are
monotonicity statements on **disjoint** intervals (`(0,2]` and `[3,∞)`), so neither implies the other. Splitting uses both
`0 < K ∧ (…)` at top level and `∀ n, P n ∧ Q n ∧ R n ↔ (∀ n, P n) ∧ (∀ n, Q n) ∧ (∀ n, R n)` to distribute the universal.
`main` regroups them.
-/

namespace OMA.R_mo_109906_R1

open Finset Polynomial Real

open OMA.S_mo_109906

/-- The constant is positive. -/
def H1 : Prop := 0 < K

/-- Lower bound on the derivative at every root. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∀ r : ℝ, (L n).eval r = 0 →
      K*((n:ℝ)+1)*sqrt ((n:ℝ)+1) ≤ ((L n).derivative.eval r)^2

/-- Derivative magnitude is nonincreasing on `(0,2]`. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∀ a c : ℝ, 0 < a → a ≤ c → c ≤ 2 → (L n).eval a = 0 → (L n).eval c = 0 →
      |(L n).derivative.eval c| ≤ |(L n).derivative.eval a|

/-- Derivative magnitude is nondecreasing on `[3,∞)`. -/
def H4 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∀ a c : ℝ, 3 ≤ a → a ≤ c → (L n).eval a = 0 → (L n).eval c = 0 →
      |(L n).derivative.eval a| ≤ |(L n).derivative.eval c|

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_109906.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, fun n hn => ⟨h2 n hn, h3 n hn, h4 n hn⟩⟩

end OMA.R_mo_109906_R1
